import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from lean_budgeting.data import namespaces_for, proposition_from_declaration
from lean_budgeting.schema import Generation, Statement, Verification
from lean_budgeting.verifier import LeanVerifier, clean_proof, render
from lean_budgeting.workers import ChatCompletionGenerator, LLMWorker, SymbolicWorker, append_attempt


class WorkerTests(unittest.TestCase):
    def setUp(self):
        self.statement = Statement("demo", "∀ n : ℕ, n + 0 = n")

    def test_full_quantification_and_nested_colons(self):
        target = proposition_from_declaration(
            "theorem demo (n : ℕ) (h : (fun x : ℕ => x) n = n) : n = n := by sorry")
        self.assertEqual(target, "∀ (n : ℕ) (h : (fun x : ℕ => x) n = n), n = n")
        source = render(Statement("x", target), "intro h", "disprove", 200000)
        self.assertIn(f"theorem budget_target : ¬ ({target})", source)

    def test_simple_and_unsupported_declarations(self):
        self.assertEqual(proposition_from_declaration("theorem x : True := by sorry"), "True")
        for source in ('theorem x : True := by /- comment -/ sorry', 'def x := 2',
                       'theorem x (n : ℕ : True := by sorry'):
            with self.assertRaises(ValueError):
                proposition_from_declaration(source)

    def test_number_theory_notation_without_global_pi_ambiguity(self):
        self.assertNotIn("Nat", namespaces_for("Real.sin π = 0"))
        self.assertNotIn("Nat", namespaces_for("Nat.choose n k = 1"))
        for target in ("φ n > 0", "choose n k = 1", "(n + 1)! > 0"):
            self.assertIn("Nat", namespaces_for(target))

    def test_placeholder_and_command_rejection(self):
        for proof in ("sorry", "by admit", "exact (by sorry)", "run_tac pure ()",
                      "simp\n#print axioms budget_target", "simp\naxiom x : False",
                      "simp /- sorry -/", "````lean\nsimp\n````", "by"):
            with self.subTest(proof=proof), self.assertRaises(ValueError):
                clean_proof(proof)
        self.assertEqual(clean_proof("```lean\nby simp\n```"), "simp")

    def test_no_certification_from_returncode_alone(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            program = root / "fake_lake"
            program.write_text("#!/bin/sh\nexit 0\n")
            program.chmod(0o755)
            result = LeanVerifier(root, program).verify(self.statement, "simp")
            self.assertEqual(result.status, "rejected")
            self.assertEqual(list(root.glob("BudgetAttempt_*.lean")), [])

    def test_axiom_audit(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            program = root / "fake_lake"
            program.write_text("#!/bin/sh\necho \"'budget_target' depends on axioms: [sorryAx]\"\n")
            program.chmod(0o755)
            result = LeanVerifier(root, program).verify(self.statement, "simp")
            self.assertEqual(result.status, "rejected")
            self.assertEqual(result.axioms, ["sorryAx"])

    def test_process_timeout_and_cleanup(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            program = root / "fake_lake"
            program.write_text("#!/bin/sh\nsleep 10\n")
            program.chmod(0o755)
            result = LeanVerifier(root, program, timeout_s=0.1).verify(self.statement, "simp")
            self.assertEqual(result.status, "timeout")
            self.assertLess(result.elapsed_s, 3)
            self.assertEqual(list(root.glob("BudgetAttempt_*.lean")), [])

    def test_missing_environment_is_not_a_mathematical_failure(self):
        result = LeanVerifier(Path("/nonexistent/project")).verify(self.statement, "simp")
        self.assertEqual(result.status, "infrastructure_error")

    def test_interrupt_kills_process_group_and_cleans_source(self):
        from unittest.mock import Mock
        process = Mock(pid=12345)
        process.communicate.side_effect = [KeyboardInterrupt(), ("", "")]
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            with patch("subprocess.Popen", return_value=process), patch("os.killpg") as kill:
                with self.assertRaises(KeyboardInterrupt):
                    LeanVerifier(root).verify(self.statement, "simp")
            kill.assert_called_once()
            self.assertEqual(list(root.glob("BudgetAttempt_*.lean")), [])

    def test_mock_generation_and_append_log(self):
        class FakeGenerator:
            def generate(self, statement, direction):
                return Generation("by simp", "test-only", {"total_tokens": 4})
        class FakeVerifier:
            def verify(self, statement, proof, direction):
                return Verification("certified", 0.01)
        result = LLMWorker(FakeVerifier(), FakeGenerator()).attempt(self.statement, "disprove")
        self.assertEqual(result.direction, "disprove")
        self.assertEqual(result.usage["total_tokens"], 4)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "attempts.jsonl"
            append_attempt(path, self.statement, result)
            append_attempt(path, self.statement, result)
            rows = [json.loads(line) for line in path.read_text().splitlines()]
            self.assertEqual(len(rows), 2)
            self.assertNotEqual(rows[0]["attempt_id"], rows[1]["attempt_id"])

    def test_generation_failure_does_not_call_lean(self):
        class BrokenGenerator:
            def generate(self, *args):
                raise RuntimeError("failed")
        result = LLMWorker(None, BrokenGenerator()).attempt(self.statement)
        self.assertEqual(result.verification.status, "generation_error")
        self.assertTrue(result.usage["unknown"])

    def test_http_payload_and_usage(self):
        from io import BytesIO
        response = {"choices": [{"message": {"content": "by simp"}}],
                    "usage": {"prompt_tokens": 12, "completion_tokens": 2}}
        with patch("urllib.request.urlopen", return_value=BytesIO(json.dumps(response).encode())) as mock:
            result = ChatCompletionGenerator("http://localhost:8000/v1/chat/completions", "test").generate(
                self.statement, "disprove")
        payload = json.loads(mock.call_args.args[0].data)
        target = json.loads(payload["messages"][1]["content"])["proposition"]
        self.assertEqual(target, f"¬ ({self.statement.proposition})")
        self.assertEqual(result.usage["completion_tokens"], 2)

    def test_http_error_redaction_and_remote_tls(self):
        import urllib.error
        endpoint = "https://example.invalid/v1/chat/completions"
        error = urllib.error.HTTPError(endpoint, 401, "secret", {}, None)
        with patch("urllib.request.urlopen", side_effect=error):
            with self.assertRaisesRegex(RuntimeError, "HTTP 401") as caught:
                ChatCompletionGenerator(endpoint, "test", api_key="secret").generate(self.statement, "prove")
        self.assertNotIn("secret", str(caught.exception))
        with self.assertRaises(ValueError):
            ChatCompletionGenerator("http://remote.example/v1/chat/completions", "test")


if __name__ == "__main__":
    unittest.main()
