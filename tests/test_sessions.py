"""Exercise JSON transport, restart behavior, and clean-state branching."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from lean_budgeting.schema import Statement
from lean_budgeting.session import PersistentLeanVerifier

SERVER = r'''
import json,sys,time
count=0
bases={0}
while True:
    lines=[]
    while True:
        line=sys.stdin.readline()
        if not line: sys.exit(0)
        if not line.strip(): break
        lines.append(line)
    query=json.loads(''.join(lines)); cmd=query['cmd']
    if 'env' not in query:
        result={'env':0}
    elif query['env'] not in bases:
        result={'error':'Contaminated environment'}
    elif cmd.startswith('open '):
        count+=1; bases.add(count); result={'env':count}
    else:
        count+=1
        if 'TIMEOUT' in cmd:
            time.sleep(10)
        if 'CRASH' in cmd:
            sys.exit(1)
        if 'MALFORMED' in cmd:
            print('not json\n',flush=True); continue
        if 'BAD_ENV' in cmd:
            print(json.dumps({'error':'Unknown environment.'})+'\n',flush=True); continue
        if cmd.startswith('example : Prop'):
            result={'env':count}
        elif 'BAD_AXIOM' in cmd:
            result={'env':count,'messages':[{'severity':'info','data':"'budget_target' depends on axioms: [sorryAx]"}]}
        elif 'rfl' in cmd or 'exact budget_target' in cmd:
            result={'env':count,'messages':[{'severity':'error','data':'unsolved goals\n⊢ True'}]}
        else:
            result={'env':count,'messages':[{'severity':'info','data':"'budget_target' does not depend on any axioms"}]}
    encoded=(json.dumps(result,ensure_ascii=False)+'\n\n').encode()
    middle=len(encoded)//2
    sys.stdout.buffer.write(encoded[:middle]);sys.stdout.flush()
    time.sleep(0.005)
    sys.stdout.buffer.write(encoded[middle:]);sys.stdout.flush()
'''


class SessionTests(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.root = Path(self.directory.name)
        compiled = self.root / ".lake/build/lib/REPL/Main.olean"
        compiled.parent.mkdir(parents=True)
        compiled.touch()
        server = self.root / "fake_repl.py"
        server.write_text(SERVER)
        real_popen = subprocess.Popen
        def start(_command, **kwargs):
            return real_popen([sys.executable, "-u", str(server)], **kwargs)
        self.patch = patch("lean_budgeting.session.subprocess.Popen", side_effect=start)
        self.patch.start()
        self.verifier = PersistentLeanVerifier(self.root, self.root, timeout_s=0.2, startup_timeout_s=3)
        self.statement = Statement("test", "True", imports=(), opens=())

    def tearDown(self):
        self.verifier.close()
        self.patch.stop()
        self.directory.cleanup()

    def test_reuses_process_and_branches_from_import_state(self):
        first = self.verifier.verify(self.statement, "trivial")
        pid = self.verifier._proc.pid
        self.assertEqual(first.status, "certified")
        bad = self.verifier.verify(self.statement, "rfl")
        self.assertEqual(bad.status, "failed")
        recovered = self.verifier.verify(self.statement, "trivial")
        self.assertEqual(recovered.status, "certified")
        self.assertEqual(recovered.startup_s, 0)
        self.assertEqual(pid, self.verifier._proc.pid)

    def test_attempt_timeout_discards_session_then_restarts(self):
        self.verifier.verify(self.statement, "trivial")
        result = self.verifier.verify(self.statement, "exact TIMEOUT")
        self.assertEqual(result.status, "timeout")
        self.assertEqual(result.timeout_phase, "proof")
        self.assertIsNone(self.verifier._proc)
        recovered = self.verifier.verify(self.statement, "trivial")
        self.assertEqual(recovered.status, "certified")
        self.assertGreater(recovered.startup_s, 0)

    def test_startup_timeout_is_infrastructure_error(self):
        self.verifier.startup_timeout_s = 0.000001
        result = self.verifier.verify(self.statement, "trivial")
        self.assertEqual(result.status, "infrastructure_error")
        self.assertEqual(result.error_category, "startup_timeout")
        self.assertEqual(result.timeout_phase, "startup")
        self.assertIsNone(self.verifier._proc)

    def test_crash_and_malformed_json_are_not_proof_failures(self):
        for proof in ("exact CRASH", "exact MALFORMED", "exact BAD_ENV"):
            with self.subTest(proof=proof):
                result = self.verifier.verify(self.statement, proof)
                self.assertEqual(result.status, "infrastructure_error")
                self.assertIsNone(self.verifier._proc)

    def test_axiom_audit_and_rejected_proof(self):
        self.assertEqual(self.verifier.verify(self.statement, "exact BAD_AXIOM").status, "rejected")
        self.assertEqual(self.verifier.verify(self.statement, "sorry").status, "rejected")

    def test_session_rotation(self):
        self.verifier.max_requests = 1
        self.verifier.verify(self.statement, "trivial")
        pid = self.verifier._proc.pid
        result = self.verifier.verify(self.statement, "trivial")
        self.assertEqual(result.status, "certified")
        self.assertNotEqual(pid, self.verifier._proc.pid)

    def test_namespace_switch_reuses_imports_but_not_attempt_states(self):
        self.verifier.verify(self.statement, "trivial")
        pid = self.verifier._proc.pid
        other = Statement("other", "True", imports=(), opens=("Nat",))
        self.assertEqual(self.verifier.verify(other, "trivial").status, "certified")
        self.assertEqual(self.verifier.verify(self.statement, "trivial").status, "certified")
        self.assertEqual(pid, self.verifier._proc.pid)

    def test_validation_does_not_claim_truth(self):
        result = self.verifier.validate(self.statement)
        self.assertEqual(result.status, "valid_statement")
        self.assertNotEqual(result.status, "certified")


if __name__ == "__main__":
    unittest.main()
