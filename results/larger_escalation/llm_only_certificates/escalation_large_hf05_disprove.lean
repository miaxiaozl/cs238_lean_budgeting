import Mathlib
open BigOperators
open Real
open Topology
open Rat
set_option maxHeartbeats 200000
theorem budget_target : ¬ (∀ x : ℝ, ∃ y : ℝ, y^2 = x^2 - 1 ∧ 0 < y) := by
  intro h
  have h1 := h 0
  rcases h1 with ⟨y, hy1, hy2⟩
  have : y^2 = -1 := by
    linarith
  have : y^2 ≥ 0 := sq_nonneg y
  linarith
#print axioms budget_target
