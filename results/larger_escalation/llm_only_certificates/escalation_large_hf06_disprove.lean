import Mathlib
open BigOperators
open Real
open Topology
open Rat
set_option maxHeartbeats 200000
theorem budget_target : ¬ (∀ x : ℝ, ∃ y : ℝ, y = 3 * Real.sqrt (x^2+1) ∧ y^2 = 10 * (x^2+1)) := by
  intro h
  have h1 := h 0
  rcases h1 with ⟨y, hy1, hy2⟩
  have h2 : y^2 = 9 := by
    rw [hy1]
    norm_num
  have h3 : y^2 = 10 := by
    rw [hy2]
    norm_num
  linarith
#print axioms budget_target
