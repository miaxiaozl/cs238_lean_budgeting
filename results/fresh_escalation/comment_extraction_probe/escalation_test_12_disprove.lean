import Mathlib
open BigOperators
open Real
open Topology
open Rat
set_option maxHeartbeats 200000
theorem budget_target : ¬ (∀ x : ℝ, Real.sqrt (x^2) = x) := by
  intro h
  specialize h (-1)
  have h1 : Real.sqrt ((-1 : ℝ) ^ 2) = 1 := by
    norm_num [Real.sqrt_sq]
  rw [h1] at h
  norm_num at h
#print axioms budget_target
