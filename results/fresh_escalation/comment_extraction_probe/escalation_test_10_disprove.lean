import Mathlib
open BigOperators
open Real
open Topology
open Rat
set_option maxHeartbeats 200000
theorem budget_target : ¬ (∀ x : ℝ, Real.cos x = 0) := by
  intro h
  have h0 := h 0
  have : Real.cos 0 = 1 := Real.cos_zero
  rw [this] at h0
  linarith
#print axioms budget_target
