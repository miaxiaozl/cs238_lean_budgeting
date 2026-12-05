import Mathlib
open BigOperators
open Real
open Topology
open Rat
set_option maxHeartbeats 200000
theorem budget_target : ¬ (∀ (g : ℝ) (R : ℝ) (T : ℝ) (L : ℝ) (θ : ℝ), θ = (2 * π ^ 2 * R / (g * T ^ 2)) * Real.sin (2 * L)) := by
  intro h
  have bad := h 1 0 1 0 1
  norm_num at bad
#print axioms budget_target
