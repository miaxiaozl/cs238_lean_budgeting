import Mathlib
open BigOperators
open Real
open Topology
open Rat
set_option maxHeartbeats 200000
theorem budget_target : ¬ (∀ (v : ℝ), v^2 + v - 996 = 0 ↔ v = -24 ∨ v = 41) := by
  intro h
  have h1 := h (-24)
  have h2 := h 41
  norm_num at h1 h2
#print axioms budget_target
