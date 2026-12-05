import Mathlib
open BigOperators
open Real
open Topology
open Rat
set_option maxHeartbeats 200000
theorem budget_target : ¬ (∀ n : ℕ, n ∣ n + 1) := by
  intro h
  have h1 := h 0
  norm_num at h1
#print axioms budget_target
