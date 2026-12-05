import Mathlib
open BigOperators
open Real
open Topology
open Rat
set_option maxHeartbeats 200000
theorem budget_target : (∀ n : ℕ, ∃ m : ℕ, m * 3 = 6*n + 9) := by
  intro n
  use 2 * n + 3
  ring
#print axioms budget_target
