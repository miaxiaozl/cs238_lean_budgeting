import Mathlib
open BigOperators
open Real
open Topology
open Rat
set_option maxHeartbeats 200000
theorem budget_target : ¬ ((2^(1 / 3) + 1)^3 * (2^(1 / 3) - 1) = 3) := by
  intros
  norm_num
#print axioms budget_target
