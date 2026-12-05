import Mathlib
open BigOperators
open Real
open Topology
open Rat
set_option maxHeartbeats 200000
theorem budget_target : (∃ k : ℤ, (7 ^ 2005 - 1) / 6 = k) := by
  intros
  norm_num
#print axioms budget_target
