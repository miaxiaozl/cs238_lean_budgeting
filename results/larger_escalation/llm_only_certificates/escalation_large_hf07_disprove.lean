import Mathlib
open BigOperators
open Real
open Topology
open Rat
set_option maxHeartbeats 200000
theorem budget_target : ¬ (∀ x : ℝ, ∃ y : ℝ, Real.sin y = -Real.sin x ∧ Real.cos y = Real.cos x + 2) := by
  intro h
  have h1 := h (Real.pi / 2)
  rcases h1 with ⟨y, hy1, hy2⟩
  have h2 : Real.sin y = -1 := by
    rw [hy1]
    norm_num
  have h3 : Real.cos y = Real.cos (Real.pi / 2) + 2 := by
    rw [hy2]
  have h4 : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
  rw [h4] at h3
  have h5 : Real.cos y = 2 := by
    linarith
  have h6 : Real.cos y ≤ 1 := Real.cos_le_one y
  linarith
#print axioms budget_target
