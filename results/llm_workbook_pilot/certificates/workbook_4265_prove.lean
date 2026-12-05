import Mathlib
open BigOperators
open Real
open Topology
open Rat
set_option maxHeartbeats 200000
theorem budget_target : (∀ (z ω : ℂ) (hz : ‖z‖ = 1) (hω : ‖ω - 1‖ = 1), 2 ≤ ‖2 * z - 1‖ ^ 2 + ‖2 * ω - 1‖ ^ 2 ∧ ‖2 * z - 1‖ ^ 2 + ‖2 * ω - 1‖ ^ 2 ≤ 18) := by
  intro z w hz hw
  have hn : ‖(2 : ℂ)‖ = (2 : ℝ) := by
    have hcast : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [hcast, Complex.norm_real]
    norm_num
  have bounds (v : ℂ) (hv : ‖v‖ = 1) :
      1 ≤ ‖2 * v - 1‖ ∧ ‖2 * v - 1‖ ≤ 3 := by
    have hm : ‖(2 : ℂ) * v‖ = 2 := by rw [norm_mul, hn, hv, mul_one]
    have hl := norm_sub_norm_le ((2 : ℂ) * v) (1 : ℂ)
    have hu := norm_sub_le ((2 : ℂ) * v) (1 : ℂ)
    rw [hm, norm_one] at hl hu
    constructor <;> linarith
  have hw' : ‖(1 : ℂ) - w‖ = 1 := by
    rw [norm_sub_rev, hw]
  have hrew : (2 : ℂ) * w - 1 = -((2 : ℂ) * (1-w) - 1) := by ring
  obtain ⟨hzl, hzu⟩ := bounds z hz
  obtain ⟨hwl, hwu⟩ := bounds (1 - w) hw'
  rw [hrew, norm_neg]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hzl) (by positivity : 0 ≤ ‖2*z-1‖ + 1),
      mul_nonneg (sub_nonneg.mpr hwl) (by positivity : 0 ≤ ‖2*(1-w)-1‖ + 1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hzu) (by positivity : 0 ≤ 3 + ‖2*z-1‖),
      mul_nonneg (sub_nonneg.mpr hwu) (by positivity : 0 ≤ 3 + ‖2*(1-w)-1‖)]
#print axioms budget_target
