/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Theory.Curves.SphereAngle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Sanity checks for "angle ≤ arc length"

Adversarial checks of `Theory/Curves/SphereAngle` (step SL1 of `N-C3`).

* **Sharpness (equality case):** along the great circle `s ↦ e^{is}` in `ℂ`, the angle from `1` to
  `e^{iθ}` is exactly `θ` for `0 ≤ θ ≤ π`, and so is the arc length (`angle_greatCircle`,
  `length_greatCircle`). The bound `angle ≤ length` cannot be improved.
* **Why SL1 is needed (the chord bound is too weak):** for the antipodal points `1` and `-1`, the
  angle is `π` but the chord is only `2` (`angle_one_neg_one`, `norm_one_sub_neg_one`). So the
  trivial bound "chord ≤ length" does not give "angle ≤ length".
-/

@[expose] public section
noncomputable section

namespace LeanTheory.Curves

open scoped RealInnerProductSpace
open Complex InnerProductGeometry Real

/-- The unit-speed great circle in `ℂ`: `s ↦ e^{is}`. -/
def greatCircle (s : ℝ) : ℂ := exp (s * I)

theorem norm_greatCircle (s : ℝ) : ‖greatCircle s‖ = 1 := norm_exp_ofReal_mul_I s

theorem deriv_greatCircle : deriv greatCircle = fun s : ℝ => exp ((s : ℂ) * I) * I := by
  funext s
  have h : HasDerivAt (fun s : ℝ => (s : ℂ) * I) I s := by
    simpa using ((hasDerivAt_id s).ofReal_comp).mul_const I
  exact h.cexp.deriv

/-- The great circle has unit speed. -/
theorem norm_deriv_greatCircle (s : ℝ) : ‖deriv greatCircle s‖ = 1 := by
  rw [deriv_greatCircle]
  simp [norm_exp_ofReal_mul_I]

/-- **Sharpness.** The arc length of the great circle from `0` to `θ` is `θ`. -/
theorem length_greatCircle (θ : ℝ) : ∫ t in (0 : ℝ)..θ, ‖deriv greatCircle t‖ = θ := by
  simp [norm_deriv_greatCircle]

/-- **Sharpness.** The angle from `1` to `e^{iθ}` is `θ` for `0 ≤ θ ≤ π`. -/
theorem angle_greatCircle {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    angle (greatCircle 0) (greatCircle θ) = θ := by
  rw [angle, norm_greatCircle, norm_greatCircle, mul_one, div_one]
  have : ⟪greatCircle 0, greatCircle θ⟫ = Real.cos θ := by
    simp [greatCircle, Complex.inner, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  rw [this, arccos_cos h0 hπ]

/-- **Equality case of SL1.** On the great circle, angle and arc length agree. -/
theorem angle_eq_length_greatCircle {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    angle (greatCircle 0) (greatCircle θ) = ∫ t in (0 : ℝ)..θ, ‖deriv greatCircle t‖ := by
  rw [angle_greatCircle h0 hπ, length_greatCircle]

/-- Antipodal unit vectors make the angle `π`. -/
theorem angle_one_neg_one : angle (1 : ℂ) (-1) = π := by
  rw [angle_neg_right, angle_self one_ne_zero, sub_zero]

/-- ... but their chord is only `2 < π`. -/
theorem norm_one_sub_neg_one : ‖(1 : ℂ) - (-1)‖ = 2 := by
  norm_num

/-- **The chord bound is too weak.** For antipodal points the chord is strictly shorter than the
angle, so "chord ≤ length" cannot replace SL1. -/
theorem chord_lt_angle_antipodal : ‖(1 : ℂ) - (-1)‖ < angle (1 : ℂ) (-1) := by
  rw [norm_one_sub_neg_one, angle_one_neg_one]
  linarith [Real.pi_gt_three]

end LeanTheory.Curves
