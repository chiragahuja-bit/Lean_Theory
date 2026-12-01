/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Kernel.Curves
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Complex.Trigonometric

/-!
# Sanity checks for the curves kernel

Adversarial checks of `Kernel/Curves` (`notes/curves/N-C1-foundations.md`). Each theorem records
the risk it tests.

* **Degenerate case:** a straight line has curvature `0` (`curvature_line`) and is regular when its
  direction is nonzero (`isRegularCurve_line`); its arc length is `L ‖v‖` (`arcLength_line`).
* **Concrete instance:** the circle of radius `r > 0` in `ℂ`, parametrized by arc length, is regular
  (`isRegularCurve_circle`), has unit speed, curvature `1 / r` at every point (`curvature_circle`),
  and circumference `2πr` (`arcLength_circle`).
* **Counterexample:** the cusp `t ↦ t² + t³ i` is smooth but not regular
  (`not_isRegularCurve_cusp`), so the regularity hypothesis does exclude cusps.
* **Risk-specific (reparametrization):** curvature is unchanged by the affine reparametrization
  `t ↦ a t + b`, `a ≠ 0`, including orientation reversal (`curvature_comp_affine`). A definition
  depending on the parametrization would fail this.
* **Risk-specific (dimensional scaling):** scaling the curve by `c ≠ 0` divides curvature by `|c|`
  (`curvature_const_smul`): curvature has units of inverse length.
-/

@[expose] public section
noncomputable section

namespace LeanTheory.Curves

open scoped RealInnerProductSpace
open Complex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Degenerate case: lines -/

/-- The straight line through `p` with velocity `v`. -/
def line (p v : E) (t : ℝ) : E := p + t • v

theorem deriv_line (p v : E) : deriv (line p v) = fun _ => v := by
  funext t
  exact ((hasDerivAt_id t).smul_const v).const_add p |>.deriv.trans (one_smul ℝ v)

/-- **Degenerate case.** A straight line has curvature zero. -/
theorem curvature_line (p v : E) (t : ℝ) : curvature (line p v) t = 0 := by
  simp [curvature, curvatureRadicand, deriv_line]

/-- A line with nonzero velocity is a regular curve. -/
theorem isRegularCurve_line (p : E) {v : E} (hv : v ≠ 0) : IsRegularCurve (line p v) where
  contDiff := contDiff_const.add (contDiff_id.smul contDiff_const)
  deriv_ne_zero t := by simpa [deriv_line] using hv

/-- The arc length of a line segment of parameter length `L` is `L ‖v‖`. -/
theorem arcLength_line (p v : E) (L : ℝ) : arcLength (line p v) 0 L = L * ‖v‖ := by
  simp [arcLength, deriv_line]

/-! ### Concrete instance: the circle -/

/-- The circle of radius `r` about `0` in `ℂ`, parametrized by arc length: `s ↦ r e^{i s / r}`. -/
def circle (r : ℝ) (s : ℝ) : ℂ := r * exp (s * (I / r))

theorem hasDerivAt_circle_aux (c : ℂ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s * c)) (exp (s * c) * c) s := by
  have h : HasDerivAt (fun s : ℝ => (s : ℂ) * c) c s := by
    simpa using ((hasDerivAt_id s).ofReal_comp).mul_const c
  exact h.cexp

theorem deriv_circle (r : ℝ) :
    deriv (circle r) = fun s : ℝ => (r : ℂ) * (exp ((s : ℂ) * (I / r)) * (I / r)) := by
  funext s
  exact ((hasDerivAt_circle_aux (I / r) s).const_mul (r : ℂ)).deriv

theorem deriv_deriv_circle (r : ℝ) :
    deriv (deriv (circle r)) =
      fun s : ℝ => (r : ℂ) * (exp ((s : ℂ) * (I / r)) * (I / r) * (I / r)) := by
  rw [deriv_circle]
  funext s
  exact (((hasDerivAt_circle_aux (I / r) s).mul_const (I / r)).const_mul (r : ℂ)).deriv

/-- The arc-length circle has unit speed. -/
theorem norm_deriv_circle {r : ℝ} (hr : 0 < r) (s : ℝ) : ‖deriv (circle r) s‖ = 1 := by
  rw [deriv_circle]
  have he : ‖exp (s * (I / r))‖ = 1 := by
    rw [show (s : ℂ) * (I / r) = ((s / r : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_exp_ofReal_mul_I _
  simp only [norm_mul, he, norm_div, norm_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr]
  field_simp

/-- The circle is smooth. -/
theorem contDiff_circle (r : ℝ) : ContDiff ℝ 2 (circle r) := by
  unfold circle
  exact contDiff_const.mul ((ofRealCLM.contDiff.mul contDiff_const).cexp)

/-- The circle of positive radius is a regular curve. -/
theorem isRegularCurve_circle {r : ℝ} (hr : 0 < r) : IsRegularCurve (circle r) where
  contDiff := contDiff_circle r
  deriv_ne_zero s := by
    intro h
    have := norm_deriv_circle hr s
    rw [h, norm_zero] at this
    exact zero_ne_one this

/-- **Concrete instance.** The circle of radius `r > 0` has curvature `1 / r` at every point. -/
theorem curvature_circle {r : ℝ} (hr : 0 < r) (s : ℝ) : curvature (circle r) s = 1 / r := by
  rw [curvature_eq_norm_of_unit_speed (contDiff_circle r) (norm_deriv_circle hr) s,
    deriv_deriv_circle]
  have he : ‖exp (s * (I / r))‖ = 1 := by
    rw [show (s : ℂ) * (I / r) = ((s / r : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_exp_ofReal_mul_I _
  simp only [norm_mul, he, norm_div, norm_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr]
  field_simp

/-- The circle of radius `r > 0` has circumference `2πr`. -/
theorem arcLength_circle {r : ℝ} (hr : 0 < r) :
    arcLength (circle r) 0 (2 * Real.pi * r) = 2 * Real.pi * r := by
  simp [arcLength, norm_deriv_circle hr]

/-! ### Counterexample: the cusp -/

/-- The cusp `t ↦ t² + t³ i`, a smooth curve with a sharp point at `t = 0`. -/
def cusp (t : ℝ) : ℂ := (t : ℂ) ^ 2 + (t : ℂ) ^ 3 * I

theorem deriv_cusp_zero : deriv cusp 0 = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp.congr_deriv
    (by simp)
  have h := (h1.pow 2).add ((h1.pow 3).mul_const I)
  rw [show deriv cusp 0 = _ from h.deriv]
  simp

/-- **Counterexample.** The cusp is smooth but not a regular curve: its velocity vanishes at
`t = 0`. -/
theorem not_isRegularCurve_cusp : ¬ IsRegularCurve cusp := fun h =>
  h.deriv_ne_zero 0 deriv_cusp_zero

/-! ### Risk-specific checks: reparametrization and scaling -/

/-- Velocity of an affine reparametrization. -/
theorem deriv_comp_affine (γ : ℝ → E) (a b : ℝ) :
    deriv (fun t => γ (a * t + b)) = fun t => a • deriv γ (a * t + b) := by
  funext t
  have := deriv_comp_mul_left (f := fun s => γ (s + b)) (c := a) (x := t)
  rw [this, deriv_comp_add_const]

/-- **Risk-specific (reparametrization).** Curvature is unchanged by the reparametrization
`t ↦ a t + b` for `a ≠ 0` (including `a < 0`, which reverses orientation). -/
theorem curvature_comp_affine (γ : ℝ → E) {a : ℝ} (ha : a ≠ 0) (b t : ℝ) :
    curvature (fun s => γ (a * s + b)) t = curvature γ (a * t + b) := by
  have h2 : deriv (deriv (fun s => γ (a * s + b))) =
      fun s => a • (a • deriv (deriv γ) (a * s + b)) := by
    rw [deriv_comp_affine]
    funext s
    rw [show (fun s => a • deriv γ (a * s + b)) = a • fun s => deriv γ (a * s + b) from rfl,
      deriv_const_smul_field, deriv_comp_affine]
  unfold curvature curvatureRadicand
  rw [h2, deriv_comp_affine]
  simp only [norm_smul, real_inner_smul_left, real_inner_smul_right, Real.norm_eq_abs]
  set x := ‖deriv γ (a * t + b)‖
  set y := ‖deriv (deriv γ) (a * t + b)‖
  set z := ⟪deriv γ (a * t + b), deriv (deriv γ) (a * t + b)⟫
  have hrad : (|a| * x) ^ 2 * (|a| * (|a| * y)) ^ 2 - (a * (a * (a * z))) ^ 2 =
      (|a| ^ 3) ^ 2 * (x ^ 2 * y ^ 2 - z ^ 2) := by
    have : a ^ 2 = |a| ^ 2 := (sq_abs a).symm
    linear_combination (-(z ^ 2) * a ^ 4 - z ^ 2 * a ^ 2 * |a| ^ 2 - z ^ 2 * |a| ^ 4) * this
  have ha' : 0 < |a| := abs_pos.2 ha
  rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx]
  · field_simp

/-- **Risk-specific (dimensional scaling).** Scaling a curve by `c ≠ 0` divides its curvature by
`|c|`. -/
theorem curvature_const_smul (γ : ℝ → E) {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    curvature (c • γ) t = |c|⁻¹ * curvature γ t := by
  have h1 : deriv (c • γ) = c • deriv γ := by
    funext s
    exact deriv_const_smul_field c γ
  have h2 : deriv (deriv (c • γ)) = c • deriv (deriv γ) := by
    rw [h1]
    funext s
    exact deriv_const_smul_field c (deriv γ)
  unfold curvature curvatureRadicand
  rw [h2, h1]
  simp only [Pi.smul_apply, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs]
  set x := ‖deriv γ t‖
  set y := ‖deriv (deriv γ) t‖
  set z := ⟪deriv γ t, deriv (deriv γ) t⟫
  have hrad : (|c| * x) ^ 2 * (|c| * y) ^ 2 - (c * (c * z)) ^ 2 =
      (|c| ^ 2) ^ 2 * (x ^ 2 * y ^ 2 - z ^ 2) := by
    have : c ^ 2 = |c| ^ 2 := (sq_abs c).symm
    linear_combination (-(z ^ 2) * c ^ 2 - z ^ 2 * |c| ^ 2) * this
  have hc' : 0 < |c| := abs_pos.2 hc
  rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx]
  · field_simp

end LeanTheory.Curves
