/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Kernel: curves, speed, arc length and curvature

This is a **kernel file** for the curves track (`notes/curves/N-C1-foundations.md`). It fixes the
meaning of every later statement about curvature. It contains definitions and their basic
properties only; there are no laws and no axioms.

A curve is a map `γ : ℝ → E` into a real inner product space `E` (the plane `ℂ`, `ℝ³`, or any
dimension). With `γ' = deriv γ` and `γ'' = deriv (deriv γ)`:

* `IsRegularCurve γ`: `γ` is `C²` and `γ' t ≠ 0` for all `t`;
* `speed γ t = ‖γ' t‖`, `unitTangent γ t = γ' t / ‖γ' t‖`;
* `arcLength γ a b = ∫_a^b ‖γ' t‖ dt`;
* `curvature γ t = √(‖γ'‖² ‖γ''‖² − ⟪γ', γ''⟫²) / ‖γ'‖³`.

The curvature formula needs no cross product, so it works in every dimension. In `ℝ³` it equals
the textbook `‖γ' × γ''‖ / ‖γ'‖³` (Lagrange's identity; to be proved with the Frenet frame, `N-C2`).

**Totalized operations (junk values).** Lean's `√` returns `0` on negative inputs and division by
`0` returns `0`. We prove the radicand is nonnegative (`curvature_radicand_nonneg`, Cauchy–Schwarz),
so the square root is never junk. Division by `‖γ'‖³` is junk exactly where `γ' = 0`, where the
curvature is `0` (`curvature_of_deriv_eq_zero`); every theorem about curvature assumes regularity.

Main results:

* `curvature_nonneg`;
* `curvature_eq_norm_of_unit_speed`: for a unit-speed `C²` curve, `γ''` is orthogonal to `γ'`
  (`inner_deriv_deriv_eq_zero_of_unit_speed`) and `κ = ‖γ''‖`, the usual textbook definition.
-/

@[expose] public section
noncomputable section

namespace LeanTheory.Curves

open scoped RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A regular curve: `C²`, with nowhere-vanishing velocity. -/
structure IsRegularCurve (γ : ℝ → E) : Prop where
  /-- The curve is twice continuously differentiable. -/
  contDiff : ContDiff ℝ 2 γ
  /-- The velocity never vanishes. -/
  deriv_ne_zero : ∀ t, deriv γ t ≠ 0

/-- The speed `‖γ' t‖`. -/
def speed (γ : ℝ → E) (t : ℝ) : ℝ := ‖deriv γ t‖

/-- The unit tangent `γ' t / ‖γ' t‖` (junk value `0` where `γ' t = 0`). -/
def unitTangent (γ : ℝ → E) (t : ℝ) : E := ‖deriv γ t‖⁻¹ • deriv γ t

/-- The arc length `∫_a^b ‖γ' t‖ dt` of `γ` between parameters `a` and `b`. -/
def arcLength (γ : ℝ → E) (a b : ℝ) : ℝ := ∫ t in a..b, ‖deriv γ t‖

/-- The radicand `‖γ'‖² ‖γ''‖² − ⟪γ', γ''⟫²` of the curvature formula. -/
def curvatureRadicand (γ : ℝ → E) (t : ℝ) : ℝ :=
  ‖deriv γ t‖ ^ 2 * ‖deriv (deriv γ) t‖ ^ 2 - ⟪deriv γ t, deriv (deriv γ) t⟫ ^ 2

/-- The curvature `√(‖γ'‖² ‖γ''‖² − ⟪γ', γ''⟫²) / ‖γ'‖³`. -/
def curvature (γ : ℝ → E) (t : ℝ) : ℝ := Real.sqrt (curvatureRadicand γ t) / ‖deriv γ t‖ ^ 3

/-- The curvature radicand is nonnegative (Cauchy–Schwarz), so the square root in `curvature` is
never a junk value. -/
theorem curvature_radicand_nonneg (γ : ℝ → E) (t : ℝ) : 0 ≤ curvatureRadicand γ t := by
  unfold curvatureRadicand
  have h := abs_real_inner_le_norm (deriv γ t) (deriv (deriv γ) t)
  have h0 : 0 ≤ |⟪deriv γ t, deriv (deriv γ) t⟫| := abs_nonneg _
  have : ⟪deriv γ t, deriv (deriv γ) t⟫ ^ 2 ≤ (‖deriv γ t‖ * ‖deriv (deriv γ) t‖) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ h0 h 2
  nlinarith

/-- Curvature is nonnegative. -/
theorem curvature_nonneg (γ : ℝ → E) (t : ℝ) : 0 ≤ curvature γ t := by
  unfold curvature
  positivity

/-- **Junk value.** Where the velocity vanishes, the curvature formula returns `0`. -/
theorem curvature_of_deriv_eq_zero {γ : ℝ → E} {t : ℝ} (h : deriv γ t = 0) :
    curvature γ t = 0 := by
  simp [curvature, h]

/-- A `C²` curve has a differentiable velocity. -/
theorem differentiable_deriv_of_contDiff {γ : ℝ → E} (hγ : ContDiff ℝ 2 γ) :
    Differentiable ℝ (deriv γ) := by
  have h : ContDiff ℝ (1 + 1) γ := one_add_one_eq_two (R := ℕ∞ω) ▸ hγ
  exact ((contDiff_succ_iff_deriv.1 h).2.2).differentiable (by simp)

/-- For a unit-speed `C²` curve, the acceleration is orthogonal to the velocity. -/
theorem inner_deriv_deriv_eq_zero_of_unit_speed {γ : ℝ → E} (hγ : ContDiff ℝ 2 γ)
    (hunit : ∀ t, ‖deriv γ t‖ = 1) (t : ℝ) : ⟪deriv γ t, deriv (deriv γ) t⟫ = 0 := by
  have hd := (differentiable_deriv_of_contDiff hγ t).hasDerivAt
  have hin := HasDerivAt.inner ℝ hd hd
  have hconst : (fun s => ⟪deriv γ s, deriv γ s⟫) = fun _ => (1 : ℝ) := by
    funext s
    rw [real_inner_self_eq_norm_sq, hunit s, one_pow]
  rw [hconst] at hin
  have h0 := hin.unique (hasDerivAt_const t (1 : ℝ))
  have hc := real_inner_comm (deriv γ t) (deriv (deriv γ) t)
  linarith

/-- **Unit-speed curvature.** For a unit-speed `C²` curve, the curvature is `‖γ''‖`, the usual
textbook definition. -/
theorem curvature_eq_norm_of_unit_speed {γ : ℝ → E} (hγ : ContDiff ℝ 2 γ)
    (hunit : ∀ t, ‖deriv γ t‖ = 1) (t : ℝ) : curvature γ t = ‖deriv (deriv γ) t‖ := by
  unfold curvature curvatureRadicand
  rw [inner_deriv_deriv_eq_zero_of_unit_speed hγ hunit t, hunit t]
  simp [Real.sqrt_sq (norm_nonneg _)]

end LeanTheory.Curves
