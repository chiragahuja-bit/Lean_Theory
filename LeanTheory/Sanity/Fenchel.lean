/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Theory.Curves.Fenchel
public import LeanTheory.Sanity.Curves

/-!
# Sanity checks for closed curves and the Fenchel reduction

Adversarial checks of `Kernel/ClosedCurves` and `Theory/Curves/Fenchel`
(`notes/curves/N-C3-fenchel.md`).

* **Concrete instance:** the circle of radius `r > 0` is a closed curve of period `2πr`
  (`isClosedCurve_circle`) with total curvature exactly `2π` (`totalCurvature_circle`).
* **Sharpness of Fenchel:** so the bound `2π` in Fenchel's theorem is attained and cannot be
  raised (`fenchel_sharp`).
* **Non-vacuity and sharpness of the sphere lemma:** the tantrix of the unit circle satisfies
  every hypothesis of `SphereLemma ℂ` and has length exactly `2π` (`sphereLemma_hypotheses_sharp`).
  So `SphereLemma` is not vacuously true, and its constant `2π` cannot be raised either.
-/

@[expose] public section
noncomputable section

namespace LeanTheory.Curves

open scoped RealInnerProductSpace
open Complex Set

/-- **Concrete instance.** The arc-length circle of radius `r > 0` is closed with period `2πr`. -/
theorem isClosedCurve_circle {r : ℝ} (hr : 0 < r) :
    IsClosedCurve (circle r) (2 * Real.pi * r) where
  period_pos := by positivity
  periodic s := by
    unfold circle
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have h : ((s + 2 * Real.pi * r : ℝ) : ℂ) * (I / r) = (s : ℂ) * (I / r) + 2 * Real.pi * I := by
      push_cast
      field_simp
    rw [h, exp_add, exp_two_pi_mul_I, mul_one]

/-- The circle of radius `r > 0` has total curvature exactly `2π`. -/
theorem totalCurvature_circle {r : ℝ} (hr : 0 < r) :
    totalCurvature (circle r) 0 (2 * Real.pi * r) = 2 * Real.pi := by
  unfold totalCurvature
  simp only [curvature_circle hr, norm_deriv_circle hr, mul_one, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul]
  field_simp

/-- **Sharpness of Fenchel's bound.** Some closed regular curve has total curvature exactly
`2π`. -/
theorem fenchel_sharp :
    ∃ (γ : ℝ → ℂ) (L : ℝ), IsRegularCurve γ ∧ IsClosedCurve γ L ∧
      totalCurvature γ 0 L = 2 * Real.pi :=
  ⟨circle 1, 2 * Real.pi * 1, isRegularCurve_circle one_pos, isClosedCurve_circle one_pos,
    totalCurvature_circle one_pos⟩

/-- **Non-vacuity and sharpness of the sphere lemma.** The tantrix of the unit circle satisfies
every hypothesis of `SphereLemma ℂ`, and its length is exactly `2π`. -/
theorem sphereLemma_hypotheses_sharp :
    ∃ (u : ℝ → ℂ) (L : ℝ), 0 < L ∧ ContDiff ℝ 1 u ∧ (∀ t, ‖u t‖ = 1) ∧
      (∀ t, u (t + L) = u t) ∧ (∀ e : ℂ, ∃ s ∈ Ioo 0 L, ⟪e, u s⟫ = 0) ∧
      ∫ t in (0 : ℝ)..L, ‖deriv u t‖ = 2 * Real.pi := by
  have hγ := isRegularCurve_circle (r := 1) one_pos
  have hcl := isClosedCurve_circle (r := 1) one_pos
  refine ⟨unitTangent (circle 1), 2 * Real.pi * 1, hcl.period_pos, contDiff_unitTangent hγ,
    norm_unitTangent hγ, unitTangent_periodic hcl, tantrix_meets_great_circle hγ hcl, ?_⟩
  rw [← totalCurvature_eq_tantrix_length hγ, totalCurvature_circle one_pos]

end LeanTheory.Curves
