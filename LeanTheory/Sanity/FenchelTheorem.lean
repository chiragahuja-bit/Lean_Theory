/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Theory.Curves.FenchelTheorem
public import LeanTheory.Sanity.Fenchel
public import LeanTheory.Kernel.SpaceCurves

/-!
# Sanity checks for Fenchel's theorem

Checks of `Theory/Curves/FenchelTheorem.fenchel` (`notes/curves/N-C3-fenchel.md`).

* **The intended spaces:** `fenchel` applies to space curves in `ℝ³` (`fenchel_E3`) and to plane
  curves in `ℂ` (`fenchel_complex`); the `CompleteSpace` hypothesis is found automatically.
* **Equality case:** the circle meets the bound exactly (`fenchel_sharp`, `Sanity/Fenchel`), and
  `fenchel` agrees with that computation (`fenchel_circle`).
* **Multiply traversed curves:** the circle traversed twice (period `4πr`) is a closed curve in the
  sense of `IsClosedCurve`, with total curvature `4π` (`totalCurvature_circle_twice`); `fenchel`
  allows it and its bound is not sharp there. So `IsClosedCurve` does not demand a minimal period,
  and Fenchel's bound is a lower bound, not an equality.
-/

@[expose] public section
noncomputable section

namespace LeanTheory.Curves

open Real

/-- **Fenchel in `ℝ³`.** -/
theorem fenchel_E3 {γ : ℝ → E3} (hγ : IsRegularCurve γ) {L : ℝ} (hcl : IsClosedCurve γ L) :
    2 * π ≤ totalCurvature γ 0 L :=
  fenchel hγ hcl

/-- **Fenchel in the plane `ℂ`.** -/
theorem fenchel_complex {γ : ℝ → ℂ} (hγ : IsRegularCurve γ) {L : ℝ} (hcl : IsClosedCurve γ L) :
    2 * π ≤ totalCurvature γ 0 L :=
  fenchel hγ hcl

/-- `fenchel` applied to the circle is consistent with the exact value `2π`. -/
theorem fenchel_circle {r : ℝ} (hr : 0 < r) :
    2 * π ≤ totalCurvature (circle r) 0 (2 * π * r) ∧
      totalCurvature (circle r) 0 (2 * π * r) = 2 * π :=
  ⟨fenchel (isRegularCurve_circle hr) (isClosedCurve_circle hr), totalCurvature_circle hr⟩

/-- The circle traversed twice: period `4πr` is also a period. -/
theorem isClosedCurve_circle_twice {r : ℝ} (hr : 0 < r) :
    IsClosedCurve (circle r) (2 * (2 * π * r)) where
  period_pos := by positivity
  periodic s := by
    have h := (isClosedCurve_circle hr).periodic
    rw [show s + 2 * (2 * π * r) = (s + 2 * π * r) + 2 * π * r by ring, h, h]

/-- **Multiply traversed curves.** The circle traversed twice has total curvature `4π`. -/
theorem totalCurvature_circle_twice {r : ℝ} (hr : 0 < r) :
    totalCurvature (circle r) 0 (2 * (2 * π * r)) = 2 * (2 * π) := by
  unfold totalCurvature
  simp only [curvature_circle hr, norm_deriv_circle hr, mul_one, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul]
  field_simp

end LeanTheory.Curves
