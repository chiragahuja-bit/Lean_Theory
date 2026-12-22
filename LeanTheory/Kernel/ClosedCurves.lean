/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Kernel.Curves

/-!
# Kernel: closed curves and total curvature

This is a **kernel file** for Fenchel's theorem (`notes/curves/N-C3-fenchel.md`). It fixes the
meaning of the headline claim `2π ≤ totalCurvature γ 0 L`. Definitions only; no laws, no axioms.

* `IsClosedCurve γ L`: `γ` is periodic with period `L > 0`, so `γ` on `[0, L]` is a closed curve
  traversed once (or several times: a multiply traversed curve only has larger total curvature).
* `totalCurvature γ a b = ∫_a^b κ(t) ‖γ'(t)‖ dt`: the integral of curvature with respect to arc
  length, so it does not depend on the parametrization.
-/

@[expose] public section
noncomputable section

namespace LeanTheory.Curves

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `γ` is a closed curve of period `L`: `L > 0` and `γ (t + L) = γ t` for all `t`. -/
structure IsClosedCurve (γ : ℝ → E) (L : ℝ) : Prop where
  /-- The period is positive. -/
  period_pos : 0 < L
  /-- The curve is `L`-periodic. -/
  periodic : ∀ t, γ (t + L) = γ t

/-- The total curvature `∫_a^b κ(t) ‖γ'(t)‖ dt` (curvature integrated against arc length). -/
def totalCurvature (γ : ℝ → E) (a b : ℝ) : ℝ := ∫ t in a..b, curvature γ t * ‖deriv γ t‖

end LeanTheory.Curves
