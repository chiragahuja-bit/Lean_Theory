/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Kernel.ClosedCurves
public import LeanTheory.Theory.Curves.Frenet
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Towards Fenchel's theorem: the tantrix

Fenchel's theorem: a closed regular curve has total curvature at least `2π`
(`notes/curves/N-C3-fenchel.md`). The classical proof runs through the **tantrix** `T = γ'/‖γ'‖`,
a closed curve on the unit sphere:

1. `norm_deriv_unitTangent`: `‖T'‖ = κ ‖γ'‖`, so the length of the tantrix equals the total
   curvature (`totalCurvature_eq_tantrix_length`). This holds for every regular `C²` curve, not
   only unit-speed ones.
2. `tantrix_meets_great_circle`: for every vector `e` there is a parameter `s` with
   `⟪e, T s⟫ = 0`. (Rolle's theorem applied to the periodic function `⟪e, γ⟫`.)
3. `SphereLemma E`: every closed `C¹` curve on the unit sphere of `E` that meets every great circle
   has length at least `2π`. This is stated as a `Prop`, **not assumed**.

`fenchel_of_sphereLemma` proves Fenchel's theorem from `SphereLemma E`. So Fenchel's theorem is
reduced, in compiled Lean, to the sphere lemma; proving the sphere lemma is the remaining work
(`N-C3`). The sphere lemma is proved in `Theory/Curves/FenchelTheorem` (`sphereLemma`), which
also states the unconditional `fenchel`; the statements in this file remain conditional.
-/

@[expose] public section
noncomputable section

namespace LeanTheory.Curves

open scoped RealInnerProductSpace ContDiff
open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Step 1: the speed of the tantrix -/

/-- The unit tangent as a function: `T = ‖γ'‖⁻¹ • γ'`. -/
theorem unitTangent_eq (γ : ℝ → E) : unitTangent γ = fun s => ‖deriv γ s‖⁻¹ • deriv γ s := rfl

/-- **Derivative of the tantrix.** For a regular `C²` curve,
`T' = γ''/‖γ'‖ − (⟪γ', γ''⟫ / ‖γ'‖³) γ'`. -/
theorem hasDerivAt_unitTangent {γ : ℝ → E} (hγ : IsRegularCurve γ) (t : ℝ) :
    HasDerivAt (unitTangent γ)
      (‖deriv γ t‖⁻¹ • deriv (deriv γ) t +
        (-(⟪deriv γ t, deriv (deriv γ) t⟫ / ‖deriv γ t‖) / ‖deriv γ t‖ ^ 2) • deriv γ t) t := by
  have hd := (differentiable_deriv_of_contDiff hγ.contDiff t).hasDerivAt
  exact (HasDerivAt.inv_norm hd (hγ.deriv_ne_zero t)).smul hd

/-- **Speed of the tantrix.** For a regular `C²` curve, `‖T'‖ = κ ‖γ'‖`. -/
theorem norm_deriv_unitTangent {γ : ℝ → E} (hγ : IsRegularCurve γ) (t : ℝ) :
    ‖deriv (unitTangent γ) t‖ = curvature γ t * ‖deriv γ t‖ := by
  rw [(hasDerivAt_unitTangent hγ t).deriv]
  set u := deriv γ t
  set v := deriv (deriv γ) t
  set n := ‖u‖ with hn
  have hn0 : n ≠ 0 := norm_ne_zero_iff.2 (hγ.deriv_ne_zero t)
  have hnpos : 0 < n := norm_pos_iff.2 (hγ.deriv_ne_zero t)
  set p := ⟪u, v⟫
  set X := n⁻¹ • v + (-(p / n) / n ^ 2) • u
  have hX2 : ‖X‖ ^ 2 = curvatureRadicand γ t / n ^ 4 := by
    simp only [X, curvatureRadicand]
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm u v]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs, ← hn]
    field_simp
    ring
  have hR := curvature_radicand_nonneg γ t
  have hX : ‖X‖ = √(curvatureRadicand γ t) / n ^ 2 := by
    rw [← Real.sqrt_sq (norm_nonneg X), hX2, Real.sqrt_div' _ (by positivity),
      show n ^ 4 = (n ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hX, curvature, ← hn]
  field_simp

/-- **Total curvature is the length of the tantrix.** -/
theorem totalCurvature_eq_tantrix_length {γ : ℝ → E} (hγ : IsRegularCurve γ) (a b : ℝ) :
    totalCurvature γ a b = ∫ t in a..b, ‖deriv (unitTangent γ) t‖ := by
  unfold totalCurvature
  congr 1
  funext t
  rw [norm_deriv_unitTangent hγ t]

/-! ### Step 2: the tantrix meets every great circle -/

/-- The velocity of a closed curve is periodic. -/
theorem deriv_periodic {γ : ℝ → E} {L : ℝ} (hcl : IsClosedCurve γ L) (t : ℝ) :
    deriv γ (t + L) = deriv γ t := by
  have h : (fun s => γ (s + L)) = γ := funext hcl.periodic
  rw [← deriv_comp_add_const, h]

/-- The tantrix of a closed curve is a closed curve with the same period. -/
theorem unitTangent_periodic {γ : ℝ → E} {L : ℝ} (hcl : IsClosedCurve γ L) (t : ℝ) :
    unitTangent γ (t + L) = unitTangent γ t := by
  simp only [unitTangent, deriv_periodic hcl t]

/-- The tantrix of a regular curve lies on the unit sphere. -/
theorem norm_unitTangent {γ : ℝ → E} (hγ : IsRegularCurve γ) (t : ℝ) : ‖unitTangent γ t‖ = 1 := by
  rw [unitTangent, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (hγ.deriv_ne_zero t))]

/-- **The tantrix meets every great circle.** For every vector `e`, a closed regular curve has a
parameter `s ∈ (0, L)` where its unit tangent is orthogonal to `e`. -/
theorem tantrix_meets_great_circle {γ : ℝ → E} (hγ : IsRegularCurve γ) {L : ℝ}
    (hcl : IsClosedCurve γ L) (e : E) : ∃ s ∈ Ioo 0 L, ⟪e, unitTangent γ s⟫ = 0 := by
  have hdiff : Differentiable ℝ γ := hγ.contDiff.differentiable (by simp)
  have hf : ∀ s, HasDerivAt (fun r => ⟪e, γ r⟫) ⟪e, deriv γ s⟫ s := fun s => by
    simpa using HasDerivAt.inner ℝ (hasDerivAt_const s e) (hdiff s).hasDerivAt
  have hcont : ContinuousOn (fun r => ⟪e, γ r⟫) (Icc 0 L) :=
    (continuous_const.inner hdiff.continuous).continuousOn
  have hper : (fun r => ⟪e, γ r⟫) 0 = (fun r => ⟪e, γ r⟫) L := by
    simp only
    rw [← zero_add L, hcl.periodic 0]
  obtain ⟨s, hs, hd⟩ := exists_deriv_eq_zero hcl.period_pos hcont hper
  refine ⟨s, hs, ?_⟩
  rw [(hf s).deriv] at hd
  rw [unitTangent, real_inner_smul_right, hd, mul_zero]

/-- The tantrix of a closed regular curve lies in no open hemisphere. -/
theorem tantrix_not_in_open_hemisphere {γ : ℝ → E} (hγ : IsRegularCurve γ) {L : ℝ}
    (hcl : IsClosedCurve γ L) (e : E) : ¬ ∀ s, 0 < ⟪e, unitTangent γ s⟫ := by
  intro h
  obtain ⟨s, -, hs⟩ := tantrix_meets_great_circle hγ hcl e
  exact (h s).ne' hs

/-! ### Step 3: Fenchel's theorem from the sphere lemma -/

/-- **The sphere lemma** (stated, not assumed): every closed `C¹` curve on the unit sphere of `E`
that meets every great circle has length at least `2π`. -/
def SphereLemma (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ (u : ℝ → E) (L : ℝ), 0 < L → ContDiff ℝ 1 u → (∀ t, ‖u t‖ = 1) →
    (∀ t, u (t + L) = u t) → (∀ e : E, ∃ s ∈ Ioo 0 L, ⟪e, u s⟫ = 0) →
    2 * Real.pi ≤ ∫ t in (0 : ℝ)..L, ‖deriv u t‖

/-- The tantrix of a regular `C²` curve is `C¹`. -/
theorem contDiff_unitTangent {γ : ℝ → E} (hγ : IsRegularCurve γ) :
    ContDiff ℝ 1 (unitTangent γ) := by
  have h : ContDiff ℝ (1 + 1) γ := one_add_one_eq_two (R := ℕ∞ω) ▸ hγ.contDiff
  have hd : ContDiff ℝ 1 (deriv γ) := (contDiff_succ_iff_deriv.1 h).2.2
  rw [unitTangent_eq]
  exact ((ContDiff.norm ℝ hd hγ.deriv_ne_zero).inv fun s =>
    norm_ne_zero_iff.2 (hγ.deriv_ne_zero s)).smul hd

/-- **Fenchel's theorem, conditional on the sphere lemma.** If `SphereLemma E` holds, every closed
regular `C²` curve in `E` has total curvature at least `2π`. -/
theorem fenchel_of_sphereLemma (hS : SphereLemma E) {γ : ℝ → E} (hγ : IsRegularCurve γ) {L : ℝ}
    (hcl : IsClosedCurve γ L) : 2 * Real.pi ≤ totalCurvature γ 0 L := by
  rw [totalCurvature_eq_tantrix_length hγ]
  exact hS (unitTangent γ) L hcl.period_pos (contDiff_unitTangent hγ) (norm_unitTangent hγ)
    (unitTangent_periodic hcl) (tantrix_meets_great_circle hγ hcl)

end LeanTheory.Curves
