/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Theory.Curves.Fenchel
public import LeanTheory.Theory.Curves.SphereAngle
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Fenchel's theorem

**Theorem** (`fenchel`). In a complete real inner product space (for example `ℝ³`, `ℂ` or any
`ℝⁿ`), every closed regular `C²` curve has total curvature at least `2π`:

`2π ≤ ∫₀ᴸ κ(t) ‖γ'(t)‖ dt`.

The proof completes the reduction of `Theory/Curves/Fenchel` by proving the sphere lemma
(`sphereLemma`): a closed `C¹` curve on the unit sphere that meets every great circle has length
at least `2π` (`notes/curves/N-C3-fenchel.md`, SL1–SL5).

**Proof of the sphere lemma.** Suppose the length `ℓ` is less than `2π`.

* Split the curve at `s₁` into two arcs of length `ℓ/2` (intermediate value theorem for
  `s ↦ ∫₀ˢ ‖u'‖`), from `p = u 0 = u L` to `q = u s₁` and back.
* The curve meets the great circle orthogonal to `m = p + q` at some `x = u s`. There
  `⟪p, x⟫ = −⟪q, x⟫`, so `angle p x + angle x q = π` (`angle_add_angle_eq_pi_of_inner_add`).
* The point `x` lies on one of the two arcs. Applying "angle ≤ arc length"
  (`angle_le_integral_norm_deriv`) to both pieces of that arc gives
  `angle p x + angle x q ≤ ℓ/2 < π`. Contradiction.

(The usual argument first shows `p ≠ −q`; this version does not need it.)
-/

@[expose] public section
noncomputable section

namespace LeanTheory.Curves

open scoped RealInnerProductSpace
open InnerProductGeometry Real Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For unit vectors, `angle x y = arccos ⟪x, y⟫`. -/
theorem angle_eq_arccos_inner {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    angle x y = arccos ⟪x, y⟫ := by
  rw [angle, hx, hy, mul_one, div_one]

/-- If the unit vector `x` lies on the great circle orthogonal to `p + q`, then the path
`p → x → q` makes total angle `π`. -/
theorem angle_add_angle_eq_pi_of_inner_add {p q x : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hx : ‖x‖ = 1) (h : ⟪p + q, x⟫ = 0) : angle p x + angle x q = π := by
  rw [inner_add_left] at h
  have hqx : ⟪x, q⟫ = -⟪p, x⟫ := by rw [real_inner_comm]; linarith
  rw [angle_eq_arccos_inner hp hx, angle_eq_arccos_inner hx hq, hqx, arccos_neg]
  ring

/-- **The sphere lemma.** In a complete real inner product space, a closed `C¹` curve on the unit
sphere that meets every great circle has length at least `2π`. -/
theorem sphereLemma [CompleteSpace E] : SphereLemma E := by
  intro u L hL hu hn hper hmeet
  by_contra hlt
  rw [not_le] at hlt
  set ℓ := ∫ t in (0 : ℝ)..L, ‖deriv u t‖ with hℓ
  have hc : Continuous fun t => ‖deriv u t‖ := (hu.continuous_deriv le_rfl).norm
  have hint : ∀ a b, IntervalIntegrable (fun t => ‖deriv u t‖) MeasureTheory.volume a b :=
    fun a b => hc.intervalIntegrable a b
  have hℓ0 : 0 ≤ ℓ := intervalIntegral.integral_nonneg hL.le fun _ _ => norm_nonneg _
  -- SL2: split the curve into two arcs of length `ℓ / 2`
  set F : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, ‖deriv u t‖
  have hF : Continuous F := intervalIntegral.continuous_primitive hint 0
  obtain ⟨s₁, hs₁, hFs₁⟩ : ∃ s₁ ∈ Icc 0 L, F s₁ = ℓ / 2 := by
    have h0 : F 0 = 0 := by simp [F]
    have hLF : F L = ℓ := rfl
    exact intermediate_value_Icc hL.le hF.continuousOn
      ⟨by rw [h0]; linarith, by rw [hLF]; linarith⟩
  simp only [F] at hFs₁
  have harc2 : ∫ t in s₁..L, ‖deriv u t‖ = ℓ / 2 := by
    have := intervalIntegral.integral_add_adjacent_intervals (hint 0 s₁) (hint s₁ L)
    linarith
  -- the point on the great circle orthogonal to `p + q`
  have hpL : u L = u 0 := by simpa using hper 0
  obtain ⟨s, hs, hms⟩ := hmeet (u 0 + u s₁)
  have hsum := angle_add_angle_eq_pi_of_inner_add (hn 0) (hn s₁) (hn s) hms
  have hhalf : ℓ / 2 < π := by linarith
  rcases le_total s s₁ with h | h
  · -- `x` on the first arc `[0, s₁]`
    have h1 := angle_le_integral_norm_deriv hu hn hs.1.le
    have h2 := angle_le_integral_norm_deriv hu hn h
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hint 0 s) (hint s s₁)
    linarith
  · -- `x` on the second arc `[s₁, L]`
    have h1 := angle_le_integral_norm_deriv hu hn h
    have h2 := angle_le_integral_norm_deriv hu hn hs.2.le
    rw [hpL] at h2
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hint s₁ s) (hint s L)
    rw [angle_comm (u s₁) (u s)] at h1
    rw [angle_comm (u s) (u 0)] at h2
    linarith

/-- **Fenchel's theorem.** In a complete real inner product space, every closed regular `C²` curve
has total curvature at least `2π`. -/
theorem fenchel [CompleteSpace E] {γ : ℝ → E} (hγ : IsRegularCurve γ) {L : ℝ}
    (hcl : IsClosedCurve γ L) : 2 * π ≤ totalCurvature γ 0 L :=
  fenchel_of_sphereLemma sphereLemma hγ hcl

end LeanTheory.Curves
