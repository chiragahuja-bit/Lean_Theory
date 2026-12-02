/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Angle is at most arc length on the unit sphere

Step SL1 of the sphere lemma (`notes/curves/N-C3-fenchel.md`):

> `angle_le_integral_norm_deriv`: if `u : ℝ → E` is `C¹` with `‖u t‖ = 1` for all `t`, and
> `a ≤ b`, then `angle (u a) (u b) ≤ ∫ₐᵇ ‖u'‖`.

On the unit sphere, the angle between two points is their great-circle distance, so this says no
curve on the sphere is shorter than the great-circle arc.

**Proof.**

1. *Local estimate* (`angle_le_one_add_mul_norm_sub`): for unit vectors with `‖x − y‖ ≤ η/2`
   (`0 < η ≤ 1`), `angle x y ≤ (1 + η) ‖x − y‖`. Here `⟪x, y⟫ = 1 − ‖x − y‖²/2`, and
   `Real.cos_bound` controls `cos ((1 + η) ‖x − y‖)`.
2. *Chord ≤ arc* (`norm_sub_le_integral_norm_deriv`): `‖u t₂ − u t₁‖ ≤ ∫_{t₁}^{t₂} ‖u'‖`.
3. *Partition*: cut `[a, b]` into `N` equal pieces, fine enough that every chord is at most `η/2`.
   The angle triangle inequality (`angle_le_sum_angle`) and steps 1–2 give
   `angle (u a) (u b) ≤ (1 + η) ∫ₐᵇ ‖u'‖`.
4. Let `η → 0`.
-/

@[expose] public section
noncomputable section

namespace LeanTheory.Curves

open scoped RealInnerProductSpace ContDiff
open InnerProductGeometry Real Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Step 1: the local estimate -/

/-- For unit vectors, `⟪x, y⟫ = 1 − ‖x − y‖²/2`. -/
theorem inner_eq_of_norm_eq_one {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ⟪x, y⟫ = 1 - ‖x - y‖ ^ 2 / 2 := by
  rw [norm_sub_sq_real, hx, hy]
  ring

/-- For unit vectors, the angle is `arccos (1 − ‖x − y‖²/2)`. -/
theorem angle_eq_arccos_of_norm_eq_one {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    angle x y = arccos (1 - ‖x - y‖ ^ 2 / 2) := by
  rw [angle, hx, hy, mul_one, div_one, inner_eq_of_norm_eq_one hx hy]

/-- **Local estimate.** For unit vectors at distance at most `η/2` (`0 < η ≤ 1`),
`angle x y ≤ (1 + η) ‖x − y‖`. -/
theorem angle_le_one_add_mul_norm_sub {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hd : ‖x - y‖ ≤ η / 2) :
    angle x y ≤ (1 + η) * ‖x - y‖ := by
  rw [angle_eq_arccos_of_norm_eq_one hx hy]
  set d := ‖x - y‖ with hd_def
  set K := 1 + η with hK
  have hd0 : 0 ≤ d := norm_nonneg _
  have hz0 : 0 ≤ K * d := by positivity
  have hz1 : K * d ≤ 1 := by nlinarith
  -- Taylor bound for cos
  have hcos : cos (K * d) ≤ 1 - (K * d) ^ 2 / 2 + (K * d) ^ 4 * (5 / 96) := by
    have h := Real.cos_bound (x := K * d) (by rw [abs_of_nonneg hz0]; exact hz1)
    rw [abs_of_nonneg hz0] at h
    linarith [le_abs_self (cos (K * d) - (1 - (K * d) ^ 2 / 2))]
  have hK4 : K ^ 4 ≤ 16 := by
    have : K ≤ 2 := by linarith
    have hK0 : 0 ≤ K := by linarith
    calc K ^ 4 ≤ 2 ^ 4 := by gcongr
      _ = 16 := by norm_num
  have hd2 : d ^ 2 ≤ η / 4 := by nlinarith
  have hb : 5 * K ^ 4 * d ^ 2 / 96 ≤ (K ^ 2 - 1) / 2 := by
    have : K ^ 4 * d ^ 2 ≤ 16 * (η / 4) :=
      mul_le_mul hK4 hd2 (sq_nonneg d) (by norm_num)
    nlinarith
  have hcos' : cos (K * d) ≤ 1 - d ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_left hb (sq_nonneg d)
    nlinarith
  calc arccos (1 - d ^ 2 / 2) ≤ arccos (cos (K * d)) := arccos_le_arccos hcos'
    _ = K * d := arccos_cos hz0 (by linarith [two_le_pi])

/-! ### Step 2: chord ≤ arc -/

variable [CompleteSpace E]

/-- **Chord ≤ arc.** For a `C¹` curve and `t₁ ≤ t₂`, `‖u t₂ − u t₁‖ ≤ ∫_{t₁}^{t₂} ‖u'‖`. -/
theorem norm_sub_le_integral_norm_deriv {u : ℝ → E} (hu : ContDiff ℝ 1 u) {t₁ t₂ : ℝ}
    (h : t₁ ≤ t₂) : ‖u t₂ - u t₁‖ ≤ ∫ t in t₁..t₂, ‖deriv u t‖ := by
  have hd : Differentiable ℝ u := hu.differentiable one_ne_zero
  have hc : Continuous (deriv u) := hu.continuous_deriv le_rfl
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (hd x).hasDerivAt)
    (hc.intervalIntegrable _ _)]
  exact intervalIntegral.norm_integral_le_integral_norm h

/-- **Chord ≤ const × length.** If `‖u'‖ ≤ M` on `[a, b]` and `[t₁, t₂] ⊆ [a, b]`, then
`‖u t₂ − u t₁‖ ≤ M (t₂ − t₁)`. -/
theorem norm_sub_le_of_bound {u : ℝ → E} (hu : ContDiff ℝ 1 u) {a b M t₁ t₂ : ℝ}
    (hM : ∀ x ∈ Icc a b, ‖deriv u x‖ ≤ M) (h1 : a ≤ t₁) (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ b) :
    ‖u t₂ - u t₁‖ ≤ M * (t₂ - t₁) := by
  have hd : Differentiable ℝ u := hu.differentiable one_ne_zero
  have hc : Continuous (deriv u) := hu.continuous_deriv le_rfl
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (hd x).hasDerivAt)
    (hc.intervalIntegrable _ _)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₁) (b := t₂) (C := M)
    (f := deriv u) (fun x hx => by
      rw [uIoc_of_le h12] at hx
      exact hM x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  rwa [abs_of_nonneg (by linarith)] at this

/-! ### Step 3: the partition argument -/

omit [CompleteSpace E] in
/-- **Angle triangle inequality along a chain** of nonzero vectors. -/
theorem angle_le_sum_angle (f : ℕ → E) (hf : ∀ k, f k ≠ 0) (N : ℕ) :
    angle (f 0) (f N) ≤ ∑ k ∈ Finset.range N, angle (f k) (f (k + 1)) := by
  induction N with
  | zero => simp [angle_self (hf 0)]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (angle_le_angle_add_angle _ (f n) _).trans (by linarith)

/-- For every `η ∈ (0, 1]`: `angle (u a) (u b) ≤ (1 + η) ∫ₐᵇ ‖u'‖`. -/
theorem angle_le_one_add_mul_integral {u : ℝ → E} (hu : ContDiff ℝ 1 u) (hn : ∀ t, ‖u t‖ = 1)
    {a b : ℝ} (hab : a ≤ b) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    angle (u a) (u b) ≤ (1 + η) * ∫ t in a..b, ‖deriv u t‖ := by
  have hc : Continuous (deriv u) := hu.continuous_deriv le_rfl
  -- a bound `M` for `‖u'‖` on `[a, b]`
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.continuousOn (s := Icc a b))
  set M := max C 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM : ∀ x ∈ Icc a b, ‖deriv u x‖ ≤ M := fun x hx => by
    have := hC x hx
    exact this.trans (le_max_left _ _)
  -- the number of pieces
  obtain ⟨n, hn'⟩ := exists_nat_gt (M * (b - a) / (η / 2))
  set N : ℕ := n + 1
  have hN : (0 : ℝ) < N := by positivity
  set h := (b - a) / N
  have hh0 : 0 ≤ h := div_nonneg (by linarith) hN.le
  set t : ℕ → ℝ := fun k => a + k * h
  have ht0 : t 0 = a := by simp [t]
  have htN : t N = b := by simp only [t, h]; field_simp; ring
  have ht_mono : ∀ k, t k ≤ t (k + 1) := fun k => by simp only [t]; push_cast; nlinarith
  have hMh : M * h ≤ η / 2 := by
    have hlt : M * (b - a) / (η / 2) < N := by
      have : (n : ℝ) < N := by simp [N]
      linarith
    rw [div_lt_iff₀ (by positivity)] at hlt
    simp only [h]
    rw [mul_div_assoc', div_le_iff₀ hN]
    nlinarith
  -- each chord is short
  have hchord : ∀ k < N, ‖u (t (k + 1)) - u (t k)‖ ≤ η / 2 := fun k hk => by
    have hk' : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
    have h1 : a ≤ t k := by simp only [t]; nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    have h2 : t (k + 1) ≤ b := by
      have : t (k + 1) ≤ t N := by simp only [t]; push_cast; nlinarith
      rwa [htN] at this
    have := norm_sub_le_of_bound hu hM h1 (ht_mono k) h2
    have hdiff : t (k + 1) - t k = h := by simp only [t]; push_cast; ring
    rw [hdiff] at this
    exact this.trans hMh
  have hu0 : ∀ s, u s ≠ 0 := fun s h0 => by simpa [h0] using hn s
  calc angle (u a) (u b) = angle (u (t 0)) (u (t N)) := by rw [ht0, htN]
    _ ≤ ∑ k ∈ Finset.range N, angle (u (t k)) (u (t (k + 1))) :=
        angle_le_sum_angle (fun k => u (t k)) (fun k => hu0 _) N
    _ ≤ ∑ k ∈ Finset.range N, (1 + η) * ∫ s in t k..t (k + 1), ‖deriv u s‖ := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' := Finset.mem_range.1 hk
        rw [angle_comm]
        calc angle (u (t (k + 1))) (u (t k)) ≤ (1 + η) * ‖u (t (k + 1)) - u (t k)‖ :=
              angle_le_one_add_mul_norm_sub (hn _) (hn _) hη hη1 (hchord k hk')
          _ ≤ _ := by gcongr; exact norm_sub_le_integral_norm_deriv hu (ht_mono k)
    _ = (1 + η) * ∫ s in t 0..t N, ‖deriv u s‖ := by
        rw [← Finset.mul_sum, intervalIntegral.sum_integral_adjacent_intervals fun k _ =>
          (hc.norm.intervalIntegrable _ _)]
    _ = (1 + η) * ∫ s in a..b, ‖deriv u s‖ := by rw [ht0, htN]

/-! ### Step 4: the limit -/

/-- **SL1: angle ≤ arc length on the unit sphere.** If `u` is `C¹` with values on the unit sphere
and `a ≤ b`, then `angle (u a) (u b) ≤ ∫ₐᵇ ‖u'‖`. -/
theorem angle_le_integral_norm_deriv {u : ℝ → E} (hu : ContDiff ℝ 1 u) (hn : ∀ t, ‖u t‖ = 1)
    {a b : ℝ} (hab : a ≤ b) : angle (u a) (u b) ≤ ∫ t in a..b, ‖deriv u t‖ := by
  set I := ∫ t in a..b, ‖deriv u t‖
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set η := min 1 (ε / (I + 1))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηI : η * I ≤ ε := by
    have h1 : η ≤ ε / (I + 1) := min_le_right _ _
    calc η * I ≤ ε / (I + 1) * I := by gcongr
      _ ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
  have := angle_le_one_add_mul_integral hu hn hab hη hη1
  linarith

end LeanTheory.Curves
