/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Kernel.Rupert
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Sanity checks for the Rupert kernel

Adversarial checks of `Kernel/Rupert` (`notes/rupert/N-R1-definition.md`). Each theorem records
the risk it tests.

* **Degenerate (vacuity):** `isRupert_empty`: the empty vertex set is Rupert vacuously. This is a
  known property of the reference statement, not a defect we can remove without changing it;
  every claim about a solid must therefore be about a nonempty vertex set.
* **Degenerate (lower-dimensional sets):** a point (`not_isRupert_singleton`) and a segment
  (`not_isRupert_pair`) are not Rupert: their shadows have empty interior.
* **Counterexample:** the closed unit ball is not Rupert (`not_isRupertSet_closedBall`): every
  shadow is inside the closed unit disk, yet contains two opposite unit points.
* **Risk-specific (strictness):** `passes_without_interior`: if the interior were dropped from
  the definition, every set would pass through itself with the identity pose.
* **Risk-specific (monotonicity in the scale):** `isRupert_of_scaledRupert`: a certified passage of
  a copy scaled by `s ≥ 1` gives `IsRupert`, so a `ScaledRupert` certificate is a genuine
  Nieuwland lower bound and not a different notion.
* **Isometry of rotations:** `norm_toEuclideanLin_of_mem_SO3`.

A concrete polyhedral instance (the cube) needs the shadow checker of `N-R2` and is the first
target of `N-R5`. Until it compiles, `N-R1` is not counted as fully verified.
-/

@[expose] public section
noncomputable section

namespace LeanTheory.Rupert

open scoped Pointwise

/-- **Degenerate case (vacuity).** The empty vertex set is Rupert: its inner shadow is empty. -/
theorem isRupert_empty : IsRupert ∅ := by
  refine ⟨1, one_mem _, 0, 1, one_mem _, ?_⟩
  simp

/-- The interior of the convex hull of a collinear set in the plane is empty. -/
theorem interior_convexHull_eq_empty_of_collinear {s : Set E2} (hs : Collinear ℝ s) :
    interior (convexHull ℝ s) = ∅ := by
  by_contra hne
  have htop := interior_convexHull_nonempty_iff_affineSpan_eq_top.1
    (Set.nonempty_iff_ne_empty.2 hne)
  have h1 := hs.finrank_le_one
  rw [← direction_affineSpan, htop, AffineSubspace.direction_top, finrank_top,
    finrank_euclideanSpace_fin] at h1
  omega

/-- **Degenerate case.** A single point is not Rupert: its shadow is a point, whose interior in
the plane is empty. -/
theorem not_isRupert_singleton (v : E3) : ¬ IsRupert {v} := by
  rw [isRupert_iff_vertices]
  rintro ⟨R₁, -, t, R₂, -, h⟩
  have hc : Collinear ℝ (shadowMap R₂ '' (({v} : Finset E3) : Set E3)) := by
    simpa using collinear_singleton ℝ (shadowMap R₂ v)
  have := h v (Finset.mem_singleton_self v)
  rw [interior_convexHull_eq_empty_of_collinear hc] at this
  exact this

/-- **Degenerate case.** A segment is not Rupert: its shadows are segments, whose interior in the
plane is empty. -/
theorem not_isRupert_pair (v w : E3) : ¬ IsRupert {v, w} := by
  rw [isRupert_iff_vertices]
  rintro ⟨R₁, -, t, R₂, -, h⟩
  have hc : Collinear ℝ (shadowMap R₂ '' (({v, w} : Finset E3) : Set E3)) := by
    simpa [Set.image_insert_eq] using collinear_pair ℝ (shadowMap R₂ v) (shadowMap R₂ w)
  have := h v (by simp)
  rw [interior_convexHull_eq_empty_of_collinear hc] at this
  exact this

/-- **Risk-specific (strictness).** Without the interior, the definition would be trivial: every
set passes through itself with the identity pose and no shift. -/
theorem passes_without_interior (S : Set E3) :
    ∃ R₁ ∈ SO3, ∃ t : E2, ∃ R₂ ∈ SO3,
      (fun p => t + shadowMap R₁ p) '' S ⊆ shadowMap R₂ '' S :=
  ⟨1, one_mem _, 0, 1, one_mem _, by simp⟩

/-- An orthogonal matrix acts on `ℝ³` as a continuous linear map in the unitary group. -/
theorem toEuclideanCLM_mem_unitary {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ unitary (Matrix (Fin 3) (Fin 3) ℝ)) :
    Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) R ∈ unitary (E3 →L[ℝ] E3) := by
  rw [Unitary.mem_iff] at hR ⊢
  refine ⟨?_, ?_⟩
  · rw [← map_star, ← map_mul, hR.1, map_one]
  · rw [← map_star, ← map_mul, hR.2, map_one]

/-- Orthogonal matrices preserve the Euclidean norm. -/
theorem norm_toEuclideanLin_of_mem_unitary {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ unitary (Matrix (Fin 3) (Fin 3) ℝ)) (x : E3) :
    ‖R.toEuclideanLin x‖ = ‖x‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (toEuclideanCLM_mem_unitary hR) x

/-- **Sanity (isometry).** Rotations in `SO(3)` preserve the Euclidean norm. -/
theorem norm_toEuclideanLin_of_mem_SO3 {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ SO3) (x : E3) :
    ‖R.toEuclideanLin x‖ = ‖x‖ :=
  norm_toEuclideanLin_of_mem_unitary hR.1 x

/-- Projection to the plane does not increase the norm. -/
theorem norm_projXY_le (v : E3) : ‖projXY v‖ ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, projXY_apply_zero, projXY_apply_one]
  have := sq_nonneg ‖v 2‖
  linarith

/-- Undoing a rotation: `R (Rᵀ w) = w` for `R ∈ SO(3)`. -/
theorem toEuclideanLin_star_apply {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ SO3) (w : E3) :
    R.toEuclideanLin ((star R).toEuclideanLin w) = w := by
  have hu : R * star R = 1 := (Unitary.mem_iff.1 hR.1).2
  have h := congrArg (fun M => Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) M w) hu
  simp only [map_mul, map_one] at h
  exact h

/-- **Counterexample.** The closed unit ball is not Rupert. Every shadow of a rotated unit ball
lies in the closed unit disk, so the interior of the outer shadow lies in the open unit disk; but
the inner shadow contains the two points `t ± e₀` at distance `2` apart. -/
theorem not_isRupertSet_closedBall : ¬ IsRupertSet (Metric.closedBall (0 : E3) 1) := by
  rintro ⟨R₁, hR₁, t, R₂, hR₂, h⟩
  -- the outer shadow lies in the closed unit disk, so its interior lies in the open unit disk
  have hout : shadowMap R₂ '' Metric.closedBall (0 : E3) 1 ⊆ Metric.closedBall (0 : E2) 1 := by
    rintro _ ⟨p, hp, rfl⟩
    rw [mem_closedBall_zero_iff] at hp ⊢
    calc ‖shadowMap R₂ p‖ ≤ ‖R₂.toEuclideanLin p‖ := norm_projXY_le _
      _ = ‖p‖ := norm_toEuclideanLin_of_mem_SO3 hR₂ p
      _ ≤ 1 := hp
  have hint : interior (shadowMap R₂ '' Metric.closedBall (0 : E3) 1) ⊆ Metric.ball (0 : E2) 1 :=
    (interior_mono hout).trans (by rw [interior_closedBall _ one_ne_zero])
  -- the inner shadow contains `t + c • e₀` for `c = ±1`
  have key : ∀ c : ℝ, |c| ≤ 1 → ‖t + c • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ < 1 := by
    intro c hc
    set p : E3 := (star R₁).toEuclideanLin (c • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    have hp : p ∈ Metric.closedBall (0 : E3) 1 := by
      rw [mem_closedBall_zero_iff, norm_toEuclideanLin_of_mem_unitary (Unitary.star_mem hR₁.1),
        norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
      exact hc
    have himg : t + shadowMap R₁ p ∈ Metric.ball (0 : E2) 1 :=
      hint (h ⟨p, hp, rfl⟩)
    have hsh : shadowMap R₁ p = c • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      simp only [shadowMap, LinearMap.coe_comp, Function.comp_apply, p,
        toEuclideanLin_star_apply hR₁, map_smul]
      congr 1
      ext i
      fin_cases i <;> simp [projXY]
    rw [hsh, mem_ball_zero_iff] at himg
    exact himg
  have h1 := key 1 (by norm_num)
  have h2 := key (-1) (by norm_num)
  have h3 : (2 : ℝ) ≤ ‖t + (1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ +
      ‖t + (-1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ := by
    have := norm_sub_le (t + (1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (t + (-1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have hd : (t + (1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) -
        (t + (-1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
        (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      module
    rw [hd, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_two] at this
    exact this
  linarith

/-- **Risk-specific (monotonicity in the scale).** If the copy of `V` scaled by `s ≥ 1` passes
through `V`, then `V` is Rupert. So a `ScaledRupert` certificate is a lower bound on the
Nieuwland constant in the usual sense. -/
theorem isRupert_of_scaledRupert {V : Finset E3} {s : ℝ} (hs : 1 ≤ s)
    (h : ScaledRupert V s) : IsRupert V := by
  rcases V.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · exact isRupert_empty
  rw [scaledRupert_iff_vertices] at h
  rw [isRupert_iff_vertices]
  obtain ⟨R₁, hR₁, t, R₂, hR₂, h⟩ := h
  set C := interior (convexHull ℝ (shadowMap R₂ '' (V : Set E3)))
  have hC : Convex ℝ C := (convex_convexHull ℝ _).interior
  have hs0 : s ≠ 0 := by positivity
  set c := t + shadowMap R₁ (s • v₀)
  refine ⟨R₁, hR₁, (1 / s) • t + (1 - 1 / s) • c, R₂, hR₂, fun v hv => ?_⟩
  have hcomb : (1 / s) • t + (1 - 1 / s) • c + shadowMap R₁ v =
      (1 / s) • (t + shadowMap R₁ (s • v)) + (1 - 1 / s) • c := by
    rw [map_smul, smul_add (1 / s) t, smul_smul, one_div_mul_cancel hs0, one_smul]
    abel
  rw [hcomb]
  have ha : 0 ≤ 1 / s := by positivity
  have hb : 0 ≤ 1 - 1 / s := by
    rw [sub_nonneg, div_le_one (by positivity)]
    exact hs
  exact hC (h v hv) (h v₀ hv₀) ha hb (by ring)

end LeanTheory.Rupert
