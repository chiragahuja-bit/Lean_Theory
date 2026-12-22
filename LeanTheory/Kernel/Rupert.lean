/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Kernel: the Rupert property

This is a **kernel file** for the Rupert track (`notes/rupert/N-R1-definition.md`). It fixes the
meaning of every later `IsRupert` theorem. It contains definitions only, plus the lemmas that
reduce them to finitely many vertex conditions; there are no laws and no axioms.

A set `S ⊆ ℝ³` *passes through* a set `T` if, after rotating each copy and looking down the
`z`-axis, the shadow of the first (shifted in the plane) lies in the **interior** of the shadow of
the second. A straight tunnel in the `z` direction through `T` then lets `S` pass.

* `projXY`: the projection `ℝ³ → ℝ²`, `(x, y, z) ↦ (x, y)`, as a linear map;
* `shadowMap R`: rotate by the matrix `R`, then project;
* `PassesThrough A B`: rotations `R₁, R₂ ∈ SO(3)` and a shift `t ∈ ℝ²` with
  `t + shadow(R₁ A) ⊆ interior (shadow (R₂ B))`;
* `IsRupertSet S := PassesThrough S S`;
* `IsRupert V`: the convex polyhedron with vertex set `V` is Rupert. The statement is the same as
  the `IsRupert` of the Noperthedron Lean project and of Formal Conjectures
  (`isRupert_iff_reference`);
* `ScaledRupert V s`: the copy scaled by `s` passes through the original. A certified
  `ScaledRupert V s` is a lower bound `s ≤` the Nieuwland constant of `V`. We deliberately do not
  define the Nieuwland constant as a real supremum: `sSup` of an empty or unbounded set of reals
  is a junk value, and every claim we need is a lower bound.

Main reduction: `isRupert_iff_vertices`. A polyhedron is Rupert iff some pose puts **every shifted
inner vertex shadow** in the interior of the convex hull of the outer vertex shadows. Certificates
(`N-R2`) check exactly this.

Scope: the empty vertex set satisfies `IsRupert` vacuously (`Sanity/Rupert.isRupert_empty`), as it
does in the reference statement. Claims about solids always concern nonempty vertex sets with
nonempty interior.
-/

@[expose] public section
noncomputable section

namespace LeanTheory.Rupert

open scoped Pointwise

/-- Euclidean 3-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The Euclidean plane. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The rotation group `SO(3)`, as a set of real `3 × 3` matrices. -/
abbrev SO3 : Submonoid (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The projection `(x, y, z) ↦ (x, y)` that forgets the third coordinate. -/
def projXY : E3 →ₗ[ℝ] E2 where
  toFun v := !₂[v 0, v 1]
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' c x := by
    ext i
    fin_cases i <;> simp

@[simp]
theorem projXY_apply_zero (v : E3) : projXY v 0 = v 0 := rfl

@[simp]
theorem projXY_apply_one (v : E3) : projXY v 1 = v 1 := rfl

/-- The shadow map of a pose: rotate by `R`, then project to the `xy`-plane. -/
def shadowMap (R : Matrix (Fin 3) (Fin 3) ℝ) : E3 →ₗ[ℝ] E2 :=
  projXY ∘ₗ R.toEuclideanLin

/-- `A` passes through `B`: there are rotations `R₁, R₂ ∈ SO(3)` and a shift `t` such that the
shifted shadow of `R₁ A` lies in the interior of the shadow of `R₂ B`. -/
def PassesThrough (A B : Set E3) : Prop :=
  ∃ R₁ ∈ SO3, ∃ t : E2, ∃ R₂ ∈ SO3,
    (fun p => t + shadowMap R₁ p) '' A ⊆ interior (shadowMap R₂ '' B)

/-- A set is Rupert if it passes through itself. -/
def IsRupertSet (S : Set E3) : Prop := PassesThrough S S

/-- The convex polyhedron with vertex set `V` is Rupert. -/
def IsRupert (V : Finset E3) : Prop := IsRupertSet (convexHull ℝ (V : Set E3))

/-- The copy of the polyhedron `V` scaled by `s` passes through the polyhedron itself. For
`s ≥ 1` this implies `IsRupert V` (proved in `Sanity/Rupert`), and it certifies the lower bound
`s` on the Nieuwland constant of `V`. -/
def ScaledRupert (V : Finset E3) (s : ℝ) : Prop :=
  PassesThrough (s • convexHull ℝ (V : Set E3)) (convexHull ℝ (V : Set E3))

/-- The reference statement of the Rupert property (Noperthedron Lean project, Formal
Conjectures), written with set-builder notation. -/
theorem isRupert_iff_reference (V : Finset E3) :
    IsRupert V ↔
      ∃ R₁ ∈ SO3, ∃ t : E2, ∃ R₂ ∈ SO3,
        let hull := convexHull ℝ (V : Set E3)
        let inner := { t + projXY (R₁.toEuclideanLin p) | p ∈ hull }
        let outer := { projXY (R₂.toEuclideanLin p) | p ∈ hull }
        inner ⊆ interior outer :=
  Iff.rfl

/-- For a convex set `C`, the convex hull of `A` lies in the interior of `C` iff `A` does. -/
theorem convexHull_subset_interior_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {A C : Set E} (hC : Convex ℝ C) :
    convexHull ℝ A ⊆ interior C ↔ A ⊆ interior C :=
  ⟨fun h => (subset_convexHull ℝ A).trans h, fun h => convexHull_min h hC.interior⟩

/-- The shifted shadow map `p ↦ t + shadowMap R p` is affine. -/
def shiftedShadow (R : Matrix (Fin 3) (Fin 3) ℝ) (t : E2) : E3 →ᵃ[ℝ] E2 where
  toFun p := t + shadowMap R p
  linear := shadowMap R
  map_vadd' p v := by
    simp only [vadd_eq_add, map_add]
    abel

@[simp]
theorem shiftedShadow_apply (R : Matrix (Fin 3) (Fin 3) ℝ) (t : E2) (p : E3) :
    shiftedShadow R t p = t + shadowMap R p := rfl

/-- **Vertex reduction** for `PassesThrough` between convex hulls: the hull of `A` passes through
the hull of `B` in a given pose iff every shifted shadow of a point of `A` lies in the interior of
the convex hull of the shadows of `B`. -/
theorem passesThrough_convexHull_iff (A B : Set E3) :
    PassesThrough (convexHull ℝ A) (convexHull ℝ B) ↔
      ∃ R₁ ∈ SO3, ∃ t : E2, ∃ R₂ ∈ SO3,
        ∀ a ∈ A, t + shadowMap R₁ a ∈ interior (convexHull ℝ (shadowMap R₂ '' B)) := by
  unfold PassesThrough
  refine exists_congr fun R₁ => and_congr_right fun _ => exists_congr fun t =>
    exists_congr fun R₂ => and_congr_right fun _ => ?_
  have hin : (fun p => t + shadowMap R₁ p) '' convexHull ℝ A =
      convexHull ℝ (shiftedShadow R₁ t '' A) :=
    (shiftedShadow R₁ t).image_convexHull A
  rw [hin, (shadowMap R₂).image_convexHull B,
    convexHull_subset_interior_iff (convex_convexHull ℝ _), Set.image_subset_iff]
  rfl

/-- **Vertex reduction** for polyhedra: `V` is Rupert iff some pose puts every shifted inner
vertex shadow in the interior of the convex hull of the outer vertex shadows. -/
theorem isRupert_iff_vertices (V : Finset E3) :
    IsRupert V ↔
      ∃ R₁ ∈ SO3, ∃ t : E2, ∃ R₂ ∈ SO3,
        ∀ v ∈ V, t + shadowMap R₁ v ∈ interior (convexHull ℝ (shadowMap R₂ '' (V : Set E3))) :=
  passesThrough_convexHull_iff _ _

/-- **Vertex reduction** for scaled copies: the copy scaled by `s` passes through `V` iff some pose
puts every shifted shadow of a scaled vertex `s • v` in the interior of the convex hull of the
outer vertex shadows. -/
theorem scaledRupert_iff_vertices (V : Finset E3) (s : ℝ) :
    ScaledRupert V s ↔
      ∃ R₁ ∈ SO3, ∃ t : E2, ∃ R₂ ∈ SO3,
        ∀ v ∈ V, t + shadowMap R₁ (s • v) ∈
          interior (convexHull ℝ (shadowMap R₂ '' (V : Set E3))) := by
  unfold ScaledRupert
  rw [← convexHull_smul, passesThrough_convexHull_iff]
  simp only [← Set.image_smul, Set.forall_mem_image, Finset.mem_coe]

end LeanTheory.Rupert
