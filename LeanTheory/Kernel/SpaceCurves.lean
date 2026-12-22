/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Kernel.Curves
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Kernel: space curves, the cross product and torsion

This is a **kernel file** for the curves track (`notes/curves/N-C2-frenet.md`). It specializes
`Kernel/Curves` to curves in `ℝ³` and defines torsion. Definitions and their basic properties
only; there are no laws and no axioms.

* `vec3 x y z`: the vector `(x, y, z)` of `ℝ³ = EuclideanSpace ℝ (Fin 3)`, with coordinate,
  norm and inner product formulas and a derivative rule `HasDerivAt.vec3`;
* `cross u v`: the cross product, equal to Mathlib's `crossProduct` (`cross_eq_crossProduct`);
* **Lagrange's identity** `norm_cross_sq`: `‖u × v‖² = ‖u‖² ‖v‖² − ⟪u, v⟫²`;
* `curvature_eq_norm_cross`: for space curves, our dimension-free curvature equals the textbook
  `‖γ' × γ''‖ / ‖γ'‖³`;
* `torsion γ t = ⟪γ' × γ'', γ'''⟫ / ‖γ' × γ''‖²`.

**Junk value.** Torsion divides by `‖γ' × γ''‖²`, which vanishes exactly where `γ'` and `γ''` are
parallel: where the velocity vanishes or the curvature is `0`. There torsion is `0` by convention
(`torsion_of_cross_eq_zero`). Torsion is meaningful only where `κ > 0`; every theorem about it
must assume that.
-/

@[expose] public section
noncomputable section

namespace LeanTheory.Curves

open scoped RealInnerProductSpace Matrix

/-- Euclidean 3-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The vector `(x, y, z)` of `ℝ³`. -/
def vec3 (x y z : ℝ) : E3 := !₂[x, y, z]

@[simp] theorem vec3_apply_zero (x y z : ℝ) : vec3 x y z 0 = x := rfl
@[simp] theorem vec3_apply_one (x y z : ℝ) : vec3 x y z 1 = y := rfl
@[simp] theorem vec3_apply_two (x y z : ℝ) : vec3 x y z 2 = z := rfl

/-- Every vector of `ℝ³` is `vec3` of its coordinates. -/
theorem eq_vec3 (v : E3) : v = vec3 (v 0) (v 1) (v 2) := by
  ext i
  fin_cases i <;> rfl

/-- `vec3` as a combination of the standard basis vectors. -/
theorem vec3_eq_sum (x y z : ℝ) :
    vec3 x y z = x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1 +
      z • EuclideanSpace.single 2 1 := by
  ext i
  fin_cases i <;> simp [vec3]

theorem vec3_add (x y z x' y' z' : ℝ) :
    vec3 x y z + vec3 x' y' z' = vec3 (x + x') (y + y') (z + z') := by
  ext i
  fin_cases i <;> rfl

theorem vec3_smul (c x y z : ℝ) : c • vec3 x y z = vec3 (c * x) (c * y) (c * z) := by
  ext i
  fin_cases i <;> rfl

theorem vec3_zero : vec3 0 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

/-- The inner product in coordinates. -/
theorem inner_vec3 (x y z x' y' z' : ℝ) :
    ⟪vec3 x y z, vec3 x' y' z'⟫ = x * x' + y * y' + z * z' := by
  simp [vec3, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- The inner product of two vectors of `ℝ³` in coordinates. -/
theorem inner_E3 (u v : E3) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [eq_vec3 u, eq_vec3 v, inner_vec3]
  rfl

/-- The squared norm of a vector of `ℝ³` in coordinates. -/
theorem norm_sq_E3 (u : E3) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_E3]
  ring

/-- **Derivative rule for `vec3`.** A curve given by three differentiable coordinates has the
curve of their derivatives as velocity. -/
theorem HasDerivAt.vec3 {f g h : ℝ → ℝ} {f' g' h' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s => LeanTheory.Curves.vec3 (f s) (g s) (h s))
      (LeanTheory.Curves.vec3 f' g' h') t := by
  simp only [vec3_eq_sum]
  exact ((hf.smul_const _).add (hg.smul_const _)).add (hh.smul_const _)

/-- The cross product on `ℝ³`. -/
def cross (u v : E3) : E3 :=
  vec3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)

/-- `cross` agrees with Mathlib's `crossProduct` on coordinates. -/
theorem cross_eq_crossProduct (u v : E3) :
    (cross u v).ofLp = u.ofLp ⨯₃ v.ofLp := by
  ext i
  fin_cases i <;> simp [cross, vec3, cross_apply]

/-- **Lagrange's identity** in `ℝ³`. -/
theorem norm_cross_sq (u v : E3) : ‖cross u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  rw [norm_sq_E3, norm_sq_E3, norm_sq_E3, inner_E3]
  simp only [cross, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  ring

/-- **Curvature of a space curve** is the textbook `‖γ' × γ''‖ / ‖γ'‖³`. -/
theorem curvature_eq_norm_cross (γ : ℝ → E3) (t : ℝ) :
    curvature γ t = ‖cross (deriv γ t) (deriv (deriv γ) t)‖ / ‖deriv γ t‖ ^ 3 := by
  unfold curvature curvatureRadicand
  rw [← norm_cross_sq, Real.sqrt_sq (norm_nonneg _)]

/-- The torsion `⟪γ' × γ'', γ'''⟫ / ‖γ' × γ''‖²` of a space curve (junk value `0` where
`γ' × γ'' = 0`). -/
def torsion (γ : ℝ → E3) (t : ℝ) : ℝ :=
  ⟪cross (deriv γ t) (deriv (deriv γ) t), deriv (deriv (deriv γ)) t⟫ /
    ‖cross (deriv γ t) (deriv (deriv γ) t)‖ ^ 2

/-- **Junk value.** Where `γ' × γ'' = 0` the torsion formula returns `0`. -/
theorem torsion_of_cross_eq_zero {γ : ℝ → E3} {t : ℝ}
    (h : cross (deriv γ t) (deriv (deriv γ) t) = 0) : torsion γ t = 0 := by
  simp [torsion, h]

/-- For a regular space curve, `γ' × γ'' ≠ 0` exactly where the curvature is positive. So the
torsion formula is meaningful exactly where `κ > 0`. -/
theorem cross_ne_zero_iff_curvature_pos {γ : ℝ → E3} {t : ℝ} (h : deriv γ t ≠ 0) :
    cross (deriv γ t) (deriv (deriv γ) t) ≠ 0 ↔ 0 < curvature γ t := by
  rw [curvature_eq_norm_cross]
  have h3 : 0 < ‖deriv γ t‖ ^ 3 := pow_pos (norm_pos_iff.2 h) 3
  rw [div_pos_iff_of_pos_right h3, norm_pos_iff]

end LeanTheory.Curves
