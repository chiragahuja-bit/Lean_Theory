/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Kernel.SpaceCurves
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Sanity checks for space curves and torsion

Adversarial checks of `Kernel/SpaceCurves` (`notes/curves/N-C2-frenet.md`).

* **Concrete instance:** the helix `t ↦ (a cos t, a sin t, b t)`, `a > 0`, is regular with
  curvature `a / (a² + b²)` (`curvature_helix`) and torsion `b / (a² + b²)` (`torsion_helix`) at
  every point. These are the classical values; the curvature is positive, so the torsion formula
  is meaningful there.
* **Degenerate case:** with `b = 0` the helix is a circle of radius `a`: curvature `1 / a`, as for
  `Sanity/Curves.curvature_circle`, and torsion `0` (`curvature_helix_flat`,
  `torsion_helix_flat`). More generally, every `C³` curve in the plane `z = 0` has torsion `0`
  (`torsion_eq_zero_of_planar`).
* **Counterexample:** a helix with `b ≠ 0` has nonzero torsion (`torsion_helix_ne_zero`), so by
  `torsion_eq_zero_of_planar` it does not lie in the plane `z = 0`: torsion detects leaving the
  plane.
* **Risk-specific (chirality):** the mirror-image helix (`b ↦ -b`) has the opposite torsion and
  the same curvature (`torsion_helix_neg`, `curvature_helix_neg`). Torsion is signed; curvature is
  not.
-/

@[expose] public section
noncomputable section

namespace LeanTheory.Curves

open scoped RealInnerProductSpace ContDiff
open Real

/-- The norm of `vec3 x y z`. -/
theorem norm_vec3 (x y z : ℝ) : ‖vec3 x y z‖ = √(x ^ 2 + y ^ 2 + z ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (vec3 x y z)), norm_sq_E3]
  simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two]

/-! ### The helix -/

/-- The circular helix of radius `a` and pitch `2πb`: `t ↦ (a cos t, a sin t, b t)`. -/
def helix (a b : ℝ) (t : ℝ) : E3 := vec3 (a * cos t) (a * sin t) (b * t)

theorem deriv_helix (a b : ℝ) :
    deriv (helix a b) = fun t => vec3 (-(a * sin t)) (a * cos t) b := by
  funext t
  have h := HasDerivAt.vec3 ((hasDerivAt_cos t).const_mul a) ((hasDerivAt_sin t).const_mul a)
    ((hasDerivAt_id t).const_mul b)
  simp only [mul_neg, mul_one] at h
  exact h.deriv

theorem deriv2_helix (a b : ℝ) :
    deriv (deriv (helix a b)) = fun t => vec3 (-(a * cos t)) (-(a * sin t)) 0 := by
  rw [deriv_helix]
  funext t
  have h := HasDerivAt.vec3 ((hasDerivAt_sin t).const_mul a).neg ((hasDerivAt_cos t).const_mul a)
    (hasDerivAt_const t b)
  simp only [mul_neg] at h
  exact h.deriv

theorem deriv3_helix (a b : ℝ) :
    deriv (deriv (deriv (helix a b))) = fun t => vec3 (a * sin t) (-(a * cos t)) 0 := by
  rw [deriv2_helix]
  funext t
  have h := HasDerivAt.vec3 ((hasDerivAt_cos t).const_mul a).neg
    ((hasDerivAt_sin t).const_mul a).neg (hasDerivAt_const t (0 : ℝ))
  simp only [mul_neg, neg_neg] at h
  exact h.deriv

/-- The speed of the helix is `√(a² + b²)`. -/
theorem norm_deriv_helix (a b t : ℝ) : ‖deriv (helix a b) t‖ = √(a ^ 2 + b ^ 2) := by
  rw [deriv_helix, norm_vec3]
  congr 1
  linear_combination a ^ 2 * sin_sq_add_cos_sq t

/-- `γ' × γ''` for the helix. -/
theorem cross_helix (a b t : ℝ) :
    cross (deriv (helix a b) t) (deriv (deriv (helix a b)) t) =
      vec3 (a * b * sin t) (-(a * b * cos t)) (a ^ 2) := by
  rw [deriv2_helix, deriv_helix]
  simp only [cross, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  congr 1 <;> [ring; ring; linear_combination a ^ 2 * sin_sq_add_cos_sq t]

/-- `‖γ' × γ''‖² = a² (a² + b²)` for the helix. -/
theorem norm_cross_helix_sq (a b t : ℝ) :
    ‖cross (deriv (helix a b) t) (deriv (deriv (helix a b)) t)‖ ^ 2 = a ^ 2 * (a ^ 2 + b ^ 2) := by
  rw [cross_helix, norm_sq_E3]
  simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  linear_combination a ^ 2 * b ^ 2 * sin_sq_add_cos_sq t

/-- The helix is smooth. -/
theorem contDiff_helix (a b : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (helix a b) := by
  unfold helix
  simp only [vec3_eq_sum]
  exact (((contDiff_const.mul contDiff_cos).smul contDiff_const).add
    ((contDiff_const.mul contDiff_sin).smul contDiff_const)).add
    ((contDiff_const.mul contDiff_id).smul contDiff_const)

/-- A helix with `a ≠ 0` (or `b ≠ 0`) is a regular curve. -/
theorem isRegularCurve_helix {a b : ℝ} (h : a ^ 2 + b ^ 2 ≠ 0) : IsRegularCurve (helix a b) where
  contDiff := contDiff_helix a b
  deriv_ne_zero t := by
    rw [← norm_pos_iff, norm_deriv_helix]
    exact Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm h))

/-- **Concrete instance.** The helix with radius `a > 0` has constant curvature `a / (a² + b²)`. -/
theorem curvature_helix {a : ℝ} (ha : 0 < a) (b t : ℝ) :
    curvature (helix a b) t = a / (a ^ 2 + b ^ 2) := by
  have hS : 0 < a ^ 2 + b ^ 2 := by positivity
  have hc : ‖cross (deriv (helix a b) t) (deriv (deriv (helix a b)) t)‖ =
      a * √(a ^ 2 + b ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_cross_helix_sq, Real.sqrt_mul (sq_nonneg a),
      Real.sqrt_sq ha.le]
  rw [curvature_eq_norm_cross, hc, norm_deriv_helix]
  have hs : 0 < √(a ^ 2 + b ^ 2) := Real.sqrt_pos.2 hS
  have hsq : √(a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hS.le
  rw [show √(a ^ 2 + b ^ 2) ^ 3 = √(a ^ 2 + b ^ 2) ^ 2 * √(a ^ 2 + b ^ 2) by ring, hsq]
  field_simp

/-- **Concrete instance.** The helix with radius `a > 0` has constant torsion `b / (a² + b²)`. -/
theorem torsion_helix {a : ℝ} (ha : 0 < a) (b t : ℝ) :
    torsion (helix a b) t = b / (a ^ 2 + b ^ 2) := by
  unfold torsion
  rw [norm_cross_helix_sq, cross_helix, deriv3_helix]
  simp only [inner_vec3]
  have hS : 0 < a ^ 2 + b ^ 2 := by positivity
  rw [div_eq_div_iff (by positivity) hS.ne']
  linear_combination a ^ 2 * b * (a ^ 2 + b ^ 2) * sin_sq_add_cos_sq t

/-- The helix has positive curvature, so its torsion formula is meaningful. -/
theorem curvature_helix_pos {a : ℝ} (ha : 0 < a) (b t : ℝ) : 0 < curvature (helix a b) t := by
  rw [curvature_helix ha]
  positivity

/-- **Degenerate case.** A helix with zero pitch is a circle of radius `a`: curvature `1 / a`. -/
theorem curvature_helix_flat {a : ℝ} (ha : 0 < a) (t : ℝ) : curvature (helix a 0) t = 1 / a := by
  rw [curvature_helix ha]
  field_simp
  ring

/-- **Degenerate case.** A helix with zero pitch has torsion `0`. -/
theorem torsion_helix_flat {a : ℝ} (ha : 0 < a) (t : ℝ) : torsion (helix a 0) t = 0 := by
  rw [torsion_helix ha]
  simp

/-- **Counterexample to planarity.** A helix with nonzero pitch has nonzero torsion. -/
theorem torsion_helix_ne_zero {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) (t : ℝ) :
    torsion (helix a b) t ≠ 0 := by
  rw [torsion_helix ha]
  have : 0 < a ^ 2 + b ^ 2 := by positivity
  exact div_ne_zero hb this.ne'

/-- **Risk-specific (chirality).** The mirror-image helix has the opposite torsion. -/
theorem torsion_helix_neg {a : ℝ} (ha : 0 < a) (b t : ℝ) :
    torsion (helix a (-b)) t = -torsion (helix a b) t := by
  rw [torsion_helix ha, torsion_helix ha]
  ring

/-- **Risk-specific (chirality).** The mirror-image helix has the same curvature. -/
theorem curvature_helix_neg {a : ℝ} (ha : 0 < a) (b t : ℝ) :
    curvature (helix a (-b)) t = curvature (helix a b) t := by
  rw [curvature_helix ha, curvature_helix ha]
  ring

/-! ### Plane curves have zero torsion -/

/-- If a differentiable curve stays in the plane `z = 0`, so does its velocity. -/
theorem deriv_apply_two_eq_zero {g : ℝ → E3} (hg : Differentiable ℝ g) (h : ∀ t, g t 2 = 0)
    (t : ℝ) : deriv g t 2 = 0 := by
  have hd : HasDerivAt (fun s => g s 2) (deriv g t 2) t :=
    (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      (hg t).hasDerivAt
  have hc : (fun s => g s 2) = fun _ => (0 : ℝ) := funext h
  rw [hc] at hd
  exact hd.unique (hasDerivAt_const t 0)

/-- **Degenerate case.** A `C³` curve in the plane `z = 0` has torsion `0`. -/
theorem torsion_eq_zero_of_planar {γ : ℝ → E3} (hγ : ContDiff ℝ 3 γ) (h : ∀ t, γ t 2 = 0)
    (t : ℝ) : torsion γ t = 0 := by
  have h3 : ContDiff ℝ (2 + 1) γ := two_add_one_eq_three (R := ℕ∞ω) ▸ hγ
  obtain ⟨hd0, -, h2⟩ := contDiff_succ_iff_deriv.1 h3
  have h2' : ContDiff ℝ (1 + 1) (deriv γ) := one_add_one_eq_two (R := ℕ∞ω) ▸ h2
  obtain ⟨hd1, -, h1⟩ := contDiff_succ_iff_deriv.1 h2'
  have hd2 : Differentiable ℝ (deriv (deriv γ)) := h1.differentiable (by simp)
  have z1 := deriv_apply_two_eq_zero hd0 h
  have z2 := deriv_apply_two_eq_zero hd1 z1
  have z3 := deriv_apply_two_eq_zero hd2 z2
  unfold torsion
  rw [inner_E3]
  simp only [cross, vec3_apply_zero, vec3_apply_one, vec3_apply_two, z1 t, z2 t, z3 t]
  simp

end LeanTheory.Curves
