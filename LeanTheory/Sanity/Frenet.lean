/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Theory.Curves.Frenet
public import LeanTheory.Sanity.Curves
public import LeanTheory.Sanity.SpaceCurves

/-!
# Sanity checks for the Frenet frame

Adversarial checks of `Theory/Curves/Frenet` (`notes/curves/N-C2-frenet.md`, unit 2).

* **Concrete instance (non-vacuity):** the unit-speed helix (`a² + b² = 1`, `a > 0`) satisfies
  every hypothesis of `frenet_serret`, with `κ = a` and `τ = b` (`frenet_serret_helix`). With
  `b ≠ 0` the torsion term of `N' = −κT + τB` is genuinely exercised.
* **Explicit frame:** for that helix, `N = (−cos t, −sin t, 0)` points straight at the axis
  (`normal_helix`) and `B = (b sin t, −b cos t, a)` (`binormal_helix`), the classical values.
* **Risk-specific (the hypothesis `κ > 0` is necessary):** on a straight line the normal is the
  junk value `0` (`normal_line`), so the frame is not orthonormal (`not_norm_normal_line`):
  `frenet_orthonormal` would be false without `κ > 0`.
-/

@[expose] public section
noncomputable section

namespace LeanTheory.Curves

open scoped RealInnerProductSpace
open Real

section Helix

variable {a b : ℝ} (ha : 0 < a) (hab : a ^ 2 + b ^ 2 = 1)
include ha hab

omit ha in
/-- The helix with `a² + b² = 1` has unit speed. -/
theorem helix_unit_speed : ∀ s, ‖deriv (helix a b) s‖ = 1 := fun s => by
  rw [norm_deriv_helix, hab, Real.sqrt_one]

/-- The unit-speed helix has curvature `a`. -/
theorem curvature_unit_helix (t : ℝ) : curvature (helix a b) t = a := by
  rw [curvature_helix ha, hab, div_one]

/-- The unit-speed helix has torsion `b`. -/
theorem torsion_unit_helix (t : ℝ) : torsion (helix a b) t = b := by
  rw [torsion_helix ha, hab, div_one]

/-- **Explicit frame.** The normal of the unit-speed helix points at the axis. -/
theorem normal_helix (t : ℝ) : normal (helix a b) t = vec3 (-cos t) (-sin t) 0 := by
  rw [normal_apply (contDiff_helix a b) (helix_unit_speed hab), curvature_unit_helix ha hab,
    deriv2_helix, vec3_smul]
  congr 1 <;> field_simp
  simp

/-- **Explicit frame.** The binormal of the unit-speed helix is `(b sin t, −b cos t, a)`. -/
theorem binormal_helix (t : ℝ) : binormal (helix a b) t = vec3 (b * sin t) (-(b * cos t)) a := by
  rw [binormal_apply (contDiff_helix a b) (helix_unit_speed hab), curvature_unit_helix ha hab,
    cross_helix, vec3_smul]
  congr 1 <;> field_simp

/-- **Concrete instance.** The Frenet–Serret equations for the unit-speed helix, with `κ = a` and
`τ = b`. Every hypothesis of `frenet_serret` holds, so the theorem is not vacuous. -/
theorem frenet_serret_helix (t : ℝ) :
    HasDerivAt (tangent (helix a b)) (a • normal (helix a b) t) t ∧
    HasDerivAt (normal (helix a b))
      (-a • tangent (helix a b) t + b • binormal (helix a b) t) t ∧
    HasDerivAt (binormal (helix a b)) (-b • normal (helix a b) t) t := by
  have hκ : 0 < curvature (helix a b) t := by rw [curvature_unit_helix ha hab]; exact ha
  have h := frenet_serret (contDiff_helix a b) (helix_unit_speed hab) hκ
  rwa [curvature_unit_helix ha hab, torsion_unit_helix ha hab] at h

end Helix

/-! ### The hypothesis `κ > 0` is necessary -/

/-- On a straight line the normal is the junk value `0`. -/
theorem normal_line (p v : E3) (t : ℝ) : normal (line p v) t = 0 := by
  have hT : unitTangent (line p v) = fun _ => ‖v‖⁻¹ • v := by
    funext s
    simp [unitTangent, deriv_line]
  simp [normal, hT]

/-- **Risk-specific.** On a unit-speed line (where `κ = 0`) the frame is not orthonormal: the
normal has norm `0`. So `frenet_orthonormal` needs its hypothesis `κ > 0`. -/
theorem not_norm_normal_line (p v : E3) (t : ℝ) : ‖normal (line p v) t‖ ≠ 1 := by
  rw [normal_line, norm_zero]
  exact zero_ne_one

end LeanTheory.Curves
