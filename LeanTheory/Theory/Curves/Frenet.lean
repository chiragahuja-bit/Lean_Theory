/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Kernel.SpaceCurves
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The Frenet frame and the Frenet–Serret equations

Derived theory for space curves (`notes/curves/N-C2-frenet.md`, unit 2).

**Frame.** For a curve `γ : ℝ → ℝ³`:

* `tangent γ = unitTangent γ = γ' / ‖γ'‖`;
* `normal γ = T' / ‖T'‖`;
* `binormal γ = T × N`.

**Main theorem** (`frenet_serret`). Let `γ` be `C³` with unit speed, and let `κ(t) > 0`. Then at
`t` the frame is orthonormal (`frenet_orthonormal`) and

* `T' = κ N`,
* `N' = −κ T + τ B`,
* `B' = −τ N`,

with `κ = curvature γ t` and `τ = torsion γ t` from `Kernel/Curves` and `Kernel/SpaceCurves`.
Only `κ(t) > 0` at the point `t` is needed, not on a neighbourhood. The sign of `τ` follows
Pressley (finding `F-C4`).

**Vector identities used** (all in coordinates): bilinearity of `cross`, `cross_self`,
`cross_cross_self` (`u × (u × n) = ⟪u, n⟫ u − ‖u‖² n`), and the frame expansion
`frame_expansion`:
`‖u × v‖² w = ⟪u × v, w⟫ (u × v) − ⟪u, w⟫ (⟪u, v⟫ v − ‖v‖² u) + ⟪v, w⟫ (‖u‖² v − ⟪u, v⟫ u)`,
which expresses any `w` in the frame.
-/

@[expose] public section
noncomputable section

namespace LeanTheory.Curves

open scoped RealInnerProductSpace ContDiff

/-! ### Cross product identities -/

@[simp] theorem cross_apply_zero (u v : E3) : cross u v 0 = u 1 * v 2 - u 2 * v 1 := rfl
@[simp] theorem cross_apply_one (u v : E3) : cross u v 1 = u 2 * v 0 - u 0 * v 2 := rfl
@[simp] theorem cross_apply_two (u v : E3) : cross u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

theorem cross_self (u : E3) : cross u u = 0 := by
  ext i
  fin_cases i <;> simp <;> ring

theorem cross_smul_right (u v : E3) (c : ℝ) : cross u (c • v) = c • cross u v := by
  ext i
  fin_cases i <;> simp <;> ring

theorem cross_smul_left (u v : E3) (c : ℝ) : cross (c • u) v = c • cross u v := by
  ext i
  fin_cases i <;> simp <;> ring

theorem cross_add_right (u v w : E3) : cross u (v + w) = cross u v + cross u w := by
  ext i
  fin_cases i <;> simp <;> ring

theorem cross_neg_right (u v : E3) : cross u (-v) = -cross u v := by
  ext i
  fin_cases i <;> simp <;> ring

/-- `u × v` is orthogonal to `u`. -/
theorem inner_cross_self_left (u v : E3) : ⟪u, cross u v⟫ = 0 := by
  rw [inner_E3]
  simp
  ring

/-- `u × v` is orthogonal to `v`. -/
theorem inner_cross_self_right (u v : E3) : ⟪v, cross u v⟫ = 0 := by
  rw [inner_E3]
  simp
  ring

/-- `u × (u × n) = ⟪u, n⟫ u − ‖u‖² n`. -/
theorem cross_cross_self (u n : E3) : cross u (cross u n) = ⟪u, n⟫ • u - ‖u‖ ^ 2 • n := by
  rw [inner_E3, norm_sq_E3]
  ext i
  fin_cases i <;> simp <;> ring

/-- **Frame expansion.** Every `w` is expressed through `u × v`, `u` and `v`. -/
theorem frame_expansion (u v w : E3) :
    ‖cross u v‖ ^ 2 • w = ⟪cross u v, w⟫ • cross u v - ⟪u, w⟫ • (⟪u, v⟫ • v - ‖v‖ ^ 2 • u) +
      ⟪v, w⟫ • (‖u‖ ^ 2 • v - ⟪u, v⟫ • u) := by
  rw [inner_E3 (cross u v), inner_E3 u w, inner_E3 u v, inner_E3 v w, norm_sq_E3, norm_sq_E3,
    norm_sq_E3]
  ext i
  fin_cases i <;> simp <;> ring

/-! ### Derivative rules -/

/-- A coordinate of a differentiable curve in `ℝ³` is differentiable. -/
theorem HasDerivAt.apply_E3 {a : ℝ → E3} {a' : E3} {t : ℝ} (ha : HasDerivAt a a' t) (i : Fin 3) :
    HasDerivAt (fun s => a s i) (a' i) t :=
  (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t ha

/-- **Product rule for the cross product.** -/
theorem HasDerivAt.cross {a b : ℝ → E3} {a' b' : E3} {t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s => LeanTheory.Curves.cross (a s) (b s))
      (LeanTheory.Curves.cross a' (b t) + LeanTheory.Curves.cross (a t) b') t := by
  have a0 := HasDerivAt.apply_E3 ha 0
  have a1 := HasDerivAt.apply_E3 ha 1
  have a2 := HasDerivAt.apply_E3 ha 2
  have b0 := HasDerivAt.apply_E3 hb 0
  have b1 := HasDerivAt.apply_E3 hb 1
  have b2 := HasDerivAt.apply_E3 hb 2
  have h := HasDerivAt.vec3 ((a1.mul b2).sub (a2.mul b1)) ((a2.mul b0).sub (a0.mul b2))
    ((a0.mul b1).sub (a1.mul b0))
  refine h.congr_deriv ?_
  ext i
  fin_cases i <;> simp <;> ring

/-- Derivative of `‖f‖⁻¹` where `f ≠ 0`. -/
theorem HasDerivAt.inv_norm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : ℝ → F} {f' : F} {t : ℝ} (hf : HasDerivAt f f' t) (h0 : f t ≠ 0) :
    HasDerivAt (fun s => ‖f s‖⁻¹) (-(⟪f t, f'⟫ / ‖f t‖) / ‖f t‖ ^ 2) t := by
  have hn0 : ‖f t‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hsq : ‖f t‖ ^ 2 ≠ 0 := pow_ne_zero 2 hn0
  have h1 := hf.norm_sq.sqrt hsq
  have hfun : (fun s => √(‖f s‖ ^ 2)) = fun s => ‖f s‖ := by
    funext s
    exact Real.sqrt_sq (norm_nonneg _)
  rw [hfun, Real.sqrt_sq (norm_nonneg _)] at h1
  have h2 : HasDerivAt (fun s => ‖f s‖) (⟪f t, f'⟫ / ‖f t‖) t :=
    h1.congr_deriv (by field_simp)
  exact h2.inv hn0

/-- A `C³` curve has differentiable velocity and acceleration. -/
theorem differentiable_derivs_of_contDiff_three {γ : ℝ → E3} (hγ : ContDiff ℝ 3 γ) :
    Differentiable ℝ γ ∧ Differentiable ℝ (deriv γ) ∧ Differentiable ℝ (deriv (deriv γ)) := by
  have h3 : ContDiff ℝ (2 + 1) γ := two_add_one_eq_three (R := ℕ∞ω) ▸ hγ
  obtain ⟨hd0, -, h2⟩ := contDiff_succ_iff_deriv.1 h3
  have h2' : ContDiff ℝ (1 + 1) (deriv γ) := one_add_one_eq_two (R := ℕ∞ω) ▸ h2
  obtain ⟨hd1, -, h1⟩ := contDiff_succ_iff_deriv.1 h2'
  exact ⟨hd0, hd1, h1.differentiable (by simp)⟩

/-! ### The Frenet frame -/

/-- The unit tangent `T = γ' / ‖γ'‖`. -/
def tangent (γ : ℝ → E3) (t : ℝ) : E3 := unitTangent γ t

/-- The principal normal `N = T' / ‖T'‖` (junk value `0` where `T' = 0`). -/
def normal (γ : ℝ → E3) (t : ℝ) : E3 :=
  ‖deriv (unitTangent γ) t‖⁻¹ • deriv (unitTangent γ) t

/-- The binormal `B = T × N`. -/
def binormal (γ : ℝ → E3) (t : ℝ) : E3 := cross (tangent γ t) (normal γ t)

section UnitSpeed

variable {γ : ℝ → E3} (hγ : ContDiff ℝ 3 γ) (hunit : ∀ s, ‖deriv γ s‖ = 1)
include hγ hunit

omit hγ in
/-- For a unit-speed curve the unit tangent is the velocity. -/
theorem tangent_eq_deriv : tangent γ = deriv γ := by
  funext s
  simp [tangent, unitTangent, hunit s]

omit hγ in
/-- For a unit-speed curve the normal is `γ'' / ‖γ''‖`. -/
theorem normal_eq : normal γ = fun s => ‖deriv (deriv γ) s‖⁻¹ • deriv (deriv γ) s := by
  funext s
  have : unitTangent γ = deriv γ := tangent_eq_deriv hunit
  simp [normal, this]

/-- For a unit-speed `C³` curve, `κ = ‖γ''‖`. -/
theorem curvature_eq_norm_deriv2 (t : ℝ) : curvature γ t = ‖deriv (deriv γ) t‖ :=
  curvature_eq_norm_of_unit_speed (hγ.of_le (by norm_num)) hunit t

/-- `⟪γ', γ'''⟫ = −‖γ''‖²` for a unit-speed `C³` curve. -/
theorem inner_deriv_deriv3 (t : ℝ) :
    ⟪deriv γ t, deriv (deriv (deriv γ)) t⟫ = -‖deriv (deriv γ) t‖ ^ 2 := by
  obtain ⟨-, hd1, hd2⟩ := differentiable_derivs_of_contDiff_three hγ
  have hin := HasDerivAt.inner ℝ (hd1 t).hasDerivAt (hd2 t).hasDerivAt
  have hconst : (fun s => ⟪deriv γ s, deriv (deriv γ) s⟫) = fun _ => (0 : ℝ) := by
    funext s
    exact inner_deriv_deriv_eq_zero_of_unit_speed (hγ.of_le (by norm_num)) hunit s
  rw [hconst] at hin
  have h0 := hin.unique (hasDerivAt_const t (0 : ℝ))
  rw [real_inner_self_eq_norm_sq] at h0
  linarith

variable {t : ℝ} (hκ : 0 < curvature γ t)
include hκ

/-- Notation-free facts at the point `t`: `γ'' ≠ 0`. -/
theorem deriv2_ne_zero : deriv (deriv γ) t ≠ 0 := by
  rw [curvature_eq_norm_deriv2 hγ hunit] at hκ
  exact norm_pos_iff.1 hκ

omit hκ in
/-- `‖γ' × γ''‖² = κ²` for a unit-speed curve. -/
theorem norm_cross_sq_eq :
    ‖cross (deriv γ t) (deriv (deriv γ) t)‖ ^ 2 = curvature γ t ^ 2 := by
  rw [norm_cross_sq, hunit t,
    inner_deriv_deriv_eq_zero_of_unit_speed (hγ.of_le (by norm_num)) hunit t,
    curvature_eq_norm_deriv2 hγ hunit]
  ring

omit hκ in
/-- The normal at `t` is `γ'' / κ`. -/
theorem normal_apply : normal γ t = (curvature γ t)⁻¹ • deriv (deriv γ) t := by
  rw [normal_eq hunit, curvature_eq_norm_deriv2 hγ hunit]

omit hκ in
/-- The binormal at `t` is `(γ' × γ'') / κ`. -/
theorem binormal_apply :
    binormal γ t = (curvature γ t)⁻¹ • cross (deriv γ t) (deriv (deriv γ) t) := by
  rw [binormal, normal_apply hγ hunit, tangent_eq_deriv hunit, cross_smul_right]

/-- **The Frenet frame is orthonormal** where `κ > 0`. -/
theorem frenet_orthonormal :
    ‖tangent γ t‖ = 1 ∧ ‖normal γ t‖ = 1 ∧ ‖binormal γ t‖ = 1 ∧
      ⟪tangent γ t, normal γ t⟫ = 0 ∧ ⟪tangent γ t, binormal γ t⟫ = 0 ∧
      ⟪normal γ t, binormal γ t⟫ = 0 := by
  have hk : curvature γ t ≠ 0 := hκ.ne'
  have hkn : ‖deriv (deriv γ) t‖ = curvature γ t := (curvature_eq_norm_deriv2 hγ hunit t).symm
  have hcn : ‖cross (deriv γ t) (deriv (deriv γ) t)‖ = curvature γ t := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_cross_sq_eq hγ hunit, Real.sqrt_sq hκ.le]
  rw [binormal_apply hγ hunit, normal_apply hγ hunit, tangent_eq_deriv hunit]
  refine ⟨hunit t, ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul, hkn, norm_inv, Real.norm_eq_abs, abs_of_pos hκ, inv_mul_cancel₀ hk]
  · rw [norm_smul, hcn, norm_inv, Real.norm_eq_abs, abs_of_pos hκ, inv_mul_cancel₀ hk]
  · rw [real_inner_smul_right,
      inner_deriv_deriv_eq_zero_of_unit_speed (hγ.of_le (by norm_num)) hunit t, mul_zero]
  · rw [real_inner_smul_right, inner_cross_self_left, mul_zero]
  · rw [real_inner_smul_left, real_inner_smul_right, inner_cross_self_right, mul_zero, mul_zero]

/-- **Frenet–Serret, first equation:** `T' = κ N`. -/
theorem hasDerivAt_tangent :
    HasDerivAt (tangent γ) (curvature γ t • normal γ t) t := by
  obtain ⟨-, hd1, -⟩ := differentiable_derivs_of_contDiff_three hγ
  rw [tangent_eq_deriv hunit, normal_apply hγ hunit, smul_smul, mul_inv_cancel₀ hκ.ne',
    one_smul]
  exact (hd1 t).hasDerivAt

/-- **Frenet–Serret, second equation:** `N' = −κ T + τ B`. -/
theorem hasDerivAt_normal :
    HasDerivAt (normal γ)
      (-curvature γ t • tangent γ t + torsion γ t • binormal γ t) t := by
  obtain ⟨-, hd1, hd2⟩ := differentiable_derivs_of_contDiff_three hγ
  have hv0 := deriv2_ne_zero hγ hunit hκ
  have hN := (HasDerivAt.inv_norm (hd2 t).hasDerivAt hv0).smul (hd2 t).hasDerivAt
  rw [normal_eq hunit]
  refine hN.congr_deriv ?_
  -- abbreviations
  set u := deriv γ t with hu
  set v := deriv (deriv γ) t with hv
  set w := deriv (deriv (deriv γ)) t with hw
  set k := curvature γ t with hkdef
  have hk : k ≠ 0 := hκ.ne'
  have hkv : ‖v‖ = k := (curvature_eq_norm_deriv2 hγ hunit t).symm
  have huv : ⟪u, v⟫ = 0 := inner_deriv_deriv_eq_zero_of_unit_speed (hγ.of_le (by norm_num)) hunit t
  have huw : ⟪u, w⟫ = -k ^ 2 := by rw [inner_deriv_deriv3 hγ hunit t, hkv]
  have hu1 : ‖u‖ = 1 := hunit t
  have hc : ‖cross u v‖ ^ 2 = k ^ 2 := norm_cross_sq_eq hγ hunit
  have hexp := frame_expansion u v w
  rw [hc, hu1, huv, huw, hkv] at hexp
  have hτ : torsion γ t = ⟪cross u v, w⟫ / k ^ 2 := by
    simp only [torsion, ← hu, ← hv, ← hw, hc]
  rw [binormal_apply hγ hunit, tangent_eq_deriv hunit, hτ, hkv, ← hu, ← hv, ← hkdef]
  clear_value u v w k
  ext i
  have hi := congrArg (fun x : E3 => x i) hexp
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
  have hw' : w i = (⟪cross u v, w⟫ * cross u v i - k ^ 4 * u i + ⟪v, w⟫ * v i) / k ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hk)]
    linear_combination hi
  rw [hw']
  field_simp
  ring

/-- **Frenet–Serret, third equation:** `B' = −τ N`. -/
theorem hasDerivAt_binormal :
    HasDerivAt (binormal γ) (-torsion γ t • normal γ t) t := by
  have hB := HasDerivAt.cross (hasDerivAt_tangent hγ hunit hκ) (hasDerivAt_normal hγ hunit hκ)
  have hfun : (fun s => cross (tangent γ s) (normal γ s)) = binormal γ := rfl
  rw [hfun] at hB
  refine hB.congr_deriv ?_
  have horth := frenet_orthonormal hγ hunit hκ
  set T := tangent γ t
  set N := normal γ t
  have hTB : binormal γ t = cross T N := rfl
  rw [hTB, cross_add_right, cross_smul_right, cross_smul_right, cross_smul_left, cross_self,
    cross_self, cross_cross_self, horth.2.2.2.1, horth.1]
  simp

/-- **The Frenet–Serret equations** for a unit-speed `C³` curve at a point of positive
curvature. -/
theorem frenet_serret :
    HasDerivAt (tangent γ) (curvature γ t • normal γ t) t ∧
    HasDerivAt (normal γ) (-curvature γ t • tangent γ t + torsion γ t • binormal γ t) t ∧
    HasDerivAt (binormal γ) (-torsion γ t • normal γ t) t :=
  ⟨hasDerivAt_tangent hγ hunit hκ, hasDerivAt_normal hγ hunit hκ,
    hasDerivAt_binormal hγ hunit hκ⟩

end UnitSpeed

end LeanTheory.Curves
