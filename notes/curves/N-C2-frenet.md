# N-C2: Space curves, torsion and the Frenet frame

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-C2` |
| Title | Cross-product curvature, torsion, helix; then Frenet frame and Frenet–Serret |
| Kind | definition / proof / formalization |
| Addresses | `G-C1` |
| Depends on | `N-C1` (compiled: `curvature`, `curvature_eq_norm_of_unit_speed`, `differentiable_deriv_of_contDiff`) |
| Dependency requirement | compiled definitions of curvature and regular curves |
| Produces | `Kernel/SpaceCurves.lean`, `Sanity/SpaceCurves.lean` (unit 1); `Theory/Curves/Frenet.lean`, `Sanity/Frenet.lean` (unit 2); all compiled |
| Difficulty | moderate (unit 1); moderate to hard (unit 2: differentiating the frame) |
| Status | units 1 and 2 verified (unit-speed case); unit 3 and general-speed transfer stated |
| Implementation status | units 1 and 2 complete |
| Implementation evidence | `Kernel/SpaceCurves.lean`, `Sanity/SpaceCurves.lean`, `Theory/Curves/Frenet.lean`, `Sanity/Frenet.lean` |
| Lean evidence | `LeanTheory.Curves.{vec3, HasDerivAt.vec3, cross, cross_eq_crossProduct, norm_cross_sq, curvature_eq_norm_cross, torsion, torsion_of_cross_eq_zero, cross_ne_zero_iff_curvature_pos}`; sanity: `isRegularCurve_helix`, `curvature_helix`, `torsion_helix`, `curvature_helix_pos`, `curvature_helix_flat`, `torsion_helix_flat`, `torsion_helix_ne_zero`, `torsion_helix_neg`, `curvature_helix_neg`, `torsion_eq_zero_of_planar`. Unit 2: `LeanTheory.Curves.{tangent, normal, binormal, frame_expansion, HasDerivAt.cross, HasDerivAt.inv_norm, frenet_orthonormal, hasDerivAt_tangent, hasDerivAt_normal, hasDerivAt_binormal, frenet_serret}`; sanity: `normal_helix`, `binormal_helix`, `frenet_serret_helix`, `normal_line`, `not_norm_normal_line` |
| Audit evidence | self-review 2026-12-02 (findings `F-C3`, `F-C4`); independent review not yet run |
| Last updated | 2026-12-02: unit 2 (Frenet–Serret, unit speed) compiled, build clean, axiom audit passed |

## Purpose and scope

Complete the local theory of space curves for `G-C1`:

- **Unit 1 (done):** the cross product on `ℝ³`, Lagrange's identity, the textbook curvature
  formula, torsion, and the helix as the main instance.
- **Unit 2 (unit-speed case done; general speed open):** the Frenet frame `T, N, B` where `κ > 0` and the Frenet–Serret equations
  `T' = κ‖γ'‖N`, `N' = ‖γ'‖(−κT + τB)`, `B' = −τ‖γ'‖N`. Plus invariance of `κ` and `τ` under every
  `C³` reparametrization (finding `F-C2`) and under rigid motions.
- **Unit 3:** the fundamental theorem of curves (existence via ODEs, uniqueness up to rigid motion).

## Sources and prior work

`S-C1` (Pressley, *Elementary Differential Geometry*, ch. 2; do Carmo ch. 1). Torsion formula
`τ = ⟪γ' × γ'', γ'''⟫ / ‖γ' × γ''‖²`. Helix values `κ = a/(a² + b²)`, `τ = b/(a² + b²)`: standard
textbook example. Locators to add.

## Theory development

**Unit 1 design.**

- `vec3 x y z` gives coordinates on `EuclideanSpace ℝ (Fin 3)`, with `HasDerivAt.vec3`
  (derivatives coordinate-wise). This makes explicit curves easy to differentiate.
- Our own `cross` on `EuclideanSpace`, proved equal to Mathlib's `crossProduct` on
  `Fin 3 → ℝ` (`cross_eq_crossProduct`), so Mathlib's identities remain available.
- Lagrange's identity connects the `N-C1` dimension-free curvature to the textbook formula; no
  change of definition was needed.

## Claims and evidence

All compiled (see metadata). The helix values match the textbook. The zero-pitch helix agrees with
the circle of `N-C1` (`κ = 1/a`), which cross-checks the two curvature routes.

## Findings

- `F-C3` (low, open): torsion uses `γ'''`, but `IsRegularCurve` only requires `C²`. Every theorem
  about torsion must assume `C³` (as `torsion_eq_zero_of_planar` does). Consider an
  `IsRegularCurve3` structure in unit 2.
- `F-C4` (low, documented): **sign convention.** Our `τ` has the sign of Pressley and most
  textbooks (`B' = −τN`; a right-handed helix, `b > 0`, has `τ > 0`). do Carmo uses `b' = τn`, the
  opposite sign. Any comparison with do Carmo must flip the sign.

## Difficulty, barriers and readiness

Unit 2 is lean-ready. Main work: derivatives of `T = γ'/‖γ'‖` and `N` need the derivative of
`‖γ'‖` and of a normalized vector; Mathlib has `HasDerivAt.norm`-type lemmas for inner product
spaces (to check). Simplest route: prove Frenet–Serret for unit-speed curves first, then transfer.

## Outputs and next dependencies

Unit 2 unblocks the fundamental theorem of curves and `N-C3` (Fenchel needs only `T` and `κ`, so
it can start after unit 2's unit-tangent derivative lemma).

## Work log 2026-12-02: unit 2 (Frenet frame)

**Compiled** (`Theory/Curves/Frenet.lean`):

- Frame: `tangent = unitTangent`, `normal = T'/‖T'‖`, `binormal = T × N`. These are defined for
  every curve; the theorems assume unit speed.
- Tools: cross-product bilinearity, `cross_cross_self`, the frame expansion identity
  `‖u×v‖² w = ⟪u×v,w⟫(u×v) − ⟪u,w⟫(⟪u,v⟫v − ‖v‖²u) + ⟪v,w⟫(‖u‖²v − ⟪u,v⟫u)` (a polynomial
  identity, proved in coordinates), the product rule `HasDerivAt.cross`, and the derivative of
  `‖f‖⁻¹` (`HasDerivAt.inv_norm`).
- `frenet_orthonormal` and `frenet_serret`: for a unit-speed `C³` curve at a point `t` with
  `κ(t) > 0`: `T' = κN`, `N' = −κT + τB`, `B' = −τN`. Only `κ(t) > 0` at `t` itself is needed.

**Proof outline.** `T' = γ'' = κN` directly. For `N = γ''/‖γ''‖`, the quotient rule gives
`N' = w/k − ⟪v,w⟫v/k³`, with `v` the acceleration, `w` its derivative and `k = κ`.
Differentiating `⟪γ', γ''⟫ = 0` gives `⟪γ', w⟫ = −k²`, and the frame expansion then rewrites
`k²w` as `⟪u×v,w⟫(u×v) − k⁴u + ⟪v,w⟫v`, which is exactly `−κT + τB` after dividing by `k³`. For
`B = T × N`, the product rule and `u × (u × n) = ⟪u,n⟫u − ‖u‖²n` give `B' = τ T × B = −τN`.

**Sanity** (`Sanity/Frenet.lean`): the unit-speed helix (`a² + b² = 1`) satisfies every hypothesis
with `κ = a`, `τ = b` (`frenet_serret_helix`), so the theorem is not vacuous and the torsion term
is exercised when `b ≠ 0`. Explicit frame: `N = (−cos t, −sin t, 0)` (points at the axis),
`B = (b sin t, −b cos t, a)`. Necessity of `κ > 0`: on a line `N` is the junk value `0`
(`not_norm_normal_line`).

**Still open in `N-C2`:** the general-speed Frenet–Serret equations (with the speed factor
`‖γ'‖`), invariance of `κ` and `τ` under every `C³` reparametrization (`F-C2`) and under rigid
motions; unit 3, the fundamental theorem of curves.
