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
| Produces | `LeanTheory/Kernel/SpaceCurves.lean`, `LeanTheory/Sanity/SpaceCurves.lean` (unit 1, compiled); Frenet frame module (unit 2, planned) |
| Difficulty | moderate (unit 1); moderate to hard (unit 2: differentiating the frame) |
| Status | unit 1 verified; unit 2 stated |
| Implementation status | unit 1 complete; unit 2 not started |
| Implementation evidence | `Kernel/SpaceCurves.lean`, `Sanity/SpaceCurves.lean` |
| Lean evidence | `LeanTheory.Curves.{vec3, HasDerivAt.vec3, cross, cross_eq_crossProduct, norm_cross_sq, curvature_eq_norm_cross, torsion, torsion_of_cross_eq_zero, cross_ne_zero_iff_curvature_pos}`; sanity: `isRegularCurve_helix`, `curvature_helix`, `torsion_helix`, `curvature_helix_pos`, `curvature_helix_flat`, `torsion_helix_flat`, `torsion_helix_ne_zero`, `torsion_helix_neg`, `curvature_helix_neg`, `torsion_eq_zero_of_planar` |
| Audit evidence | self-review 2026-12-02 (findings `F-C3`, `F-C4`); independent review not yet run |
| Last updated | 2026-12-02: unit 1 compiled, build clean, axiom audit passed |

## Purpose and scope

Complete the local theory of space curves for `G-C1`:

- **Unit 1 (done):** the cross product on `ℝ³`, Lagrange's identity, the textbook curvature
  formula, torsion, and the helix as the main instance.
- **Unit 2 (next):** the Frenet frame `T, N, B` where `κ > 0` and the Frenet–Serret equations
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
