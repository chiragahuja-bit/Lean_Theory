# N-C1: Foundations of curve theory

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-C1` |
| Title | Regular curves, arc length, curvature |
| Kind | source synthesis / definition |
| Addresses | `G-C1`, `Q-C1`, `Q-C2` |
| Depends on | Mathlib (`Analysis/ConstantSpeed`, `Analysis/BoundedVariation`, derivatives, `EuclideanSpace`, cross product) |
| Dependency requirement | none beyond Mathlib |
| Produces | `LeanTheory/Kernel/Curves.lean`, `LeanTheory/Sanity/Curves.lean` (compiled); creates `N-C2` |
| Difficulty | moderate: choosing definitions that make later theorems pleasant |
| Status | verified (foundations); open items listed below |
| Implementation status | complete for definitions and the first sanity suite |
| Implementation evidence | `Kernel/Curves.lean`, `Sanity/Curves.lean` |
| Lean evidence | `LeanTheory.Curves.{IsRegularCurve, speed, unitTangent, arcLength, curvatureRadicand, curvature, curvature_radicand_nonneg, curvature_nonneg, curvature_of_deriv_eq_zero, inner_deriv_deriv_eq_zero_of_unit_speed, curvature_eq_norm_of_unit_speed}`; sanity: `curvature_line`, `isRegularCurve_line`, `arcLength_line`, `isRegularCurve_circle`, `curvature_circle`, `arcLength_circle`, `not_isRegularCurve_cusp`, `curvature_comp_affine`, `curvature_const_smul` |
| Audit evidence | self-review 2026-12-02 on `audit/startup` (findings `F-C1`, `F-C2`); independent review not yet run |
| Last updated | 2026-12-02: kernel and sanity compiled, build clean, axiom audit passed |

## Purpose and scope

(Original plan, superseded by the work log below: curves are now `γ : ℝ → E` in any real inner
product space, `IsRegularCurve` is `C²`, and curvature uses the dimension-free formula.)
Set up the basic objects for `G-C1`: a regular curve `γ : ℝ → ℝ³` (`C³` with `γ' ≠ 0`), arc
length, the unit tangent `T = γ'/|γ'|`, curvature `κ = |γ' × γ''| / |γ'|³`, and, where `κ > 0`,
the normal `N`, binormal `B = T × N` and torsion `τ`.

## Sources and prior work

`S-C1` (do Carmo ch. 1; Pressley). Mathlib (searched 2026-12-02): no curvature, Frenet frame or
torsion; it has `ConstantSpeed` and `BoundedVariation`, which handle arc length via variation.
`Q-C2`: TauCeti and public Lean projects not yet searched.

## Theory development

Open design choices:

- Domain: all of `ℝ`, or an interval `[a, b]`. Closed curves (for `G-C2`) suggest periodic maps
  `ℝ → ℝ³`.
- Use the parametrization-independent formula for `κ`, or reparametrize by arc length first.
  The formula avoids a hard reparametrization theorem early on.
- `κ = 0` makes `N`, `B` and `τ` undefined. State Frenet results only where `κ > 0`.

Sanity triad for the definitions (planned): a line has `κ = 0` (degenerate); a circle of radius
`r` has `κ = 1/r` (instance); a helix has the expected constant `κ` and `τ` (risk-specific); a
reparametrization does not change `κ` (risk-specific, invariance).

## Claims and evidence

None yet.

## Difficulty, barriers and readiness

Foundations compiled (see the work log). Remaining items are listed at the end; the Frenet frame
and torsion move to `N-C2`.

## Outputs and next dependencies

Creates `N-C2` (Frenet–Serret, fundamental theorem of curves).

## Work log 2026-12-02

**`Q-C2` answered.** Nothing to reuse. The pinned Mathlib has no curvature, Frenet frame or
torsion. TauCeti's billiards files (`TauCeti/Dynamics/Billiard/`) use arc-length parametrizations
of table boundaries but define no curvature. A web search found no Lean formalization of
Frenet–Serret or Fenchel; a Lean Zulip thread lists Fenchel and the fundamental theorem of curves
as open project ideas.

**`Q-C1` answered (design).**

- A curve is any `γ : ℝ → E` into a real inner product space; `IsRegularCurve` = `C²` and
  `γ' ≠ 0` everywhere. One definition covers plane curves (`E = ℂ`), space curves and every
  dimension, which Fenchel's theorem needs.
- Curvature `κ = √(‖γ'‖²‖γ''‖² − ⟪γ',γ''⟫²)/‖γ'‖³`: parametrization-independent, no cross
  product, and no hard arc-length reparametrization theorem needed up front. In ℝ³ it equals
  `‖γ' × γ''‖/‖γ'‖³` (Lagrange's identity, `N-C2`).
- Junk values are controlled: the radicand is proved nonnegative; division by zero happens only
  where `γ' = 0` and gives `0`, and every theorem assumes regularity.

**Compiled.** The definitions; `curvature_radicand_nonneg` (Cauchy–Schwarz); `curvature_nonneg`;
`curvature_eq_norm_of_unit_speed` (for unit-speed curves `γ'' ⊥ γ'` and `κ = ‖γ''‖`, the textbook
definition). Sanity:

- degenerate: lines have `κ = 0`, are regular when `v ≠ 0`, and have length `L‖v‖`;
- instance: the arc-length circle `s ↦ r e^{is/r}` is regular, unit-speed, `κ = 1/r`, length `2πr`;
- counterexample: the cusp `t ↦ t² + t³i` is smooth but not regular;
- risk-specific: `κ` is invariant under `t ↦ at + b` (`a ≠ 0`, orientation reversal included);
  `κ(cγ) = κ(γ)/|c|` (curvature scales like inverse length).

**Findings from self-review:**

- `F-C1` (low, open): curves are defined on all of `ℝ`. A curve on an interval `[a, b]` must be
  extended (or a `ContDiffOn` variant added) before theorems about arcs. Closed curves are
  periodic maps, which this handles.
- `F-C2` (low, open): reparametrization invariance is proved only for affine changes of parameter.
  Invariance under every `C²` diffeomorphism is the real statement; it belongs in `N-C2`.

**Still missing:** rigid-motion invariance (`κ(Aγ + p) = κ(γ)` for orthogonal `A`); the helix
(constant `κ` and `τ`); an independent review.
