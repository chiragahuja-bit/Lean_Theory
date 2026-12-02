# N-C3: Fenchel's theorem

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-C3` |
| Title | Fenchel's theorem: a closed regular curve has total curvature at least `2π` |
| Kind | proof / formalization |
| Addresses | `G-C2` |
| Depends on | `N-C1` (compiled: `curvature`, `IsRegularCurve`, `curvatureRadicand`), `N-C2` (compiled: `HasDerivAt.inv_norm`) |
| Dependency requirement | compiled definitions and derivative lemmas |
| Produces | `Kernel/ClosedCurves.lean`, `Theory/Curves/Fenchel.lean`, `Sanity/Fenchel.lean`, `Theory/Curves/SphereAngle.lean` (SL1), `Sanity/SphereAngle.lean`, `Theory/Curves/FenchelTheorem.lean` (sphere lemma, **Fenchel**), `Sanity/FenchelTheorem.lean` (all compiled) |
| Difficulty | hard (done) |
| Status | **verified**: `fenchel` compiled, unconditional (assumes only `[CompleteSpace E]`) |
| Implementation status | complete |
| Implementation evidence | `Theory/Curves/Fenchel.lean` (reduction), `Theory/Curves/SphereAngle.lean` (SL1), `Theory/Curves/FenchelTheorem.lean` (`sphereLemma`, `fenchel`) |
| Lean evidence | `LeanTheory.Curves.{IsClosedCurve, totalCurvature, hasDerivAt_unitTangent, norm_deriv_unitTangent, totalCurvature_eq_tantrix_length, deriv_periodic, unitTangent_periodic, norm_unitTangent, tantrix_meets_great_circle, tantrix_not_in_open_hemisphere, contDiff_unitTangent, SphereLemma, fenchel_of_sphereLemma}`; sanity: `isClosedCurve_circle`, `totalCurvature_circle`, `fenchel_sharp`, `sphereLemma_hypotheses_sharp`. SL1: `angle_le_one_add_mul_norm_sub`, `norm_sub_le_integral_norm_deriv`, `norm_sub_le_of_bound`, `angle_le_sum_angle`, `angle_le_one_add_mul_integral`, `angle_le_integral_norm_deriv`; sanity: `angle_eq_length_greatCircle`, `chord_lt_angle_antipodal`. Final: `angle_add_angle_eq_pi_of_inner_add`, `sphereLemma`, **`fenchel`**; sanity: `fenchel_E3`, `fenchel_complex`, `fenchel_circle`, `isClosedCurve_circle_twice`, `totalCurvature_circle_twice` |
| Audit evidence | self-review 2026-12-02; independent review not yet run |
| Last updated | 2026-12-02: Fenchel's theorem compiled |

## Purpose and scope

**Target statement** (in any real inner product space `E`):

```
theorem fenchel {γ : ℝ → E} (hγ : IsRegularCurve γ) {L : ℝ} (hcl : IsClosedCurve γ L) :
    2 * π ≤ totalCurvature γ 0 L
```

with `totalCurvature γ 0 L = ∫₀ᴸ κ ‖γ'‖` (parametrization-independent). The equality case (planar
convex curves) is out of scope for now.

## Sources and prior work

`S-C2`: W. Fenchel (1929). The tantrix and hemisphere argument is the standard textbook proof
(do Carmo §5-7; locators to add). The "Horn" step below is the classical argument that a closed
curve on the sphere of length `< 2π` lies in an open hemisphere. Mathlib provides the angle
triangle inequality `InnerProductGeometry.angle_le_angle_add_angle`
(`Mathlib/Geometry/Euclidean/Angle/Unoriented/TriangleInequality.lean`).

## Theory development

**Compiled reduction.** Let `T = γ'/‖γ'‖` (the tantrix).

1. `norm_deriv_unitTangent`: `‖T'‖ = κ‖γ'‖` for every regular `C²` curve. Hence
   `totalCurvature = ∫‖T'‖ = length of the tantrix` (`totalCurvature_eq_tantrix_length`).
2. `tantrix_meets_great_circle`: for every `e`, Rolle's theorem on the `L`-periodic function
   `⟪e, γ⟫` gives `s ∈ (0, L)` with `⟪e, T s⟫ = 0`.
3. `SphereLemma E` (a `Prop`, not assumed): a closed `C¹` curve on the unit sphere meeting every
   great circle has length `≥ 2π`. `fenchel_of_sphereLemma`: `SphereLemma E → Fenchel`.

**Paper proof of the sphere lemma** (to formalize). Let `u` be such a curve with length
`ℓ < 2π`; we derive a contradiction.

- **SL1 (angle ≤ arc length).** For a `C¹` curve `u` on the unit sphere and `a ≤ b`:
  `angle (u a) (u b) ≤ ∫ₐᵇ ‖u'‖`. *This is the one hard analytic step.* Plan: show that
  `g(s) = angle (u a) (u s) − ∫ₐˢ ‖u'‖` is nonincreasing. By the angle triangle inequality,
  `angle (u a) (u (s+h)) ≤ angle (u a) (u s) + angle (u s) (u (s+h))`, and for unit vectors
  `angle x y = 2 arcsin (‖x − y‖/2)`, so `angle (u s) (u (s+h)) / h → ‖u'(s)‖`. A Dini-derivative
  monotonicity lemma (look for `image_le_of_liminf_slope_right_le_deriv_boundary` in Mathlib)
  finishes. Alternative: partition and uniform continuity.
- **SL2 (split in half).** `s ↦ ∫₀ˢ ‖u'‖` is continuous from `0` to `ℓ`; pick `s₁` with
  `∫₀^{s₁} ‖u'‖ = ℓ/2` (intermediate value theorem). Let `p = u 0 = u L` and `q = u s₁`.
- **SL3 (`p ≠ −q`).** By SL1, `angle p q ≤ ℓ/2 < π`, so `⟪p, q⟫ > −1` and `m := p + q ≠ 0`,
  with `⟪p, m⟫ = 1 + ⟪p, q⟫ > 0`.
- **SL4 (no point on the great circle `m⊥`).** If `x = u s` with `⟪x, m⟫ = 0`, then
  `⟪x, p⟫ = −⟪x, q⟫`, so `angle x p + angle x q = π`. But `s` lies on one of the two arcs
  `[0, s₁]` or `[s₁, L]`, each of length `ℓ/2`, and SL1 on both pieces of that arc gives
  `angle p x + angle x q ≤ ℓ/2 < π`. Contradiction.
- **SL5 (open hemisphere).** `s ↦ ⟪u s, m⟫` is continuous, positive at `0` (SL3) and never zero
  (SL4), so it is positive everywhere (intermediate value theorem). This contradicts the
  hypothesis that `u` meets the great circle `m⊥`.

So only SL1 needs real new analysis; SL2–SL5 are elementary.

## Claims and evidence

- Compiled: the reduction (steps 1–3), and sanity: the circle is closed with total curvature exactly
  `2π` (`fenchel_sharp`: Fenchel's bound is attained), and the unit circle's tantrix satisfies all
  hypotheses of `SphereLemma ℂ` with length exactly `2π` (`sphereLemma_hypotheses_sharp`: the
  sphere lemma is not vacuous and its constant is sharp).
- Complete paper proof: SL2–SL5 given SL1. SL1: standard, proof plan above, not written in detail.
- **Fenchel's theorem is proved:** `fenchel` in `Theory/Curves/FenchelTheorem.lean` (see the work
  log below). `fenchel_of_sphereLemma` is the conditional intermediate step.

## Difficulty, barriers and readiness

(Historical, before SL1 was proved.) SL1 was the barrier: Mathlib has the angle triangle inequality but, as far as searched, no
"length of a curve on the sphere ≥ angle between its endpoints". Smallest next step: prove the
local estimate `angle x y ≤ ‖x − y‖ · (1 + O(‖x − y‖²))` for unit vectors, then the monotonicity
argument. SL2–SL5 can be formalized in parallel, taking SL1 as a hypothesis.

## Outputs and next dependencies

Proving SL1–SL5 yields an unconditional `fenchel`. Then Fáry–Milnor (`G-C2`) needs a
Crofton-type or "every plane meets a knotted curve in four points" argument: a separate note.

## Work log 2026-12-02: SL1 compiled

`Theory/Curves/SphereAngle.lean`, `angle_le_integral_norm_deriv`: for `u : ℝ → E` `C¹` with
`‖u t‖ = 1` and `a ≤ b`, `angle (u a) (u b) ≤ ∫ₐᵇ ‖u'‖`.

Route taken (the partition route, not the arccos-derivative route, which breaks where `arccos` is
not differentiable):

1. Local estimate: for unit `x, y` with `‖x − y‖ ≤ η/2` (`0 < η ≤ 1`),
   `angle x y ≤ (1 + η)‖x − y‖`, from `⟪x, y⟫ = 1 − ‖x − y‖²/2` and `Real.cos_bound`.
2. Chord ≤ arc (`‖u t₂ − u t₁‖ ≤ ∫‖u'‖`) and chord ≤ `M (t₂ − t₁)` where `‖u'‖ ≤ M` on `[a, b]`.
3. Equal partition into `N` pieces with every chord `≤ η/2`; Mathlib's
   `InnerProductGeometry.angle_le_angle_add_angle` along the chain; sum the pieces with
   `intervalIntegral.sum_integral_adjacent_intervals`. Result: `angle ≤ (1 + η) ∫ₐᵇ ‖u'‖`.
4. Let `η → 0`.

**Hypothesis added:** `[CompleteSpace E]` for steps 2–4 (the fundamental theorem of calculus for
vector-valued functions). Every finite-dimensional space, `ℂ` and `ℝ³` included, is complete, so
nothing of interest is lost; the final `fenchel` will carry `[CompleteSpace E]`.

**Sanity** (`Sanity/SphereAngle.lean`): on the great circle `s ↦ e^{is}`, angle = arc length for
`0 ≤ θ ≤ π` (the bound is sharp); antipodal points have chord `2 < π = angle`, so the trivial
chord bound could not replace SL1.

**Next:** SL2–SL5 (split the curve into two halves of equal length, show `p ≠ −q`, show the curve
misses the great circle `(p + q)⊥`, conclude it lies in an open hemisphere). Then prove
`SphereLemma E` for complete `E` and obtain an unconditional `fenchel`.

## Work log 2026-12-02: Fenchel's theorem compiled

`Theory/Curves/FenchelTheorem.lean`:

```
theorem fenchel [CompleteSpace E] {γ : ℝ → E} (hγ : IsRegularCurve γ) {L : ℝ}
    (hcl : IsClosedCurve γ L) : 2 * π ≤ totalCurvature γ 0 L
```

**Scope statement.** For every complete real inner product space `E` (so `ℝ³`, `ℂ`, every `ℝⁿ`),
every `γ : ℝ → E` that is `C²` with `γ' ≠ 0` everywhere and `L`-periodic (`L > 0`) satisfies
`2π ≤ ∫₀ᴸ κ(t)‖γ'(t)‖ dt`, with `κ` the dimension-free curvature of `Kernel/Curves`. Curves
traversed several times are allowed (`L` need not be the minimal period). Not covered: the equality
case (planar convex curves), piecewise-smooth curves, curves defined only on `[0, L]` (they must be
given as periodic maps on `ℝ`, finding `F-C1`).

**Sphere lemma** (`sphereLemma`), simplified from the plan: SL3 (`p ≠ −q`) and SL5 (the
intermediate value argument) were not needed. The hypothesis "meets every great circle" directly
gives a point `x` on the great circle orthogonal to `p + q` (even if `p + q = 0`), where
`angle p x + angle x q = π` (`angle_add_angle_eq_pi_of_inner_add`), contradicting SL1 on the arc
containing `x`.

**Sanity:** `fenchel` applies in `ℝ³` and `ℂ` (instances found automatically); it agrees with the
circle's exact total curvature `2π`; the doubly traversed circle (total curvature `4π`) is
admitted, so `IsClosedCurve` does not secretly require a minimal period.

**Novelty claim (with care):** as far as searched on 2026-12-02 (Mathlib, TauCeti, web search),
no prior formal proof of Fenchel's theorem was found. This is not a guarantee: the search did not
cover other proof assistants (Isabelle/AFP, HOL Light, Coq/Rocq), and Lean projects outside
Mathlib and TauCeti were searched only through the web.

**Next for `G-C2`:** Fáry–Milnor (a knotted curve has total curvature `> 4π`). It needs a
definition of knottedness; a separate note.

## Independent review 2026-12-02

A fresh reviewer (no access to the development discussion; read-only) reviewed the definitions and
headline statements of `Kernel/Curves`, `Kernel/SpaceCurves`, `Kernel/ClosedCurves`,
`Theory/Curves/*`, the curve sanity files and notes `N-C1`–`N-C3`, testing suspicions with scratch
Lean files outside the repository.

**Outcome: no critical issues, no definition bugs.** Checked and found correct: `curvature`
(standard parametrization-free formula; equals `‖γ'×γ''‖/‖γ'‖³` in ℝ³), `curvature_eq_norm_of_unit_speed`,
`norm_deriv_unitTangent`, `torsion` and `frenet_serret` (hypotheses satisfiable, `τ ≠ 0` exercised),
`angle_le_integral_norm_deriv`, `sphereLemma`, `fenchel` (exactly Fenchel's theorem for closed
regular `C²` curves, scope stated accurately), and the circle and helix sanity values (the helix
binormal re-derived by hand). `#print axioms` for `fenchel`, `frenet_serret`,
`angle_le_integral_norm_deriv`: standard axioms only. The reviewer also showed `fenchel` is
vacuous (correctly) in dimension 1: no regular closed curve `ℝ → ℝ` exists.

Findings and resolution:

- Minor, **fixed**: stale text saying Fenchel was conditional (`Theory/Curves/Fenchel.lean`
  module docstring; this note's "Claims" and "Barriers" sections and evidence row).
- Minor, **fixed**: `N-C1` scope paragraph described the original ℝ³ / `C³` plan, not the code.
- Minor, **fixed**: `N-C2` scope listed general-speed Frenet–Serret under unit 2 as if done.
- Note, **recorded**: `[CompleteSpace E]` in `fenchel` is an artefact of the vector-valued
  fundamental theorem of calculus; harmless for ℝⁿ and ℂ.
- Note, **recorded**: the novelty search did not cover other proof assistants (now stated above).
- Note, **open (optional)**: no sanity check computes `totalCurvature` for a non-unit-speed or
  non-planar closed curve (for example an ellipse); the general-speed path is covered indirectly by
  `norm_deriv_unitTangent` and the helix.

