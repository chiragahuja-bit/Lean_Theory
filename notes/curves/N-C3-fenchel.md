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
| Produces | `Kernel/ClosedCurves.lean`, `Theory/Curves/Fenchel.lean`, `Sanity/Fenchel.lean` (compiled); the sphere lemma (open) |
| Difficulty | hard: the sphere lemma needs "angle ≤ arc length" on the sphere |
| Status | Fenchel **conditional** on `SphereLemma` (compiled); sphere lemma proof-ready on paper except step SL1 |
| Implementation status | reduction complete; sphere lemma not started |
| Implementation evidence | `Theory/Curves/Fenchel.lean` |
| Lean evidence | `LeanTheory.Curves.{IsClosedCurve, totalCurvature, hasDerivAt_unitTangent, norm_deriv_unitTangent, totalCurvature_eq_tantrix_length, deriv_periodic, unitTangent_periodic, norm_unitTangent, tantrix_meets_great_circle, tantrix_not_in_open_hemisphere, contDiff_unitTangent, SphereLemma, fenchel_of_sphereLemma}`; sanity: `isClosedCurve_circle`, `totalCurvature_circle`, `fenchel_sharp`, `sphereLemma_hypotheses_sharp` |
| Audit evidence | self-review 2026-12-02; independent review not yet run |
| Last updated | 2026-12-02: reduction to the sphere lemma compiled |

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
- **Fenchel's theorem itself is not yet proved.** `fenchel_of_sphereLemma` is conditional.

## Difficulty, barriers and readiness

SL1 is the barrier: Mathlib has the angle triangle inequality but, as far as searched, no
"length of a curve on the sphere ≥ angle between its endpoints". Smallest next step: prove the
local estimate `angle x y ≤ ‖x − y‖ · (1 + O(‖x − y‖²))` for unit vectors, then the monotonicity
argument. SL2–SL5 can be formalized in parallel, taking SL1 as a hypothesis.

## Outputs and next dependencies

Proving SL1–SL5 yields an unconditional `fenchel`. Then Fáry–Milnor (`G-C2`) needs a
Crofton-type or "every plane meets a knotted curve in four points" argument: a separate note.
