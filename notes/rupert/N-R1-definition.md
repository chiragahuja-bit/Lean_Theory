# N-R1: Kernel definition of the Rupert property and the Nieuwland constant

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-R1` |
| Title | Kernel definition of Rupert and Nieuwland, with sanity triad |
| Kind | definition |
| Addresses | `Q-R1`, `Q-R6`, `G-R1`, `G-R3` |
| Depends on | none (Mathlib: `convexHull`, `interior`, `Matrix.specialOrthogonalGroup`) |
| Dependency requirement | none |
| Produces | `LeanTheory/Kernel/Rupert.lean`, `LeanTheory/Sanity/Rupert.lean` (both compiled) |
| Difficulty | moderate: getting the definition exactly right matters more than the proofs |
| Status | verified except the polyhedral instance (pending `N-R5`) |
| Implementation status | complete except the cube instance |
| Implementation evidence | `Kernel/Rupert.lean`, `Sanity/Rupert.lean` |
| Lean evidence | `LeanTheory.Rupert.{PassesThrough, IsRupertSet, IsRupert, ScaledRupert, isRupert_iff_reference, passesThrough_convexHull_iff, isRupert_iff_vertices, scaledRupert_iff_vertices}`; sanity: `isRupert_empty`, `not_isRupert_singleton`, `not_isRupert_pair`, `not_isRupertSet_closedBall`, `passes_without_interior`, `isRupert_of_scaledRupert`, `norm_toEuclideanLin_of_mem_SO3` |
| Audit evidence | self-review 2026-12-02 on `audit/startup` (findings `F-R1`, `F-R2`); independent review not yet run |
| Last updated | 2026-12-02: kernel and sanity compiled, build clean, axiom audit passed |

## Purpose and scope

Fix the meaning of every later `IsRupert P` theorem. This file is the kernel of the Rupert track,
so it gets the strictest review.

Let `π : ℝ³ → ℝ²`, `(x, y, z) ↦ (x, y)` be the projection to the first two coordinates. For
`S ⊆ ℝ³`:

> `S` is **Rupert** if there are `R₁, R₂ ∈ SO(3)` and `t ∈ ℝ²` with
> `π(R₁ S) + t ⊆ interior (π(R₂ S))`.

Read: rotate one copy by `R₁` and look down the `z`-axis; its shadow, shifted by `t`, sits strictly
inside the shadow of the other copy rotated by `R₂`. Then a straight tunnel in direction `z`
through the second copy lets the first copy pass. For a polyhedron, take `S = convexHull ℝ V` for a
finite vertex set `V`.

**Nieuwland constant:** `nieuwland S = sup {s > 0 | s • S passes through S}`, where "passes
through" is the same condition with `R₁ (s • S)` on the left. `S` is Rupert iff some `s ≥ 1`
works; in the literature, Rupert solids have `nieuwland S > 1`.

## Dependencies

None. Mathlib provides `convexHull`, `interior`, and `Matrix.specialOrthogonalGroup`.

## Sources and prior work

- `S-R1` (Steininger–Yurkevich, Math. Comp. 2023): uses this shadow formulation. Section and
  definition number still to record.
- `S-R5` (Noperthedron Lean project): has an `IsRupert`. Compare its statement with ours before
  writing ours (`Q-R6`). If it differs, prove equivalence or record why.

## Theory development

Design decisions and their risks:

1. **SO(3) vs O(3).** Reflecting in `z ↦ -z` does not change `π`, so allowing reflections gives the
   same notion. Use SO(3) and record the reflection fact as a sanity theorem.
2. **Strict interior.** Without "interior", every set passes through itself trivially (take
   `R₁ = R₂`, `t = 0`). This is the most important clause; it gets its own sanity theorem.
3. **Projection commutes with convex hulls.** `π(R (convexHull V)) = convexHull (π (R V))`, because
   `π ∘ R` is linear. So a polyhedron passage is a statement about finitely many points.
4. **Reduction to vertices.** The interior of a convex set is convex, so
   `convexHull A ⊆ interior C` iff `A ⊆ interior C` for convex `C`. Together with 3, a passage for
   a polyhedron needs only: every shifted inner vertex shadow lies in the interior of the outer
   shadow. `N-R2` builds on this lemma.
5. **Degenerate sets.** A planar or lower-dimensional `S` still has a definition. Its shadows can
   have empty interior, which makes it non-Rupert in those cases. That is fine, but the sanity
   file should show it.

## Claims and evidence

Sanity triad and risk-specific checks to prove (all currently **planned**):

- **Degenerate case:** a segment is not Rupert (every shadow is a segment or point, with empty
  interior in ℝ²).
- **Instance:** the cube is Rupert. This comes from `N-R5`. Until then, an easier instance:
  a long thin box, for example `[0,1] × [0,1] × [0,10]`, passes through itself end-first.
  Check that this really is strict before relying on it.
- **Counterexample:** the closed unit ball is not Rupert: every shadow is a unit disk, and a unit
  disk does not fit in the interior of a translate of itself.
- **Risk-specific checks:**
  - `S` passes through itself trivially if "interior" is dropped (shows the clause matters);
  - Rupert is invariant under rotating, translating and scaling `S` by a positive factor;
  - SO(3) and O(3) give the same notion;
  - the vertex reduction (point 4) as a compiled lemma.

## Difficulty, barriers and readiness

Lean-ready. The main risk is a definition that is subtly too weak or too strong, which the sanity
checks above target. Smallest next step: read the `IsRupert` statement in `S-R5`, then write
`Kernel/Rupert.lean`.

## Outputs and next dependencies

Unblocks `N-R2`, `N-R4`, `N-R5`.

## Work log 2026-12-02

**`Q-R6` answered.** The Noperthedron Lean project (Apache 2.0, Lean `v4.36.0`, file
`Noperthedron/MainTheorem.lean`) defines `IsRupert (vertices : Finset (EuclideanSpace ℝ (Fin 3)))`
with SO(3) rotations, an inner offset, and `inner_shadow ⊆ interior outer_shadow`. Our
`IsRupert` is the same statement (`isRupert_iff_reference`, proved by `Iff.rfl`), so our
theorems and theirs are about the same notion. We wrote our own code and depend on nothing from
that project.

**Compiled.**

- Definitions: `projXY` (linear), `shadowMap`, `PassesThrough`, `IsRupertSet`, `IsRupert`,
  `ScaledRupert`. The Nieuwland constant is not defined as a real `sSup`: that would give junk
  values for empty or unbounded sets. We certify lower bounds via `ScaledRupert` instead.
- Vertex reductions: `passesThrough_convexHull_iff`, `isRupert_iff_vertices`,
  `scaledRupert_iff_vertices`. These are what `N-R2` certificates will check.
- Sanity: see the metadata. The degenerate checks cover the empty set, a point and a segment; the
  counterexample is the closed unit ball; the risk-specific checks cover strictness and
  monotonicity in the scale; there is also an isometry lemma.

**Findings from self-review (adversarial):**

- `F-R1` (medium, open, documented): the definition accepts degenerate solids. The empty set is
  Rupert vacuously (`isRupert_empty`, compiled). A flat convex polygon is also Rupert: seen edge-on
  its shadow is a segment inside its face-on shadow. This holds equally for the reference
  statement. **Rule:** every catalogue theorem (`G-R1`–`G-R3`) must come with a compiled proof that
  the solid has nonempty interior, as in the reference `ExistsNonRupertPolyhedron`. Planned
  regression theorem: the flat unit square is Rupert, once `N-R2` can certify interior points.
- `F-R2` (low, open, documented): `ScaledRupert V s` is meaningful only for `s ≥ 1` (for `s = 0`
  the inner shadow is one point). Nieuwland claims must state `1 ≤ s`; `isRupert_of_scaledRupert`
  already does.

**Still missing:** a polyhedral instance (cube, `N-R5`); the SO(3) vs O(3) check; invariance of
`IsRupert` under rotating, translating and scaling the vertex set; an independent adversarial
review of `Sanity/Rupert.lean` by a reviewer who did not write it.
