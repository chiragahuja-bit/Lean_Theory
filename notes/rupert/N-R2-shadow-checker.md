# N-R2: Exact checker for strict shadow containment

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-R2` |
| Title | Triangle certificates for strict shadow containment |
| Kind | certificate |
| Addresses | `Q-R2`, `G-R1` |
| Depends on | `N-R1` (definition and vertex reduction lemma) |
| Dependency requirement | compiled `IsRupert` and the lemma "`convexHull A ⊆ interior C` iff `A ⊆ interior C` for convex `C`" |
| Produces | `LeanTheory/Certificates/RupertCert.lean`: certificate format, checker, soundness theorem, accepted and rejected fixtures |
| Difficulty | moderate |
| Status | stated / lean-ready after `N-R1` |
| Implementation status | not started |
| Implementation evidence | none |
| Lean evidence | none |
| Audit evidence | not audited |
| Last updated | 2026-12-02: created at seeding |

## Purpose and scope

Turn "the shifted inner shadow lies strictly inside the outer shadow" into finitely many exact
sign checks that Lean can verify with `kernel_fact` or `eval_cert`.

## Theory development

**Idea: one triangle per inner point.** No convex hull computation is needed in Lean. For each
inner vertex shadow `p` (after the shift `t`), the untrusted search names three outer vertex
shadows `a, b, c`. The checker verifies that `p` is strictly inside triangle `abc`:

```
orient(a, b, p) > 0,  orient(b, c, p) > 0,  orient(c, a, p) > 0
where orient(u, v, w) = (v - u) × (w - u)   (2D cross product)
```

(or all three `< 0` if the triangle is clockwise).

**Soundness lemma (to prove):** if all three orientations are strictly positive, then `p` lies in
the interior of the triangle `abc`, so in the interior of `convexHull {a, b, c}`, so in the
interior of the outer shadow, because `a, b, c` belong to it. Combined with the vertex reduction
of `N-R1`, the whole inner shadow lies in the interior. This gives `IsRupert`.

**Certificate data:** two rotation matrices (exact, see `N-R3`), a shift `t`, and for each inner
vertex a triple of outer vertex indices. Every check is a sign test of a polynomial in the data,
so with rational data it is a rational comparison.

**Why this is a good format:** simple soundness proof, linear in the number of vertices, and
failure localizes to a single vertex.

## Claims and evidence

- Planned: the soundness theorem.
- Planned: an accepted fixture (a point inside a triangle) and a rejected fixture (a point on an
  edge must be rejected, which checks strictness).

## Difficulty, barriers and readiness

Lean-ready once `N-R1` compiles. Possible friction: interior in `ℝ × ℝ` vs `EuclideanSpace ℝ (Fin 2)`;
pick one representation in `N-R1` and keep it.

## Outputs and next dependencies

Unblocks `N-R5`, and `N-R4` reuses the orientation margins.
