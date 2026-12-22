# N-R4: Passages survive small perturbations (solids with irrational coordinates)

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-R4` |
| Title | Margin lemma, or exact arithmetic in quadratic fields |
| Kind | research approach / proof |
| Addresses | `Q-R4`, `G-R1` (dodecahedron, icosahedron), `G-R2` |
| Depends on | `N-R1`, `N-R2` |
| Dependency requirement | compiled definition and triangle checker |
| Produces | a transfer theorem from approximate to exact vertices, or exact `ℚ(√d)` sign tests |
| Difficulty | moderate |
| Status | exploratory |
| Implementation status | not started |
| Implementation evidence | none |
| Lean evidence | none |
| Audit evidence | not audited |
| Last updated | 2026-12-02: created at seeding |

## Purpose and scope

The dodecahedron, icosahedron and most Archimedean and Catalan solids have vertex coordinates
involving √2, √5 or the golden ratio φ. The snub solids involve roots of cubic equations. `G-R1`
requires theorems about the exact solids. Two routes:

**Route A: margin lemma (general).** Each triangle test `orient(a, b, p) > 0` is a polynomial in
the vertex coordinates. If every test has value at least `δ > 0` at rational approximations of the
vertices, and every exact vertex is within `ε` of its approximation, a Lipschitz bound shows every
test stays positive at the exact vertices when `ε` is small compared to `δ`. Needs: the explicit
Lipschitz constant (depends on bounds on coordinates and rotation entries), and proved enclosures
of the irrational numbers (for example `1.618 < φ < 1.6181`).

**Route B: exact quadratic arithmetic.** For solids with coordinates in `ℚ(√5)`, compute each
orientation exactly as `u + v√5` with rational `u, v`, and decide its sign exactly (compare `u²`
and `5v²` with signs). No approximation error at all. This doesn't cover the snub solids.

Do Route B first for the dodecahedron and icosahedron (simplest exact statement), and Route A
when needed for the catalogue.

## Claims and evidence

All planned. Paper proof of the Route A constant to be written here before formalizing.

## Difficulty, barriers and readiness

Exploratory. Smallest next step: after `N-R2`, write the Route B sign lemma for `u + v√5` and test
it on one icosahedron passage.

## Outputs and next dependencies

Unblocks `N-R6` and most of `N-R7`.
