# N-R5: First certified passages: cube, tetrahedron, octahedron

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-R5` |
| Title | End-to-end certificates for the rational Platonic solids |
| Kind | certificate |
| Addresses | `G-R1`, `G-R3` |
| Depends on | `N-R1`, `N-R2`, `N-R3` |
| Dependency requirement | compiled `IsRupert`, checker soundness, rational rotation lemma |
| Produces | `cube_isRupert`, `tetrahedron_isRupert`, `octahedron_isRupert`, and certified Nieuwland lower bounds |
| Difficulty | routine to moderate |
| Status | stated |
| Implementation status | not started |
| Implementation evidence | none |
| Lean evidence | none |
| Audit evidence | not audited |
| Last updated | 2026-12-02: created at seeding |

## Purpose and scope

The first test of the whole pipeline, on solids with rational vertices:

- cube: `(±1, ±1, ±1)`;
- regular tetrahedron: `(1, 1, 1), (1, −1, −1), (−1, 1, −1), (−1, −1, 1)`;
- regular octahedron: `(±1, 0, 0), (0, ±1, 0), (0, 0, ±1)`.

Sanity on the data: compiled checks that all edges of each solid have equal length, so the Lean
vertex sets really are the regular solids.

## Sources and prior work

- Cube: classical (Prince Rupert; Nieuwland). Its Nieuwland constant is reported as `3√2/4 ≈ 1.0607`.
  Locator to confirm via `S-R6`.
- Tetrahedron and octahedron: shown Rupert in the literature (`S-R6`; earlier paper: Scriba 1968,
  locator to check). An exact Nieuwland value for the octahedron is claimed in `S-R7`
  (arXiv:2609.10788), not read yet.

## Theory development

Plan: a small Python script (untrusted, outside the trusted path) searches for two quaternions and a
shift, rounds them to rationals, and checks the triangle certificate in exact rational arithmetic
before emitting Lean data. Lean then checks the certificate with `kernel_fact` or `eval_cert`.

For `G-R3`, repeat with the inner solid scaled by a rational `s > 1` as large as the search allows,
for example `s = 1.06` for the cube. Comparing with `3√2/4` tells us how close the pipeline gets to
the optimum.

## Claims and evidence

All planned.

## Difficulty, barriers and readiness

Blocked until `N-R1`, `N-R2`, `N-R3` compile. The search is easy for these solids.

## Outputs and next dependencies

First compiled `IsRupert` theorems. Unblocks `N-R7`.
