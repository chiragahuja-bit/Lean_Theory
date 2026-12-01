# N-R7: Passage search and the certified catalogue

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-R7` |
| Title | Untrusted search pipeline and catalogue of certified passages |
| Kind | computation / certificate |
| Addresses | `G-R2`, `G-R3`, `Q-R5` |
| Depends on | `N-R5` (pipeline proven on simple solids), `N-R4` (irrational coordinates) |
| Dependency requirement | compiled first passages; transfer theorem or exact field arithmetic |
| Produces | `scripts/rupert/` search and emit scripts; one Lean certificate per solid; a catalogue table |
| Difficulty | moderate (engineering heavy) |
| Status | exploratory |
| Implementation status | not started |
| Implementation evidence | none |
| Lean evidence | none |
| Audit evidence | not audited |
| Last updated | 2026-12-02: created at seeding |

## Purpose and scope

Scale `N-R5` to the Archimedean, Catalan and Johnson solids reported Rupert (`S-R1`, `S-R2`,
`S-R3`), and record certified Nieuwland lower bounds.

## Theory development

Pipeline:

1. **Vertex data:** exact coordinates for each solid, with a source. Johnson solid coordinates are
   messy and some have no simple closed form; this is the main data risk.
2. **Search:** start from published passages where available (`Q-R5`), otherwise run a local
   optimizer over the two rotations and shift (6 + 2 parameters, or fewer after symmetry).
3. **Exact pre-check in Python:** round to rationals, verify every triangle test exactly with
   `fractions.Fraction` before writing Lean.
4. **Emit Lean:** one module per solid (keep each Lean process under 6 GB).
5. **Catalogue:** a table of solid, source of its Rupert claim, our declaration name, certified
   Nieuwland bound, best-known bound with source.

Order: Archimedean and Catalan solids in `ℚ(√2)` or `ℚ(√5)` first, then Johnson solids.

## Claims and evidence

Nothing yet. Every catalogue entry stays a candidate until its Lean certificate compiles.

## Difficulty, barriers and readiness

Exploratory. Smallest next step: collect exact vertex coordinates and published passage
parameters for the 10 known Rupert Archimedean solids.

## Outputs and next dependencies

Unblocks `N-R8` (open solids).
