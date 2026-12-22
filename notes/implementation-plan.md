# Theory development and verification plan

This is the project index and plan of record. Keep stable identifiers when titles or priorities
change; detailed work belongs in notes following `notes/note-template.md`.

## 0. Current status

Two tracks, seeded 2026-12-02.

- **Rupert track (active).** Build the first machine-checked catalogue of *Rupert passages* for
  classical polyhedra, with every passage certified by exact arithmetic in Lean, and certified lower
  bounds on their Nieuwland constants. The literature establishes these passages numerically or in
  papers; a Lean-checked catalogue, and any improvement on a best-known Nieuwland bound, would be
  new. The open solids are a long shot, not a commitment.
- **Curves track (parked, user to pick up).** Classical differential geometry of curves:
  curvature, Frenet–Serret, the fundamental theorem of curves, then Fenchel and Fáry–Milnor.
  The pinned Mathlib has no curve curvature or Frenet frames (searched 2026-12-02).

**Verified foundation:** the template's worked example and certificate toolkit, plus the Rupert
kernel (`Kernel/Rupert.lean`: `IsRupert`, `ScaledRupert`, vertex reductions) and its sanity
checks (`Sanity/Rupert.lean`). No solid is certified Rupert yet. Curves: definitions (regular curve, arc length, dimension-free
curvature), the space-curve formulas (cross product, Lagrange's identity, torsion), the
Frenet–Serret equations for unit-speed curves (`Theory/Curves/Frenet`) and sanity checks compile,
including the helix (`Kernel/Curves`, `Kernel/SpaceCurves`, `Sanity/Curves`,
`Sanity/SpaceCurves`). **Fenchel's theorem is proved** (`Theory/Curves/FenchelTheorem.fenchel`, unconditional,
for complete inner product spaces).
**Everything below about Rupert or curves is sourced or planned, not verified.**

Most useful ready choices: curves: rest of `N-C2` (general speed, invariance, fundamental
theorem) or Fáry–Milnor (new note); Rupert `N-R2`
(shadow-containment checker) and `N-R3` (exact rational rotations).

## 1. Goal registry

| ID | Goal and success criterion | Supports / supported by | Status | Evidence needed |
| --- | --- | --- | --- | --- |
| `G-R1` | **Certified Platonic passages.** For each of the 5 Platonic solids `P`, a compiled theorem `IsRupert P` about the exact solid (not a rational approximation), standard axioms only. | supported by `N-R1`–`N-R6` | active | compiled declarations + audit |
| `G-R2` | **Certified catalogue.** Extend `G-R1` to the Archimedean (10 known), Catalan (11 known) and Johnson (87 known) solids reported Rupert in the literature. Success: one compiled `IsRupert` theorem per solid, plus a table mapping each to its source. | supported by `G-R1`, `N-R7` | open | compiled declarations per solid |
| `G-R3` | **Certified Nieuwland bounds.** For each solid in `G-R1`/`G-R2`, a compiled lower bound `s ≤ nieuwland P` from an explicit passage of the scaled copy `s·P`. Match the best-known numerical values; any strict improvement is a new result. | supported by `G-R1`, `G-R2` | open | compiled bounds + comparison table with sources |
| `G-R4` | **Open cases (long shot).** For any of the 10 solids whose Rupert status is open (`Q-R7`), either a certified passage or a recorded barrier from a documented search. | supported by `N-R7`, `N-R8` | open, not active | a compiled passage, or a search log |
| `G-C1` | **Curve theory.** Regular curves in ℝ² and ℝ³: arc length, curvature, torsion, Frenet frame; Frenet–Serret equations; the fundamental theorem of curves; sanity on lines, circles and helices. | supported by `N-C1`–`N-C3` | active | compiled declarations + sanity triad |
| `G-C2` | **Total-curvature theorems.** Fenchel (a closed space curve has total curvature ≥ 2π) and Fáry–Milnor (a knotted one has total curvature > 4π). | supported by `G-C1`, `N-C3` | Fenchel **achieved** (`fenchel`); Fáry–Milnor open | compiled declarations |

## 2. Question registry

| ID | Question | Needed by | Status | Current best answer / barrier |
| --- | --- | --- | --- | --- |
| `Q-R1` | Which exact definition of the Rupert property to formalize, and is it equivalent to the "hole through the solid" picture? | `N-R1`, all `G-R*` | answered (definition); hole picture informal | Literature uses the shadow form: rotations `R₁, R₂` and a planar shift `t` with `π(R₁P) + t ⊆ interior π(R₂P)`. Compare with the Noperthedron Lean project's `IsRupert`. |
| `Q-R2` | How do we certify strict containment of one projected point set in the interior of another's convex hull with exact arithmetic? | `N-R2` | open | Plan: the outer shadow gets a certified convex cycle of vertices; each inner vertex is checked strictly inside every edge half-plane. |
| `Q-R3` | How do we avoid trigonometry in rotations? | `N-R3` | open | Plan: rational unit quaternions give exact rational rotation matrices, dense in SO(3). |
| `Q-R4` | How do we certify solids with irrational coordinates (√2, √5, golden ratio, tribonacci constant)? | `N-R4`, `G-R1` (dodecahedron, icosahedron), `G-R2` | open | Plan: Rupert is an open condition. Prove a margin lemma: a passage with slack δ survives vertex perturbations of size < δ/2, then use rational approximations with proved error. |
| `Q-R5` | Where do candidate passages come from (published parameters, our own search)? | `N-R7` | open | Sources `S-R2`, `S-R3` report optimized passages; availability of their data is unconfirmed. |
| `Q-R6` | Can definitions or code from the Noperthedron Lean project (`S-R5`) be reused, given the license and the Lean version (`v4.36.0` here)? | `N-R1` | answered | Apache 2.0, Lean `v4.36.0`. Its `IsRupert` statement equals ours (`isRupert_iff_reference`). We use no code from it. |
| `Q-R7` | What is the current list of open solids? | `G-R4` | answered (sourced, 2026-12-02) | Archimedean: snub cube, snub dodecahedron, rhombicosidodecahedron (a 2026 preprint `S-R7` claims the last is not Rupert). Catalan: deltoidal and pentagonal hexecontahedron. Johnson: J72, J73, J74, J75, J77. Sources `S-R6`, `S-R3`; re-check before relying on it. |
| `Q-C1` | Which curve regularity class and which definition of curvature fit Mathlib best? | `N-C1` | answered | `γ : ℝ → E`, `C²`, `γ' ≠ 0`; dimension-free `κ = √(‖γ'‖²‖γ''‖² − ⟪γ',γ''⟫²)/‖γ'‖³` (`Kernel/Curves`). |
| `Q-C2` | Is any curve theory already formalized in TauCeti or a public Lean project? | `N-C1` | answered (2026-12-02) | No: TauCeti billiards use arc-length parametrizations without curvature; no public Frenet–Serret or Fenchel formalization found. |

## 3. Note registry and dependency graph

| ID | Note | Addresses | Depends on | Difficulty | Status / Lean readiness | Next action |
| --- | --- | --- | --- | --- | --- | --- |
| `N-R1` | [rupert/N-R1-definition.md](rupert/N-R1-definition.md): kernel definition of Rupert and Nieuwland, sanity triad | `Q-R1`, `Q-R6`, `G-R1` | none | moderate | verified except the cube instance (`N-R5`) | independent review; invariance checks |
| `N-R2` | [rupert/N-R2-shadow-checker.md](rupert/N-R2-shadow-checker.md): exact checker for strict shadow containment and its soundness | `Q-R2` | `N-R1` (compiled: `isRupert_iff_vertices`) | moderate | lean-ready | state the certificate format and soundness theorem |
| `N-R3` | [rupert/N-R3-rational-rotations.md](rupert/N-R3-rational-rotations.md): rotation matrices from rational quaternions | `Q-R3` | none | routine | stated / lean-ready | prove the quaternion matrix is orthogonal with determinant 1 |
| `N-R4` | [rupert/N-R4-margin-lemma.md](rupert/N-R4-margin-lemma.md): Rupert passages survive small vertex perturbations | `Q-R4` | `N-R1`, `N-R2` | moderate | exploratory | write the paper proof with explicit constants |
| `N-R5` | [rupert/N-R5-first-passages.md](rupert/N-R5-first-passages.md): cube, tetrahedron, octahedron end to end | `G-R1`, `G-R3` | `N-R1`, `N-R2`, `N-R3` (compiled) | routine to moderate | stated | blocked until `N-R1`–`N-R3` compile |
| `N-R6` | dodecahedron and icosahedron (golden ratio) | `G-R1` | `N-R4`, `N-R5` | moderate | not created | create after `N-R4` |
| `N-R7` | [rupert/N-R7-search-and-catalogue.md](rupert/N-R7-search-and-catalogue.md): untrusted passage search and catalogue pipeline | `G-R2`, `G-R3`, `Q-R5` | `N-R5` | moderate | exploratory | collect published passage data and vertex coordinates |
| `N-R8` | open solids: search log and barriers | `G-R4` | `N-R7` | research | not created | only after `G-R2` is well under way |
| `N-C1` | [curves/N-C1-foundations.md](curves/N-C1-foundations.md): regular curves, arc length, curvature | `G-C1`, `Q-C1`, `Q-C2` | none | moderate | verified (foundations) | rigid-motion invariance; independent review |
| `N-C2` | [curves/N-C2-frenet.md](curves/N-C2-frenet.md): cross product, torsion, helix (unit 1); Frenet frame, Frenet–Serret, reparametrization and rigid-motion invariance (unit 2); fundamental theorem (unit 3) | `G-C1` | `N-C1` (compiled) | moderate to hard | units 1–2 verified (unit-speed Frenet–Serret) | general speed; invariance; unit 3 |
| `N-C3` | [curves/N-C3-fenchel.md](curves/N-C3-fenchel.md): Fenchel via the tantrix | `G-C2` | `N-C1`, `N-C2` (compiled) | hard | **verified** (`fenchel`), independently reviewed | Fáry–Milnor note |

Dependency graph (Rupert): `N-R1 → N-R2 → N-R5 → N-R7 → N-R8`, `N-R3 → N-R5`,
`N-R1, N-R2 → N-R4 → N-R6`. Curves: `N-C1 → N-C2 → N-C3`.

A dependency is established only when its required output is a compiled Lean declaration. A note
may explore a conditional dependency, but the edge and all downstream status must remain marked
unverified.

## 4. Strict audit status

| Audit | Value |
| --- | --- |
| Audited commit | `aa46576` (template initial commit), plus the import fix `F-1` on branch `audit/startup` |
| Scope | full startup audit (first audit of this checkout) |
| Kernel coverage | complete: the only kernel is `Kernel/Example.lean` (`OscParams`, `energy`, `OscillatorLaw`, `energy_nonneg`, `hasDerivAt_energy`, `energy_conserved`, `potential_le_energy`), each reviewed by hand. The law has the sanity triad (`free_velocity_const`, `instOscillatorLawCos`, `not_oscillatorLaw_exp`) and risk-specific checks for time-translation and linearity (`OscillatorLaw.shift`, `.add`, `.smul` in `Bridge/Example`) and a rejected certificate fixture (`initialStates_not_le_small`). No kernel findings. |
| Commands run | `scripts/setup.sh --no-build` (Lean toolchain `v4.36.0` installed by elan, Mathlib cache 9117 files fetched): ok. `lake build`: ok, 6528 jobs, no warnings. `lake env lean scripts/check_axioms.lean`: passed for 5924 declarations (standard axioms only). Repository search for `axiom`/`sorry`/`admit`/`decide` variants: only metaprogramming uses of `Decidable.decide` and the task server's `sorry` detection, no uses in proofs. `lake build theory_loop theory_server` after `F-1`: ok, 9789 jobs, with the 7 pre-existing warnings of `F-2`. |
| Open findings | `F-2` (low), `F-R1` (medium, documented), `F-R2` (low, documented), `F-C1`, `F-C2` (low, documented in `N-C1`), `F-C3`, `F-C4` (low, documented in `N-C2`). See below. |
| Missing sanity checks | none for the existing kernel |

Findings:

- `F-1` (low, **fixed** on `audit/startup`): `theory_loop.lean` and `theory_server.lean` loaded the
  `LeanTheory` root module at runtime (`importModules`) but imported only `LeanTheory.Elaborate` at
  the top, so Lake did not guarantee the full library was built before they ran. Both now
  `import LeanTheory`.
- `F-2` (low, open, cosmetic): `theory_server.lean` has 34 lines over 100 characters (embedded HTML
  and JavaScript strings), giving 7 long-line linter warnings when the executable is built. The
  default `lake build` target is unaffected.
- `F-R1` (medium, open, documented in `N-R1`): `IsRupert` (ours and the reference) holds for the
  empty vertex set and for flat polygons. Every catalogue theorem must also prove nonempty
  interior. Blocks: nothing yet; constrains the statements of `G-R1`–`G-R3`.
- `F-R2` (low, open, documented in `N-R1`): `ScaledRupert V s` is meaningful only for `s ≥ 1`.
- `F-C1` (low, open): curves are maps on all of `ℝ`; arcs on `[a, b]` need an extension or a
  `ContDiffOn` variant.
- `F-C2` (low, open): reparametrization invariance is compiled only for affine reparametrizations.
- `F-C3` (low, open): torsion needs `C³`; `IsRegularCurve` gives only `C²`. Torsion theorems must
  assume `C³`.
- `F-C4` (low, documented): torsion sign follows Pressley (`B' = −τN`); do Carmo has the opposite
  sign.

## 5. Corrections and assumption ledger

No model laws or empirical inputs: both tracks are pure mathematics. Sources, with evidence level:

| ID | Source | Used for | Evidence level |
| --- | --- | --- | --- |
| `S-R1` | J. Steininger, S. Yurkevich, *An algorithmic approach to Rupert's problem*, Math. Comp. 92 (2023); [arXiv:2112.13754](https://arxiv.org/pdf/2112.13754.pdf) | definition, Rupert results for Archimedean/Catalan/Johnson solids (Theorems 3–4 per secondary sources), decidability for algebraic coordinates | published theorem; locators to check |
| `S-R2` | A. Fredriksson, *Optimizing for the Rupert property*, [arXiv:2210.00601](https://arxiv.org/abs/2210.00601) | further Catalan (triakis tetrahedron, pentagonal icositetrahedron) and Johnson passages, Nieuwland values | numerical results; rigor to check |
| `S-R3` | *Some New Insights from Highly Optimized Polyhedral Passages*, [arXiv:2509.08190](https://arxiv.org/pdf/2509.08190) | best-known passages, list of the remaining open solids | numerical results |
| `S-R4` | J. Steininger, S. Yurkevich, *A convex polyhedron without Rupert's property*, [arXiv:2508.18475](https://arxiv.org/pdf/2508.18475) | the Noperthedron; refutes "every convex polyhedron is Rupert" | published proof, formalized in `S-R5` |
| `S-R5` | Noperthedron Lean project ([Reservoir](https://reservoir.lean-lang.org/@jcreedcmu/Noperthedron), [blueprint](https://leanprover.github.io/verso-blueprint/reference-blueprints/v4.30.0/noperthedron/Main-Theorems/)) | possible reusable `IsRupert` definition (`Q-R6`) | external Lean code; not inspected, not a dependency |
| `S-R6` | [Wikipedia: Prince Rupert's cube](https://en.wikipedia.org/wiki/Rupert_property); [Polytope Wiki: Rupert property](https://polytope.miraheze.org/wiki/Rupert_property) | counts and open lists (`Q-R7`) | secondary sources |
| `S-R7` | *Lonely Solids*, [arXiv:2606.26135](https://arxiv.org/pdf/2606.26135); *The Nieuwland number of the Octahedron*, [arXiv:2609.10788](https://arxiv.org/pdf/2609.10788); *A stellated tetrahedron that is probably not Rupert*, [arXiv:2604.26531](https://arxiv.org/pdf/2604.26531) | recent status changes and exact Nieuwland values | preprints; not read |
| `S-C1` | Standard texts on curves (do Carmo, *Differential Geometry of Curves and Surfaces*, ch. 1; Pressley, *Elementary Differential Geometry*) | `G-C1` | textbook; locators to add |
| `S-C2` | W. Fenchel (1929); I. Fáry (1949); J. Milnor, *On the total curvature of knots*, Ann. of Math. (1950) | `G-C2` | published theorems; locators to check |

Corrections to watch:

- "Known Rupert" in `S-R6` mixes rigorous proofs and numerical searches. `G-R2` treats every entry as
  a candidate until a Lean certificate exists.
- Counts differ between sources (for example 9 vs 11 Catalan, 82 vs 87 Johnson) because of later
  results. Record the source and date for each catalogue entry.

## 6. Theory tracks and model ladder

**Rupert.** Frontier: nothing compiled. Technique: an untrusted search proposes a pose (two rational
quaternions and a shift); a proved checker confirms strict containment with exact rational
arithmetic (`kernel_fact`/`eval_cert`); for irrational solids a margin lemma transfers the result
from a rational approximation to the exact solid. First deliverable: `cube_isRupert`.
Ladder: rational-coordinate solids (cube, tetrahedron, octahedron) → quadratic irrationals
(dodecahedron, icosahedron, most Archimedean/Catalan) → higher-degree algebraic coordinates (snub
solids).

**Curves.** Frontier: definitions, unit-speed curvature formula, line/circle/cusp sanity, affine
reparametrization and scaling invariance, cross-product curvature, torsion, helix, planar curves
have zero torsion. Ladder: plane curves (signed curvature, turning) → space
curves (Frenet frame, torsion) → global theorems (Fenchel, Fáry–Milnor).

## 7. Work selection

Interactive mode: after each work unit report status and ask the user to choose a ready note, a
goal/question or a topic for discussion. Record user ideas and sources in the affected notes
(`add notes`/`modify notes` for a discussion, `update notes from ...` for files or URLs); changes to
implemented notes become separate code patch notes.

Autonomous mode (`keep working`): choose the highest-value ready note, preferring work that
unblocks several dependants, closes a validity gap, tests a risky conjecture or produces a reusable
theorem. Continue across work units without waiting for a choice; stop for a genuine user decision,
missing authorization or absence of useful ready work.

Current priority order (provisional):

1. `N-R1`: the definition everything else depends on; settles `Q-R1` and `Q-R6`.
2. `N-R3`: routine and independent; can run in parallel with `N-R1`.
3. `N-R2`: the checker; unblocks every passage.
4. `N-R5`: the first end-to-end certificate (cube), which tests the whole pipeline.
5. `N-R4`, then `N-R6` and `N-R7`.
6. Curves (user's current focus): Fenchel done; next the rest of `N-C2` or Fáry–Milnor.

## 8. Running a work unit

1. Resolve the selected `G-*`, `Q-*`, `N-*` or discussion topic to one coherent task.
2. Check dependency evidence and read the relevant notes, sources and compiled declarations.
3. Perform literature study, discovery, proof, counterexample search, computation, formalization or
   certification as appropriate to readiness.
4. Compile and strictly audit Lean output. For foundational changes, include existing affected
   code and add risk-specific or regression sanity checks. Do not promote an output to verified on
   informal evidence or on compilation alone.
5. Update the note graph, registries, barriers and this progress log.
6. Report verified and unverified outcomes separately and identify ready next work.

## 9. Definition of done

For a research note: claims and evidence are classified, dependencies and barriers are current,
outputs are recorded, and the next readiness-changing action is explicit.

For a verified result: declarations compile with docstrings and sanity theorems, zero warnings,
the axiom audit passes, semantic audit findings are resolved, entry points are registered, and the
note gives an honest scope statement. Kernel definitions have the sanity triad plus risk-specific
checks.

For a goal: every required declaration compiles for the stated solids or curves, and every claimed
dependency is backed by the recorded level of evidence.

## 10. Evidence gates

- `G-R1`, `G-R2`: an `IsRupert P` theorem where `P` is the exact solid as defined in Lean (exact
  coordinates, possibly irrational), never only a rational approximation. Sanity: the vertex set
  defined in Lean has the expected symmetry and edge lengths.
- `G-R3`: a compiled `s ≤ nieuwland P` for an explicit rational `s`; claims of improvement must
  cite the best-known value with source and date.
- `G-R4`: either a compiled passage, or a search log stating exactly what was searched and how.
- `G-C1`, `G-C2`: compiled theorems with the regularity hypotheses stated; sanity on line, circle,
  helix.

## 11. Progress log

- **2026-12-02: startup audit and seeding.** Ran the full startup audit (section 4), fixed `F-1`,
  recorded `F-2`. Seeded the Rupert track (`G-R1`–`G-R4`, `Q-R1`–`Q-R7`, `N-R1`–`N-R8`) and the
  curves track (`G-C1`, `G-C2`, `Q-C1`, `Q-C2`, `N-C1`–`N-C3`). Searched the pinned Mathlib: no
  curve curvature, Frenet frames, polyhedra or Rupert; it has `convexHull`, `ConstantSpeed` and
  `BoundedVariation`. Nothing verified yet beyond the template example. Next: `N-R1`.
- **2026-12-02: `N-R1` (Rupert kernel).** Compared with the Noperthedron project's `IsRupert`
  (same statement; `Q-R6` answered). Compiled `Kernel/Rupert.lean` (definitions, vertex
  reductions) and `Sanity/Rupert.lean` (empty, point, segment, ball, strictness, monotonicity in the
  scale, isometry). `lake build`: no warnings. Axiom audit passed for 5970 declarations.
  Self-review found `F-R1`, `F-R2`. Not done: the cube instance (needs `N-R2`), invariance checks,
  independent review. Next ready: `N-R2`, `N-R3`.
- **2026-12-02: `N-C1` (curves foundations).** User switched focus to curves. `Q-C1`, `Q-C2`
  answered. Compiled `Kernel/Curves.lean` (regular curves, speed, unit tangent, arc length,
  dimension-free curvature, unit-speed formula) and `Sanity/Curves.lean` (line, arc-length circle
  `κ = 1/r` and length `2πr`, cusp not regular, affine reparametrization and scaling invariance).
  `lake build`: no warnings. Axiom audit passed for 6026 declarations. Self-review found `F-C1`,
  `F-C2`. Next ready: `N-C2`.
- **2026-12-02: `N-C2` unit 1 (space curves).** Compiled `Kernel/SpaceCurves.lean` (`vec3`,
  coordinate derivative rule, `cross` equal to Mathlib's `crossProduct`, Lagrange's identity,
  `κ = ‖γ' × γ''‖/‖γ'‖³`, torsion) and `Sanity/SpaceCurves.lean` (helix `κ = a/(a²+b²)`,
  `τ = b/(a²+b²)`; zero pitch gives the circle; plane curves have `τ = 0`; mirror image flips `τ`).
  `lake build`: no warnings. Axiom audit passed for 6072 declarations. Findings `F-C3`, `F-C4`.
  Next ready: `N-C2` unit 2.
- **2026-12-02: `N-C2` unit 2 (Frenet–Serret).** Compiled `Theory/Curves/Frenet.lean`: Frenet
  frame, orthonormality, and `frenet_serret` (`T' = κN`, `N' = −κT + τB`, `B' = −τN`) for
  unit-speed `C³` curves at points with `κ > 0`. Sanity: the unit-speed helix satisfies all
  hypotheses (`κ = a`, `τ = b`), with explicit `N` and `B`; on a line `N = 0`, so `κ > 0` is
  necessary. `lake build`: no warnings. Axiom audit passed for 6137 declarations. Next ready:
  `N-C3` (Fenchel) or the general-speed and invariance parts of `N-C2`.
- **2026-12-02: `N-C3` (Fenchel, reduction).** Compiled `Kernel/ClosedCurves.lean`
  (`IsClosedCurve`, `totalCurvature`) and `Theory/Curves/Fenchel.lean`: `‖T'‖ = κ‖γ'‖` for every
  regular curve, total curvature = tantrix length, the tantrix meets every great circle (Rolle),
  and `fenchel_of_sphereLemma` (**conditional** on the stated `SphereLemma`). Sanity: the circle has
  total curvature exactly `2π` (Fenchel is sharp); the unit circle's tantrix satisfies every
  hypothesis of `SphereLemma` with length `2π` (not vacuous, sharp). Paper proof of the sphere
  lemma written in `N-C3` (SL1–SL5); SL1 (angle ≤ arc length) is the barrier. `lake build`: no
  warnings. Axiom audit passed for 6177 declarations.
- **2026-12-02: `N-C3` SL1 (angle ≤ arc length).** Compiled `Theory/Curves/SphereAngle.lean`:
  `angle_le_integral_norm_deriv` for `C¹` curves on the unit sphere of a complete inner product
  space (local cos estimate, chord ≤ arc, partition with the angle triangle inequality, limit).
  Sanity: equality on great circles; the chord bound alone is too weak for antipodal points.
  `lake build`: no warnings. Axiom audit passed for 6198 declarations. Next: SL2–SL5.
- **2026-12-02: `N-C3` complete: Fenchel's theorem.** Compiled `Theory/Curves/FenchelTheorem.lean`:
  `sphereLemma` (simplified: no `p ≠ −q` step needed) and **`fenchel`**: in a complete real inner
  product space every closed regular `C²` curve has total curvature `≥ 2π`. Sanity: applies in
  `ℝ³` and `ℂ`; equality for the circle; the doubly traversed circle gives `4π`. `lake build`: no
  warnings. Axiom audit passed for 6207 declarations (`fenchel` uses only the standard axioms).
  No prior formal proof found in our searches. `G-C2`: Fenchel achieved, Fáry–Milnor open.
- **2026-12-02: independent review of the curves track.** A fresh read-only reviewer found no
  critical issues and no definition bugs; all headline statements (`curvature`, `torsion`,
  `frenet_serret`, `angle_le_integral_norm_deriv`, `sphereLemma`, `fenchel`) checked correct.
  Three stale-documentation findings fixed; notes recorded in `N-C3` (review section). Optional
  open item: an ellipse sanity check for `totalCurvature` at non-unit speed.
- **2026-12-17: computer-assisted review checks.** On a fresh clone with `autoImplicit = false`:
  `lake build` clean, axiom audit passed (6207 declarations), no forbidden tokens in the 15 new
  files, `review/Probes.lean` compiles with only its two exercise `sorry`s, and 11 break tests
  (wrong constants and signs in sanity values, `fenchel`, `frenet_serret`, SL1, Rupert) are all
  rejected by Lean. Report: `review/COMPUTER_CHECKS.md`. Human reading of definitions and
  statements still to do.

## 12. Implementation and workstation log

- 2026-12-02: full `lake build` about 1m44s wall time; executables about 1m04s (Apple silicon,
  Mathlib from cache).
