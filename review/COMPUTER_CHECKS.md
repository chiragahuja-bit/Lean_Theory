# Computer-assisted checks: results

Date: 2026-12-17. Commit checked: `8b1205a` (branch `audit/startup`), Lean `v4.36.0`, Mathlib
through TauCeti `v4.36.0`, on a fresh clone with the Mathlib cache.

These are the checks a computer can do on its own (phases 0, 1, 3 and 5 of the review plan). The
human checks, reading each definition and main statement against the textbook (phases 2, 4 and 6),
are still to do.

## Summary

| # | Check | Result |
| --- | --- | --- |
| 1 | `lake build` (with `autoImplicit = false`) | **pass**: 6606 jobs, 0 errors, 0 warnings |
| 2 | Axiom audit of the whole library (`scripts/check_axioms.lean`) | **pass**: 6207 declarations, only `propext`, `Classical.choice`, `Quot.sound` |
| 3 | Every module under `LeanTheory/` is imported by `LeanTheory.lean`, so audited | **pass**: none missing |
| 4 | Forbidden tokens in our 15 new Lean files | **pass**: no `sorry`, `admit`, `axiom`, `decide`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque` |
| 5 | Line length ≤ 100 characters in our files | **pass** |
| 6 | `kernel_fact` audit (`scripts/audit_kernel_fact.py`) | **not applicable**: our files use no certificate tactics |
| 7 | `review/Probes.lean` compiles | **pass**: only the two intended `sorry` warnings (the exercises, lines 102 and 105) |
| 8 | Break tests: 11 wrong statements | **pass**: Lean rejects all 11 |

## Details

### 2. Axiom audit

The audit walks every declaration whose module is under `LeanTheory`, not only the listed ones,
and fails on any axiom other than the three standard ones (so on `sorryAx` and on any added
axiom). Headline results, as printed:

- `fenchel`, `sphereLemma`, `angle_le_integral_norm_deriv`: `[propext, Classical.choice, Quot.sound]`
- `frenet_serret`, `curvature_helix`, `torsion_helix`, `curvature_circle`: the same.

### 4. Files scanned

Our new files (relative to the initial template commit):
`Kernel/{Curves, SpaceCurves, ClosedCurves, Rupert}`, `Sanity/{Curves, SpaceCurves, Frenet,
Fenchel, FenchelTheorem, SphereAngle, Rupert}`, `Theory/Curves/{Frenet, Fenchel,
FenchelTheorem, SphereAngle}`: 2181 lines. Template files (certificates, task server) were not
scanned line by line: they mention these words in their checker code and comments. The axiom audit
(check 2) covers them.

### 8. Break tests

Script: [`break_tests.py`](break_tests.py). For each test it copies one source file, changes one
expected value or sign in one theorem statement, and compiles the copy. A test passes when the
copy fails with its first error inside the changed theorem. As a control, the unchanged copy of
each file compiles, so every failure is caused by the change.

| Test | Theorem | Wrong claim | Lean's first error |
| --- | --- | --- | --- |
| M1 | `curvature_circle` | circle of radius r has curvature 2/r | unsolved goals |
| M2 | `arcLength_circle` | circle has length πr | unsolved goals |
| M3 | `curvature_helix` | helix curvature b/(a²+b²) (κ and τ swapped) | unsolved goals |
| M4 | `torsion_helix` | helix torsion with the opposite sign | `ring` failed |
| M5 | `totalCurvature_circle` | circle has total curvature 4π | unsolved goals |
| M6 | `fenchel` | 3π instead of 2π | type mismatch |
| M7 | `frenet_serret` | B′ = +τN | type mismatch |
| M8 | `frenet_serret` | T′ = κB | type mismatch |
| M9 | `not_isRupert_singleton` | a single point is Rupert | tactic failed |
| M10 | `angle_le_integral_norm_deriv` | angle ≤ half the arc length | `linarith` failed |
| M11 | `curvature_eq_norm_of_unit_speed` | unit-speed curvature is 2‖γ″‖ | unsolved goals |

What this shows: the sanity values and the headline statements are not vacuous. Lean rejects
nearby wrong versions, so the proofs depend on the exact constants and signs.

What it does not show: a rejected proof does not by itself prove the wrong claim false. For
M1–M5, M9 and M11 the wrong claim contradicts a proved theorem, so it is false. For M6 the
probe `fenchel_with_three_pi_is_false` in `Probes.lean` proves the 3π version false.

## Not covered by computer checks

- Whether each definition matches the textbook meaning (phase 2): human reading.
- Whether the main theorem statements are the textbook ones (phase 4): human reading.
- Known modelling choices, recorded in the notes: junk values of `deriv`, `/`, `√`
  (for example, a constant curve has curvature 0); the empty set and flat sets count as Rupert
  (`F-R1`); `ScaledRupert` is only meaningful for scale ≥ 1 (`F-R2`).
- Open optional item from the earlier review: an ellipse sanity check of `totalCurvature` at
  non-unit speed.

## Reproduce

```bash
scripts/setup.sh --check-axioms
lake env lean review/Probes.lean
python3 -I review/break_tests.py /tmp/break-tests
```
