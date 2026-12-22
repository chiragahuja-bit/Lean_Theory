# N-R3: Exact rational rotations

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-R3` |
| Title | Rotation matrices from rational quaternions |
| Kind | definition / certificate |
| Addresses | `Q-R3` |
| Depends on | none |
| Dependency requirement | none |
| Produces | `LeanTheory/Certificates/RationalRotation.lean` |
| Difficulty | routine |
| Status | stated / lean-ready |
| Implementation status | not started |
| Implementation evidence | none |
| Lean evidence | none |
| Audit evidence | not audited |
| Last updated | 2026-12-02: created at seeding |

## Purpose and scope

Passages need rotations, but `cos` and `sin` of arbitrary angles are not exact. Use rotations with
rational entries instead.

## Theory development

For a nonzero rational quaternion `q = (a, b, c, d)` with `n = a² + b² + c² + d²`:

```
R(q) = (1/n) · | a²+b²−c²−d²   2(bc − ad)     2(bd + ac)   |
               | 2(bc + ad)    a²−b²+c²−d²    2(cd − ab)   |
               | 2(bd − ac)    2(cd + ab)     a²−b²−c²+d²  |
```

`R(q)` is a rotation (in SO(3)) with rational entries. Rational quaternions are dense among all
quaternions, so these rotations are dense in SO(3). Any floating-point rotation found by search can
be rounded to a nearby exact one.

Two ways to use this in Lean:

1. Prove once that `R(q) ∈ SO(3)` for every nonzero `q` (ring identities).
2. Or check each concrete matrix directly: `Rᵀ R = I` and `det R = 1` by exact arithmetic. This
   needs no quaternion theory.

Do (1): it is routine and gives a reusable lemma. Keep (2) as a sanity cross-check.

## Claims and evidence

- Sourced fact (standard): the formula above is the rotation of `q`. Planned: compiled
  `quatRot_mem_SO3`.
- Sanity: `q = (1, 0, 0, 0)` gives the identity; `q = (1, 1, 0, 0)` gives the rotation by 90°
  about the `x`-axis. Rejected fixture: the matrix without the `1/n` factor is not orthogonal.

## Difficulty, barriers and readiness

Lean-ready, independent of `N-R1`. It can be done in parallel.

## Outputs and next dependencies

Unblocks `N-R5`.
