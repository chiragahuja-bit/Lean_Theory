# Kernel/

The domain model. A kernel file defines the objects of the domain and states each law as a
**typeclass** (a hypothesis that an object satisfies), never as an `axiom`. Theorems take the law
as an instance argument, so they hold for every object satisfying it.

- [`Example.lean`](Example.lean): the one-dimensional harmonic oscillator. `OscParams` (mass,
  stiffness), `energy`, the law `OscillatorLaw p x v` (`x' = v`, `m v' = -k x`),
  `energy_conserved`, `potential_le_energy`.
- [`Rupert.lean`](Rupert.lean): the Rupert property (`notes/rupert/N-R1-definition.md`).
  `PassesThrough`, `IsRupertSet`, `IsRupert` (same statement as the Noperthedron project and
  Formal Conjectures, `isRupert_iff_reference`), `ScaledRupert` (Nieuwland lower bounds), and the
  vertex reductions `isRupert_iff_vertices`, `scaledRupert_iff_vertices`. Definitions only, no
  laws.
- [`Curves.lean`](Curves.lean): curves in a real inner product space
  (`notes/curves/N-C1-foundations.md`). `IsRegularCurve`, `speed`, `unitTangent`, `arcLength`,
  dimension-free `curvature`; `curvature_eq_norm_of_unit_speed`. Definitions only, no laws.
- [`SpaceCurves.lean`](SpaceCurves.lean): curves in `ℝ³` (`notes/curves/N-C2-frenet.md`).
  `vec3`, `cross` (equal to Mathlib's `crossProduct`), Lagrange's identity `norm_cross_sq`,
  `curvature_eq_norm_cross`, and `torsion`.
- [`ClosedCurves.lean`](ClosedCurves.lean): `IsClosedCurve γ L` (period `L > 0`) and
  `totalCurvature γ a b = ∫ κ ‖γ'‖` (`notes/curves/N-C3-fenchel.md`).

Keep the kernel small, state in each module docstring that it is a kernel file, and give every
law its sanity triad in `Sanity/`. See `notes/domain-libraries.md`.
