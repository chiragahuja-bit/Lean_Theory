# Sanity/

Checks that kernel definitions and laws mean what they should: for every law a **degenerate
case**, a **concrete instance** (the law is satisfiable, so theorems about it are not vacuous) and
a **counterexample** (the law excludes something).

- [`Example.lean`](Example.lean): for `Kernel/Example`, the free particle
  (`free_velocity_const`), the instance `cos`/`-sin` (`instOscillatorLawCos`, `cos_energy`) and
  the non-instance `exp` (`exp_energy_not_conserved`, `not_oscillatorLaw_exp`).
- [`QuasisymmetryNotSymmetry.lean`](QuasisymmetryNotSymmetry.lean): a local counterexample showing
  that a symmetry of a scalar field need not be a symmetry of the vector-field equations built
  from it (uses `Theory/Fields/LieGradient`).
- [`Rupert.lean`](Rupert.lean): for `Kernel/Rupert`, the vacuous empty case (`isRupert_empty`),
  points and segments are not Rupert (`not_isRupert_singleton`, `not_isRupert_pair`), the closed
  ball is not Rupert (`not_isRupertSet_closedBall`), the interior clause matters
  (`passes_without_interior`), and scaled passages imply Rupert (`isRupert_of_scaledRupert`). The
  polyhedral instance (cube) comes with `N-R5`.
- [`Curves.lean`](Curves.lean): for `Kernel/Curves`, lines have curvature `0`, the arc-length circle
  of radius `r` has curvature `1 / r` and length `2πr`, the cusp is not regular, and curvature is
  invariant under affine reparametrization and scales like inverse length.
- [`SpaceCurves.lean`](SpaceCurves.lean): for `Kernel/SpaceCurves`, the helix has curvature
  `a / (a² + b²)` and torsion `b / (a² + b²)`; with zero pitch it is a circle (curvature `1 / a`,
  torsion `0`); plane curves have torsion `0`; mirror images flip the sign of torsion.
- [`Frenet.lean`](Frenet.lean): for `Theory/Curves/Frenet`, the unit-speed helix satisfies every
  hypothesis of `frenet_serret` with `κ = a`, `τ = b`; its normal points at the axis; on a line
  the normal is `0`, so the hypothesis `κ > 0` is necessary.
- [`Fenchel.lean`](Fenchel.lean): the circle is closed with total curvature exactly `2π`
  (Fenchel is sharp), and the unit circle's tantrix satisfies every hypothesis of `SphereLemma`
  with length `2π` (the sphere lemma is not vacuous and is sharp).
- [`SphereAngle.lean`](SphereAngle.lean): on a great circle the angle equals the arc length (SL1
  is sharp); antipodal points have chord `2 < π = angle` (the chord bound alone is too weak).
- [`FenchelTheorem.lean`](FenchelTheorem.lean): `fenchel` applies in `ℝ³` and `ℂ`; agrees with the
  circle's exact value `2π`; the circle traversed twice has total curvature `4π`.
