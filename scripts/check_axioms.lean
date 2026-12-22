import LeanTheory
import Lean.Util.CollectAxioms

/-! Audit all declarations owned by project modules, including definitions and generated
lemmas. The only allowed logical axioms are Lean's standard classical foundations.
This fails on sorryAx, native_decide trust, or any added project/model axiom. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    let owned := match env.getModuleIdxFor? name with
      | some idx => (`LeanTheory).isPrefixOf env.allImportedModuleNames[idx.toNat]!
      | none => false
    if owned then
      let axioms ← collectAxioms name
      for ax in axioms do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {name}"
      checked := checked + 1
  if checked == 0 then
    throwError "No project declarations found: audit did not run"
  logInfo m!"Axiom audit passed for {checked} LeanTheory declarations."

#print axioms LeanTheory.Certificates.BlockCertificate.sound
#print axioms LeanTheory.Certificates.local_fixedPoint
#print axioms LeanTheory.Stability.suydamForm_coercive
#print axioms LeanTheory.Stability.suydam_necessary
#print axioms LeanTheory.Stability.hardy_sharp
#print axioms LeanTheory.Stability.picone_certificate
#print axioms LeanTheory.Stability.suydam_from_picone
#print axioms LeanTheory.Certificates.QPoly.checkOn_sound
#print axioms LeanTheory.Certificates.QPoly.riccati_poly_certificate
#print axioms LeanTheory.Certificates.QPoly.example_beyond_constant
#print axioms LeanTheory.Theory.KAM.kam_sequence
#print axioms LeanTheory.Theory.KAM.norm_sub_interp_le
#print axioms LeanTheory.Theory.KAM.PQG.valid_of_nodesOK
#print axioms LeanTheory.Fields.lieBracket_gradient
#print axioms LeanTheory.Fields.lieBracket_gradient_of_contDiffAt
#print axioms LeanTheory.Fields.lieBracket_gradient_of_killing
#print axioms LeanTheory.Sanity.quasisymmetry_not_pde_symmetry
#print axioms LeanTheory.Sanity.qs_lieBracket_X_gradP
#print axioms LeanTheory.Sanity.qs_strain_term
#print axioms LeanTheory.Stability.riccati_le_initial
#print axioms LeanTheory.Stability.riccati_exp_decay
#print axioms LeanTheory.Stability.riccati_hyp_exp
#print axioms ConcLean.SubsetSum.subsetSum_correct
#print axioms LeanTheory.Example.energy_conserved
#print axioms LeanTheory.Example.not_oscillatorLaw_exp
#print axioms LeanTheory.Example.cos_energy
#print axioms LeanTheory.Example.free_velocity_const
#print axioms LeanTheory.Example.amplitude_bound
#print axioms LeanTheory.Example.initialStates_energy_le
#print axioms LeanTheory.Example.amplitude_cert
#print axioms LeanTheory.Fields.curl_fderiv_smul
#print axioms LeanTheory.Fields.invariantBarrier_forward
#print axioms LeanTheory.Fields.ODEGlobal.existsUnique_global
#print axioms LeanTheory.Certificates.EvalCert.ECert.sound
#print axioms LeanTheory.Certificates.KronProof.kernelFact_fixture
#print axioms LeanTheory.Rupert.isRupert_iff_vertices
#print axioms LeanTheory.Rupert.scaledRupert_iff_vertices
#print axioms LeanTheory.Rupert.passesThrough_convexHull_iff
#print axioms LeanTheory.Rupert.isRupert_empty
#print axioms LeanTheory.Rupert.not_isRupert_singleton
#print axioms LeanTheory.Rupert.not_isRupert_pair
#print axioms LeanTheory.Rupert.not_isRupertSet_closedBall
#print axioms LeanTheory.Rupert.passes_without_interior
#print axioms LeanTheory.Rupert.isRupert_of_scaledRupert
#print axioms LeanTheory.Rupert.norm_toEuclideanLin_of_mem_SO3
#print axioms LeanTheory.Curves.curvature_radicand_nonneg
#print axioms LeanTheory.Curves.curvature_nonneg
#print axioms LeanTheory.Curves.inner_deriv_deriv_eq_zero_of_unit_speed
#print axioms LeanTheory.Curves.curvature_eq_norm_of_unit_speed
#print axioms LeanTheory.Curves.curvature_line
#print axioms LeanTheory.Curves.isRegularCurve_line
#print axioms LeanTheory.Curves.arcLength_line
#print axioms LeanTheory.Curves.isRegularCurve_circle
#print axioms LeanTheory.Curves.curvature_circle
#print axioms LeanTheory.Curves.arcLength_circle
#print axioms LeanTheory.Curves.not_isRegularCurve_cusp
#print axioms LeanTheory.Curves.curvature_comp_affine
#print axioms LeanTheory.Curves.curvature_const_smul
#print axioms LeanTheory.Curves.cross_eq_crossProduct
#print axioms LeanTheory.Curves.norm_cross_sq
#print axioms LeanTheory.Curves.curvature_eq_norm_cross
#print axioms LeanTheory.Curves.cross_ne_zero_iff_curvature_pos
#print axioms LeanTheory.Curves.isRegularCurve_helix
#print axioms LeanTheory.Curves.curvature_helix
#print axioms LeanTheory.Curves.torsion_helix
#print axioms LeanTheory.Curves.curvature_helix_flat
#print axioms LeanTheory.Curves.torsion_helix_flat
#print axioms LeanTheory.Curves.torsion_helix_ne_zero
#print axioms LeanTheory.Curves.torsion_helix_neg
#print axioms LeanTheory.Curves.curvature_helix_neg
#print axioms LeanTheory.Curves.torsion_eq_zero_of_planar
#print axioms LeanTheory.Curves.frame_expansion
#print axioms LeanTheory.Curves.HasDerivAt.cross
#print axioms LeanTheory.Curves.frenet_orthonormal
#print axioms LeanTheory.Curves.hasDerivAt_tangent
#print axioms LeanTheory.Curves.hasDerivAt_normal
#print axioms LeanTheory.Curves.hasDerivAt_binormal
#print axioms LeanTheory.Curves.frenet_serret
#print axioms LeanTheory.Curves.normal_helix
#print axioms LeanTheory.Curves.binormal_helix
#print axioms LeanTheory.Curves.frenet_serret_helix
#print axioms LeanTheory.Curves.not_norm_normal_line
#print axioms LeanTheory.Curves.norm_deriv_unitTangent
#print axioms LeanTheory.Curves.totalCurvature_eq_tantrix_length
#print axioms LeanTheory.Curves.tantrix_meets_great_circle
#print axioms LeanTheory.Curves.tantrix_not_in_open_hemisphere
#print axioms LeanTheory.Curves.contDiff_unitTangent
#print axioms LeanTheory.Curves.fenchel_of_sphereLemma
#print axioms LeanTheory.Curves.isClosedCurve_circle
#print axioms LeanTheory.Curves.totalCurvature_circle
#print axioms LeanTheory.Curves.fenchel_sharp
#print axioms LeanTheory.Curves.sphereLemma_hypotheses_sharp
#print axioms LeanTheory.Curves.angle_le_one_add_mul_norm_sub
#print axioms LeanTheory.Curves.norm_sub_le_integral_norm_deriv
#print axioms LeanTheory.Curves.angle_le_sum_angle
#print axioms LeanTheory.Curves.angle_le_one_add_mul_integral
#print axioms LeanTheory.Curves.angle_le_integral_norm_deriv
#print axioms LeanTheory.Curves.angle_eq_length_greatCircle
#print axioms LeanTheory.Curves.chord_lt_angle_antipodal
#print axioms LeanTheory.Curves.angle_add_angle_eq_pi_of_inner_add
#print axioms LeanTheory.Curves.sphereLemma
#print axioms LeanTheory.Curves.fenchel
#print axioms LeanTheory.Curves.fenchel_E3
#print axioms LeanTheory.Curves.fenchel_complex
#print axioms LeanTheory.Curves.fenchel_circle
#print axioms LeanTheory.Curves.totalCurvature_circle_twice
