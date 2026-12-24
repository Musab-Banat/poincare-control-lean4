#!/usr/bin/env bash
# [CONTROL] Local & CI verification script for runs/poincare-control (Lean 4.36.0 — R47-s5s6-iss3-bridge-extinction-audit)
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$DIR"

echo "== [CONTROL] 1/4: Verifying MANIFEST.sha256 checksums =="
(cd "$DIR" && sha256sum -c MANIFEST.sha256)

echo "== [CONTROL] 1b/4: Python algebraic, simplicial, ODE & static audit (37 Lean libs) =="
python3 verify_algebra.py

echo "== [CONTROL] 2/4: Checking Lean 4.36.0 toolchain =="
if ! command -v lean >/dev/null 2>&1; then
  echo "ERROR: lean binary not found in PATH. Install elan / leanprover/lean4:v4.36.0." >&2
  exit 1
fi
lean --version

echo "== [CONTROL] 3/4: Building all 37 R44 Lean 4.36.0 libraries (including cross-import PoincareConnectedSumBridgeR27) =="
if command -v lake >/dev/null 2>&1; then
  lake build PoincareRicciBrick PoincareODEComparisonR4 PoincareS6FreeProductR5 PoincareA5PerfectR6 PoincareHamiltonReactionR7 PoincareNoZenoExtinctionR8 Poincare3DWeylPinchingR11 PoincarePerelmanSolitonConeR12 PoincareSurgeryNeckR13 PoincareReducedVolBridgeR14 PoincarePrimeExtinctionR15 PoincareKappaSolutionR16 PoincareCanonicalNbhdR17 PoincareGaussianDensityR18 PoincareScalarMinSurgeryR19 PoincareSurgeryParamsR20 PoincareExtinctionBoundsR21 PoincareConnectedSumR22 PoincareHamiltonIveyR23 PoincareShiEstimatesR24 PoincareHarnackLYHR25 PoincareLDistanceR26 PoincareConnectedSumBridgeR27 PoincareSurgeryBudgetBridgeR29 PoincareExtinctionS6BridgeR30 PoincarePinchingCanonicalBridgeR31 PoincareNoncollapsingCanonicalBridgeR32 PoincareMasterChainR33 PoincareRegularityHarnackBridgeR35 PoincareSurgeryExtinctionBridgeR36 PoincareGrandUnificationR37 PoincareFoundationWiringBridgeR38 PoincareModernDebatesBridgeR40 PoincareSurgeryCapTopologyBridgeR41 PoincareLensExclusionS3BridgeR42 PoincareLDistanceShrinkerBridgeR43 PoincareHamiltonIveyPinchingBridgeR44
else
  for f in PoincareRicciBrick PoincareODEComparisonR4 PoincareS6FreeProductR5 PoincareA5PerfectR6 PoincareHamiltonReactionR7 PoincareNoZenoExtinctionR8 Poincare3DWeylPinchingR11 PoincarePerelmanSolitonConeR12 PoincareSurgeryNeckR13 PoincareReducedVolBridgeR14 PoincarePrimeExtinctionR15 PoincareKappaSolutionR16 PoincareCanonicalNbhdR17 PoincareGaussianDensityR18 PoincareScalarMinSurgeryR19 PoincareSurgeryParamsR20 PoincareExtinctionBoundsR21 PoincareConnectedSumR22 PoincareHamiltonIveyR23 PoincareShiEstimatesR24 PoincareHarnackLYHR25 PoincareLDistanceR26 PoincareConnectedSumBridgeR27 PoincareSurgeryBudgetBridgeR29 PoincareExtinctionS6BridgeR30 PoincarePinchingCanonicalBridgeR31 PoincareNoncollapsingCanonicalBridgeR32 PoincareMasterChainR33 PoincareRegularityHarnackBridgeR35 PoincareSurgeryExtinctionBridgeR36 PoincareGrandUnificationR37 PoincareFoundationWiringBridgeR38 PoincareModernDebatesBridgeR40 PoincareSurgeryCapTopologyBridgeR41 PoincareLensExclusionS3BridgeR42 PoincareLDistanceShrinkerBridgeR43 PoincareHamiltonIveyPinchingBridgeR44; do
    LEAN_PATH="$DIR" lean -o "$f.olean" "$f.lean"
  done
fi

echo "== [CONTROL] 4/4: STRICT WHITELIST axiom hygiene audit ({propext, Classical.choice, Quot.sound} ONLY — 251/251 theorems) =="
TMP_AUDIT="$(mktemp /tmp/poincare_axiom_audit_XXXXXX.lean)"
trap 'rm -f "$TMP_AUDIT" "$DIR"/*.olean' EXIT

cat > "$TMP_AUDIT" << 'EOF'
import PoincareRicciBrick
import PoincareODEComparisonR4
import PoincareS6FreeProductR5
import PoincareA5PerfectR6
import PoincareHamiltonReactionR7
import PoincareNoZenoExtinctionR8
import Poincare3DWeylPinchingR11
import PoincarePerelmanSolitonConeR12
import PoincareSurgeryNeckR13
import PoincareReducedVolBridgeR14
import PoincarePrimeExtinctionR15
import PoincareKappaSolutionR16
import PoincareCanonicalNbhdR17
import PoincareGaussianDensityR18
import PoincareScalarMinSurgeryR19
import PoincareSurgeryParamsR20
import PoincareExtinctionBoundsR21
import PoincareConnectedSumR22
import PoincareHamiltonIveyR23
import PoincareShiEstimatesR24
import PoincareHarnackLYHR25
import PoincareLDistanceR26
import PoincareConnectedSumBridgeR27
import PoincareSurgeryBudgetBridgeR29
import PoincareExtinctionS6BridgeR30
import PoincarePinchingCanonicalBridgeR31
import PoincareNoncollapsingCanonicalBridgeR32
import PoincareMasterChainR33
import PoincareRegularityHarnackBridgeR35
import PoincareSurgeryExtinctionBridgeR36
import PoincareGrandUnificationR37
import PoincareFoundationWiringBridgeR38
import PoincareModernDebatesBridgeR40
import PoincareSurgeryCapTopologyBridgeR41
import PoincareLensExclusionS3BridgeR42
import PoincareLDistanceShrinkerBridgeR43
import PoincareHamiltonIveyPinchingBridgeR44
#print axioms PoincareControl.int_sq_nonneg
#print axioms PoincareControl.int_sq_eq_zero_iff
#print axioms PoincareControl.ric_traceless_identity
#print axioms PoincareControl.ric_norm_sq_ge_third_R_sq
#print axioms PoincareControl.ric_equality_iff_einstein
#print axioms PoincareControl.d1_comp_d2
#print axioms PoincareControl.d2_comp_d3
#print axioms PoincareControl.im_d1_iff_aug_zero
#print axioms PoincareControl.h1_trivial
#print axioms PoincareControl.h2_trivial
#print axioms PoincareControl.fundamentalCycle3_is_cycle
#print axioms PoincareControl.ker_d3_iff_multiple_of_fundamental
#print axioms PoincareControlR4.hamilton_step_monotone
#print axioms PoincareControlR4.hamilton_lower_bound_preserved
#print axioms PoincareControlR4.hamilton_discrete_comparison
#print axioms PoincareControlR4.hamilton_unit_step_unbounded
#print axioms PoincareControlR5.trivial_of_retraction_from_trivial
#print axioms PoincareControlR5.ZGroup_not_trivial
#print axioms PoincareControlR5.no_retraction_Z_from_trivial
#print axioms PoincareControlR5.ZModGroup_not_trivial
#print axioms PoincareControlR5.no_retraction_ZMod_from_trivial
#print axioms PoincareControlR5.poincareHomologySphere_separates_H1_from_pi1
#print axioms PoincareControlR5.poincare_s6_summand_collapse
#print axioms PoincareControlR6.u1_inv_right
#print axioms PoincareControlR6.v1_inv_right
#print axioms PoincareControlR6.s5_is_commutator
#print axioms PoincareControlR6.u2_inv_right
#print axioms PoincareControlR6.v2_inv_right
#print axioms PoincareControlR6.t5_is_commutator
#print axioms PoincareControlR6.s5_ne_id5
#print axioms PoincareControlR6.t5_ne_id5
#print axioms PoincareControlR6.hom_kills_commutator
#print axioms PoincareControlR6.hom_kills_s5
#print axioms PoincareControlR6.hom_kills_t5
#print axioms PoincareControlR6.hom_kills_A5_generated
#print axioms PoincareControlR6.A5_nontrivial_and_perfect
#print axioms PoincareControlR7.nonneg_curvature_cone_inward
#print axioms PoincareControlR7.ricci_nonneg_ordered_inward
#print axioms PoincareControlR7.gap_mu_nu_identity
#print axioms PoincareControlR7.gap_lam_nu_identity
#print axioms PoincareControlR7.scalar_reaction_bridge_identity
#print axioms PoincareControlR7.scalar_reaction_lower_bound
#print axioms PoincareControlR8.volume_drop_with_growth_induction
#print axioms PoincareControlR8.no_zeno_with_inter_surgery_growth
#print axioms PoincareControlR8.colding_minicozzi_width_decay
#print axioms PoincareControlR8.colding_minicozzi_finite_extinction
#print axioms PoincareControlR8.colding_minicozzi_extinction_by_bound
#print axioms PoincareControlR11.sum_ric_eq_scal
#print axioms PoincareControlR11.two_lam_from_ric
#print axioms PoincareControlR11.two_mu_from_ric
#print axioms PoincareControlR11.two_nu_from_ric
#print axioms PoincareControlR11.two_lam_from_ric_only
#print axioms PoincareControlR11.two_mu_from_ric_only
#print axioms PoincareControlR11.two_nu_from_ric_only
#print axioms PoincareControlR11.einstein_3d_iff_const_sectional
#print axioms PoincareControlR11.ric_sum_of_squares_from_sectional
#print axioms PoincareControlR11.pinching_scalar_lower_bound
#print axioms PoincareControlR11.pinching_ratio_improves_on_growth
#print axioms PoincareControlR11.pinching_ratio_improves_on_growth_nonneg
#print axioms PoincareControlR12.fIntegrand_nonneg
#print axioms PoincareControlR12.fIntegrand_eq_zero_iff_steady_soliton
#print axioms PoincareControlR12.wIntegrand_nonneg
#print axioms PoincareControlR12.wIntegrand_eq_zero_iff_shrinking_soliton
#print axioms PoincareControlR12.nonneg_curvature_cone_convex
#print axioms PoincareControlR12.ricci_nonneg_cone_convex
#print axioms PoincareControlR12.pinching_cone_convex
#print axioms PoincareControlR12.einstein_3d_preserved_under_scaling
#print axioms PoincareControlR13.sep_preserves_simply_connected
#print axioms PoincareControlR13.handle_decreases_handles
#print axioms PoincareControlR13.applyOp_preserves_badPi1
#print axioms PoincareControlR13.applyOps_preserves_simply_connected
#print axioms PoincareControlR13.applyOps_preserves_zero_handles
#print axioms PoincareControlR13.neckVolRemoved_pos
#print axioms PoincareControlR13.neckVolRemoved_mono_length
#print axioms PoincareControlR13.cap_glue_preserves_pinching
#print axioms PoincareControlR13.surgery_count_bound_from_neck
#print axioms PoincareControlR14.reduced_vol_antitone
#print axioms PoincareControlR14.reduced_vol_antitone_le
#print axioms PoincareControlR14.reduced_vol_surgery_avoidance
#print axioms PoincareControlR14.reduced_vol_eps_surgery_bound
#print axioms PoincareControlR14.reduced_vol_finite_budget_noncollapsing
#print axioms PoincareControlR14.kappa_noncollapsing_from_reduced_vol
#print axioms PoincareControlR14.dag_chain_sound
#print axioms PoincareControlR14.allStagesVerified_iff
#print axioms PoincareControlR14.missing_s2_blocks_dag
#print axioms PoincareControlR14.missing_s4_blocks_dag
#print axioms PoincareControlR15.prime_simply_connected_is_S3
#print axioms PoincareControlR15.all_simply_connected_all_S3
#print axioms PoincareControlR15.handle_blocks_simply_connected
#print axioms PoincareControlR15.nontrivial_quotient_blocks_simply_connected
#print axioms PoincareControlR15.append_simply_connected
#print axioms PoincareControlR15.forced_width_decay
#print axioms PoincareControlR15.forced_width_finite_extinction
#print axioms PoincareControlR15.forced_width_strict_drop
#print axioms PoincareControlR16.sphere_is_einstein_ratio
#print axioms PoincareControlR16.cylinder_scal
#print axioms PoincareControlR16.cylinder_ricNormSq_ratio
#print axioms PoincareControlR16.cylinder_strictly_non_einstein
#print axioms PoincareControlR16.rotSym_ric_equal_radial
#print axioms PoincareControlR16.rotSym_nonneg_curvature_gives_nonneg_ric
#print axioms PoincareControlR16.rotSym_tip_isotropic_iff_sphere
#print axioms PoincareControlR16.rotSym_traceless_gap
#print axioms PoincareControlR17.inv_sqrt_grad_upper_bound
#print axioms PoincareControlR17.inv_sqrt_grad_lower_bound
#print axioms PoincareControlR17.inv_sqrt_two_sided_harnack
#print axioms PoincareControlR17.inv_sqrt_from_lipschitz
#print axioms PoincareControlR17.time_derivative_comparison
#print axioms PoincareControlR17.neck_radius_scale_invariant
#print axioms PoincareControlR17.grad_bound_scale_invariant
#print axioms PoincareControlR17.dt_bound_scale_invariant
#print axioms PoincareControlR18.w_integrand_scale_invariant
#print axioms PoincareControlR18.mu_monotone_nondecreasing
#print axioms PoincareControlR18.mu_monotone_le
#print axioms PoincareControlR18.volume_ratio_two_sided_bracket
#print axioms PoincareControlR18.volume_ratio_kappa_le_omega
#print axioms PoincareControlR18.bishop_gromov_ratio_antitone
#print axioms PoincareControlR18.kappa_lower_bound_preserved_by_mu
#print axioms PoincareControlR18.noncollapsing_3d_scale_invariant
#print axioms PoincareControlR19.surgeryMin_ge_rmin
#print axioms PoincareControlR19.surgeryMin_nonneg_of_nonneg
#print axioms PoincareControlR19.rmin_ricci_lower_step
#print axioms PoincareControlR19.rmin_chain_monotone
#print axioms PoincareControlR19.vol_drop_across_surgery
#print axioms PoincareControlR19.vol_upper_bound_preserved_by_surgery
#print axioms PoincareControlR19.normalized_vol_antitone
#print axioms PoincareControlR19.normalized_vol_surgery_strict_drop
#print axioms PoincareControlR20.param_hierarchy_trans
#print axioms PoincareControlR20.cutoff_scale_order
#print axioms PoincareControlR20.cube_mono_nonneg
#print axioms PoincareControlR20.neck_vol_floor_pos
#print axioms PoincareControlR20.neck_vol_drop_ge_floor
#print axioms PoincareControlR20.piecewise_floor_preserved
#print axioms PoincareControlR20.surgery_total_drop_ge_linear
#print axioms PoincareControlR20.finite_surgery_count_bound
#print axioms PoincareControlR21.rate_dominates_step
#print axioms PoincareControlR21.double_rate_strict_gap
#print axioms PoincareControlR21.extinction_barrier_comparison
#print axioms PoincareControlR21.sharper_rate_earlier_extinction
#print axioms PoincareControlR21.pow4_mono_nonneg
#print axioms PoincareControlR21.double_base_pow4_eq_sixteen
#print axioms PoincareControlR21.double_rate_sixteen_bound
#print axioms PoincareControlR21.sweepout_pos_requires_nontrivial_pi3
#print axioms PoincareControlR22.s3Unit_pi1Trivial
#print axioms PoincareControlR22.allOnes_append
#print axioms PoincareControlR22.connSum_pi1Trivial_iff
#print axioms PoincareControlR22.connSum_s3_preserves
#print axioms PoincareControlR22.addHandle_breaks_pi1Trivial
#print axioms PoincareControlR22.nontrivial_quotient_breaks_pi1Trivial
#print axioms PoincareControlR22.totalSummands_connSum
#print axioms PoincareControlR22.pi1Trivial_collapse_to_s3
#print axioms PoincareControlR23.scalar_ge_six_nu
#print axioms PoincareControlR23.pinching_forces_scalar_pos
#print axioms PoincareControlR23.pinching_ratio_improves
#print axioms PoincareControlR23.pinching_blowup_vanishing
#print axioms PoincareControlR23.pinching_preserves_under_nonneg_cap
#print axioms PoincareControlR23.reaction_lowest_eigenvalue_nonneg_when_sum_nonneg
#print axioms PoincareControlR23.three_dim_pinching_implies_lambda_pos
#print axioms PoincareControlR23.pinching_convex_secant_bound
#print axioms PoincareControlR24.shi_aux_nonneg
#print axioms PoincareControlR24.shi_aux_controls_gradient
#print axioms PoincareControlR24.shi_damping_coeff_nonpos
#print axioms PoincareControlR24.shi_damping_term_nonpos
#print axioms PoincareControlR24.shi_heat_rhs_bound
#print axioms PoincareControlR24.shi_local_scale_mono
#print axioms PoincareControlR24.shi_earlier_time_control
#print axioms PoincareControlR24.shi_higher_order_scaling_step
#print axioms PoincareControlR25.harnack_ancient_zero_vec
#print axioms PoincareControlR25.harnack_finite_time_lower
#print axioms PoincareControlR25.harnack_monotone_in_ric
#print axioms PoincareControlR25.harnack_discrete_scalar_nondecreasing
#print axioms PoincareControlR25.perelman_gaussian_v_zero
#print axioms PoincareControlR25.perelman_box_star_v_nonpos
#print axioms PoincareControlR25.perelman_v_nonpos_implies_bracket_nonpos
#print axioms PoincareControlR25.perelman_harnack_f_upper
#print axioms PoincareControlR26.lbar_min_deriv_bound
#print axioms PoincareControlR26.lbar_linear_growth_step
#print axioms PoincareControlR26.lmin_3d_bound_from_lbar
#print axioms PoincareControlR26.l_length_nonneg_of_nonneg_R
#print axioms PoincareControlR26.l_length_monotone_in_R
#print axioms PoincareControlR26.lbar_euclidean_equality
#print axioms PoincareControlR26.lbar_shrinking_s3_equality
#print axioms PoincareControlR26.jacobian_weighted_antitone
#print axioms PoincareControlR27.free_product_retraction_kills_factors
#print axioms PoincareControlR27.no_s2xs1_factor_when_pi1_trivial
#print axioms PoincareControlR27.no_lens_factor_when_pi1_trivial
#print axioms PoincareControlR27.noncircular_s6_collapse
#print axioms PoincareControlR29.neck_floor_bounds_surgery_count
#print axioms PoincareControlR29.surgery_count_bounds_error_budget
#print axioms PoincareControlR29.s4_to_s2_reduced_vol_envelope
#print axioms PoincareControlR29.s4_to_s2_noncollapsing_preserved
#print axioms PoincareControlR30.extinction_implies_pi3_nontrivial_and_finite_bound
#print axioms PoincareControlR30.extinct_simply_connected_kills_handles_and_lenses
#print axioms PoincareControlR30.s5_to_s6_poincare_endgame_collapse
#print axioms PoincareControlR30.colding_minicozzi_4pi_preserves_s6_collapse
#print axioms PoincareControlR31.pinching_forces_rotSym_pos_scalar_and_nonneg_ric
#print axioms PoincareControlR31.blowup_pinching_implies_scaled_grad_and_dt_bounds
#print axioms PoincareControlR31.pinched_cylinder_neck_strictly_non_einstein_and_harnack
#print axioms PoincareControlR31.s1_to_s3_canonical_nbhd_pinching_bridge
#print axioms PoincareControlR32.scaled_noncollapsing_preserves_neck_and_grad
#print axioms PoincareControlR32.mu_monotone_kappa_and_two_sided_harnack
#print axioms PoincareControlR32.lmin_jacobian_and_scaled_dt_bound
#print axioms PoincareControlR32.s2_to_s3_noncollapsing_canonical_bridge
#print axioms PoincareControlR33.master_s1_s2_s3_blowup_control
#print axioms PoincareControlR33.master_s4_s2_s3_surgery_preserves_canonical_scale
#print axioms PoincareControlR33.master_s1_s3_s5_s6_pinching_to_endgame
#print axioms PoincareControlR33.master_poincare_glassbox_spine_s1_to_s6
#print axioms PoincareControlR35.reaction_weyl_traceless_bridge
#print axioms PoincareControlR35.nonneg_cone_harnack_improves_pinching
#print axioms PoincareControlR35.shi_damped_heat_controls_gradient_and_scalar_reaction
#print axioms PoincareControlR35.s1_s3_regularity_harnack_engine
#print axioms PoincareControlR36.neck_surgery_strict_vol_drop_and_bound
#print axioms PoincareControlR36.surgery_preserves_pinching_scalar_and_width_extinction
#print axioms PoincareControlR36.width_strict_drop_and_sharper_extinction_barrier
#print axioms PoincareControlR36.s4_to_s5_surgery_extinction_engine
#print axioms PoincareControlR37.regularity_blowup_unification
#print axioms PoincareControlR37.surgery_canonical_extinction_unification
#print axioms PoincareControlR37.regularity_surgery_extinction_chain
#print axioms PoincareControlR37.grand_poincare_glassbox_unification_s1_to_s6
#print axioms PoincareControlR38.ricci_ode_soliton_foundation_bridge
#print axioms PoincareControlR38.homology_sphere_vs_simply_connected_guard
#print axioms PoincareControlR38.no_zeno_and_pinching_cone_convexity_bridge
#print axioms PoincareControlR38.complete_noncircular_poincare_glassbox_apex
#print axioms PoincareControlR40.cm_vs_perelman_extinction_gap
#print axioms PoincareControlR40.zhang_uniform_noncollapsing_dominates_budget
#print axioms PoincareControlR40.singular_flow_envelope_stability
#print axioms PoincareControlR40.modern_debates_unified_with_r38_apex
#print axioms PoincareControlR40.sym3_to_sym3R12_ric_sq_and_fIntegrand
#print axioms PoincareControlR41.neck_cap_euler_and_pinching_stability
#print axioms PoincareControlR41.handle_cut_and_simply_connected_preservation
#print axioms PoincareControlR41.neck_vs_cap_scale_invariant_harnack_guard
#print axioms PoincareControlR41.surgery_cap_topology_unified_with_r40_apex
#print axioms PoincareControlR42.lens_and_handle_factors_excluded_from_simply_connected_sum
#print axioms PoincareControlR42.finite_extinction_and_prime_s3_collapse
#print axioms PoincareControlR42.spherical_quotient_order_one_forces_s3
#print axioms PoincareControlR42.lens_exclusion_unified_with_r41_apex
#print axioms PoincareControlR43.lbar_min_and_reduced_vol_noncollapsing_bridge
#print axioms PoincareControlR43.shrinker_vs_steady_soliton_asymptotic_separation
#print axioms PoincareControlR43.shrinking_s3_vs_bryant_volume_ratio_guard
#print axioms PoincareControlR43.ldistance_shrinker_unified_with_r42_apex
#print axioms PoincareControlR44.weyl_vanishing_and_hamilton_ivey_pinching_bridge
#print axioms PoincareControlR44.ancient_blowup_nonneg_curvature_from_pinching
#print axioms PoincareControlR44.pinching_ratio_scaling_suppression_guard
#print axioms PoincareControlR44.hamilton_ivey_pinching_unified_with_r43_apex
#print axioms PoincareControlR44.lbar_and_coupled_reduced_vol_noncollapsing
#print axioms PoincareControlR44.surgery_floor_bounds_count_and_extinction
#print axioms PoincareControlR44.natMul_eq_int_mul
#print axioms PoincareControlR44.surgery_nat_drop_implies_count_cap
#print axioms PoincareControlR44.diagSym3_bridges_R11_R16_and_RicciBrick
#print axioms PoincareControlR44.r22_isS3_iff_r15_all_isS3
#print axioms PoincareControlR44.neck_budget_extinction_implies_connSum_s3
#print axioms PoincareControlR44.r22_isS3_iff_r27_allSummandsAreS3
EOF

if command -v lake >/dev/null 2>&1; then
  AXIOM_OUT="$(lake env lean "$TMP_AUDIT" 2>&1)"
else
  AXIOM_OUT="$(LEAN_PATH="$DIR" lean "$TMP_AUDIT" 2>&1)"
fi
echo "$AXIOM_OUT"

python3 - "$AXIOM_OUT" "$TMP_AUDIT" << 'PYEOF'
import re, sys
out, audit_file = sys.argv[1], sys.argv[2]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
expected = sum(1 for ln in open(audit_file, encoding="utf-8") if ln.startswith("#print axioms "))

bad = []
for line in out.splitlines():
    if any(tok in line for tok in ("_native.", "Lean.reduceBool", "Lean.ofReduceBool", "sorryAx", "trustCompiler")):
        bad.append(f"Forbidden token in line: {line}")

checked = 0
for m in re.finditer(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", out, re.S):
    thm, ax_raw = m.group(1), m.group(2).strip()
    axs = {a.strip() for a in ax_raw.split(",") if a.strip()}
    extra = axs - ALLOWED
    if extra:
        bad.append(f"{thm}: non-standard axioms {sorted(extra)}")
    checked += 1

checked += len(re.findall(r"does not depend on any axioms", out))

if bad:
    print("FAIL: STRICT AXIOM WHITELIST VIOLATION:", file=sys.stderr)
    for b in bad:
        print("  -", b, file=sys.stderr)
    sys.exit(1)

if checked != expected:
    print(f"FAIL: Expected {expected} axiom-checked theorems, got {checked}", file=sys.stderr)
    sys.exit(1)

print(f"STRICT WHITELIST PASS: {checked}/{expected} theorems strictly within {sorted(ALLOWED)}")
PYEOF

echo "== [CONTROL] PASS: All 37 Poincare Control Lean 4.36.0 bricks (R47-s5s6-iss3-bridge-extinction-audit, 251/251 theorems) verified cleanly =="
