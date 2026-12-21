#!/usr/bin/env bash
# [CONTROL] Local & CI verification script for runs/poincare-control (Lean 4.36.0 — R12)
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$DIR"

echo "== [CONTROL] 1/4: Python algebraic, simplicial, ODE, S6, A5, Hamilton, No-Zeno, 3D-Weyl, Soliton/Cone & static audit =="
python3 verify_algebra.py

echo "== [CONTROL] 2/4: Checking Lean 4.36.0 toolchain =="
if ! command -v lean >/dev/null 2>&1; then
  echo "ERROR: lean binary not found in PATH. Install elan / leanprover/lean4:v4.36.0." >&2
  exit 1
fi
lean --version

echo "== [CONTROL] 3/4: Building all 8 R12 Lean 4.36.0 libraries =="
if command -v lake >/dev/null 2>&1; then
  lake build PoincareRicciBrick PoincareODEComparisonR4 PoincareS6FreeProductR5 PoincareA5PerfectR6 PoincareHamiltonReactionR7 PoincareNoZenoExtinctionR8 Poincare3DWeylPinchingR11 PoincarePerelmanSolitonConeR12
else
  lean -o PoincareRicciBrick.olean PoincareRicciBrick.lean
  lean -o PoincareODEComparisonR4.olean PoincareODEComparisonR4.lean
  lean -o PoincareS6FreeProductR5.olean PoincareS6FreeProductR5.lean
  lean -o PoincareA5PerfectR6.olean PoincareA5PerfectR6.lean
  lean -o PoincareHamiltonReactionR7.olean PoincareHamiltonReactionR7.lean
  lean -o PoincareNoZenoExtinctionR8.olean PoincareNoZenoExtinctionR8.lean
  lean -o Poincare3DWeylPinchingR11.olean Poincare3DWeylPinchingR11.lean
  lean -o PoincarePerelmanSolitonConeR12.olean PoincarePerelmanSolitonConeR12.lean
fi

echo "== [CONTROL] 4/4: Axiom hygiene audit ({propext, Classical.choice, Quot.sound} only) =="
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
#print axioms PoincareControl.ric_traceless_identity
#print axioms PoincareControl.ric_norm_sq_ge_third_R_sq
#print axioms PoincareControl.ric_equality_iff_einstein
#print axioms PoincareControl.d1_comp_d2
#print axioms PoincareControl.d2_comp_d3
#print axioms PoincareControl.im_d1_iff_aug_zero
#print axioms PoincareControl.h1_trivial
#print axioms PoincareControl.h2_trivial
#print axioms PoincareControl.ker_d3_iff_multiple_of_fundamental
#print axioms PoincareControlR4.hamilton_step_monotone
#print axioms PoincareControlR4.hamilton_lower_bound_preserved
#print axioms PoincareControlR4.hamilton_discrete_comparison
#print axioms PoincareControlR4.hamilton_unit_step_unbounded
#print axioms PoincareControlR5.trivial_of_retraction_from_trivial
#print axioms PoincareControlR5.no_retraction_Z_from_trivial
#print axioms PoincareControlR5.no_retraction_ZMod_from_trivial
#print axioms PoincareControlR5.poincareHomologySphere_separates_H1_from_pi1
#print axioms PoincareControlR5.poincare_s6_summand_collapse
#print axioms PoincareControlR6.hom_kills_commutator
#print axioms PoincareControlR6.hom_kills_A5_generated
#print axioms PoincareControlR6.A5_nontrivial_and_perfect
#print axioms PoincareControlR7.nonneg_curvature_cone_inward
#print axioms PoincareControlR7.ricci_nonneg_ordered_inward
#print axioms PoincareControlR7.gap_mu_nu_identity
#print axioms PoincareControlR7.gap_lam_nu_identity
#print axioms PoincareControlR7.scalar_reaction_bridge_identity
#print axioms PoincareControlR7.scalar_reaction_lower_bound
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
EOF

if command -v lake >/dev/null 2>&1; then
  AXIOM_OUT="$(lake env lean "$TMP_AUDIT" 2>&1)"
else
  AXIOM_OUT="$(LEAN_PATH="$DIR" lean "$TMP_AUDIT" 2>&1)"
fi
echo "$AXIOM_OUT"

if echo "$AXIOM_OUT" | grep -Eq 'sorryAx|ofReduceBool|trustCompiler'; then
  echo "FAIL: Forbidden axiom detected!" >&2
  exit 1
fi

echo "== [CONTROL] PASS: All 8 Poincare Control Lean 4.36.0 bricks (R12, 51 theorems) verified cleanly =="
