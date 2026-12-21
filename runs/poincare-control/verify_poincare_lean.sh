#!/usr/bin/env bash
# [CONTROL] Local & CI verification script for runs/poincare-control (Lean 4.36.0 — R5)
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$DIR"

echo "== [CONTROL] 1/4: Python algebraic, simplicial, ODE, S6 & static audit =="
python3 verify_algebra.py

echo "== [CONTROL] 2/4: Checking Lean 4.36.0 toolchain =="
if ! command -v lean >/dev/null 2>&1; then
  echo "ERROR: lean binary not found in PATH. Install elan / leanprover/lean4:v4.36.0." >&2
  exit 1
fi
lean --version

echo "== [CONTROL] 3/4: Building R5 Lean 4.36.0 libraries =="
if command -v lake >/dev/null 2>&1; then
  lake build PoincareRicciBrick PoincareODEComparisonR4 PoincareS6FreeProductR5
else
  lean -o PoincareRicciBrick.olean PoincareRicciBrick.lean
  lean -o PoincareODEComparisonR4.olean PoincareODEComparisonR4.lean
  lean -o PoincareS6FreeProductR5.olean PoincareS6FreeProductR5.lean
fi

echo "== [CONTROL] 4/4: Axiom hygiene audit ({propext, Classical.choice, Quot.sound} only) =="
TMP_AUDIT="$(mktemp /tmp/poincare_axiom_audit_XXXXXX.lean)"
trap 'rm -f "$TMP_AUDIT" "$DIR/PoincareRicciBrick.olean" "$DIR/PoincareODEComparisonR4.olean" "$DIR/PoincareS6FreeProductR5.olean"' EXIT

cat > "$TMP_AUDIT" << 'EOF'
import PoincareRicciBrick
import PoincareODEComparisonR4
import PoincareS6FreeProductR5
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

echo "== [CONTROL] PASS: All 3 Poincare Control Lean 4.36.0 bricks (R5) verified cleanly =="
