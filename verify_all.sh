#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && pwd)"
LEAN="${LEAN:-lean}"
LEAN_CHK="${LEAN_CHK:-leanchecker-paranoid}"
Z3_BIN="${Z3_BIN:-z3}"
BWZ_BIN="${BWZ_BIN:-bitwuzla}"
BUILD_DIR="${BUILD_DIR:-/tmp/ym4d_all13_verify}"

rm -rf "$BUILD_DIR/lean" "$BUILD_DIR/smt2_nonvac"
mkdir -p "$BUILD_DIR/lean" "$BUILD_DIR/smt2_nonvac"
cp "$ROOT/proofs/"*.lean "$BUILD_DIR/lean/"
if [[ "$LEAN" == */* ]]; then
  export PATH="$(dirname "$LEAN"):$PATH"
fi

echo "=== [1/4] Pure Lean 4.36.0 Init-Core + leanchecker-paranoid + #print axioms ==="
(
  cd "$BUILD_DIR/lean"
  lean_mods=()
  for f in *.lean; do
    mod="${f%.lean}"
    lean_mods+=("$mod")
    echo "  -> $mod.lean"
    LEAN_PATH=. "$LEAN" -o "${mod}.olean" "${mod}.lean"
    LEAN_PATH=. "$LEAN_CHK" "$mod"
  done

  # Automated zero-choice / zero-sorry / zero-reduceBool axiom audit over every public theorem
  : > _audit_axioms.lean
  for mod in "${lean_mods[@]}"; do
    echo "import $mod" >> _audit_axioms.lean
  done
  thm_cnt=0
  for mod in "${lean_mods[@]}"; do
    ns="$(awk '/^namespace /{print $2; exit}' "${mod}.lean" || true)"
    while IFS= read -r thm; do
      [[ -z "$thm" ]] && continue
      if [[ -n "$ns" ]]; then
        echo "#print axioms ${ns}.${thm}" >> _audit_axioms.lean
      else
        echo "#print axioms ${thm}" >> _audit_axioms.lean
      fi
      thm_cnt=$((thm_cnt + 1))
    done < <(awk '/^theorem[[:space:]]+[A-Za-z0-9_]+/{print $2}' "${mod}.lean")
  done
  ax_out="$(LEAN_PATH=. "$LEAN" _audit_axioms.lean)"
  if echo "$ax_out" | grep -qE 'Classical\.choice|sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler'; then
    echo "FORBIDDEN_AXIOM_DETECTED:"
    echo "$ax_out" | grep -E 'Classical\.choice|sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler'
    exit 1
  fi
  echo "LEAN436_PARANOID_ALL${#lean_mods[@]}_PASS | public_theorems=$thm_cnt | forbidden_axioms=0"
)

echo "=== [2/4] Standalone SMT-LIB2 UNSAT Obligations (Z3 + Bitwuzla) ==="
z3_total=0
bwz_total=0
smt_files=0
for f in "$ROOT/smt2/"*.smt2; do
  base="$(basename "$f")"
  smt_files=$((smt_files + 1))
  if [[ "$base" == *_bwz.smt2 || "$base" == *_all65536.smt2 ]]; then
    out="$("$BWZ_BIN" "$f")"
    echo "$out" | grep -q '^unsat$' || { echo "Bitwuzla expected unsat in $base, got: $out"; exit 1; }
    echo "$out" | grep -qE '^(sat|unknown)$' && { echo "Unexpected sat/unknown in $base"; exit 1; }
    cnt="$(echo "$out" | grep -c '^unsat$')"
    bwz_total=$((bwz_total + cnt))
    echo "  -> [Bitwuzla UNSAT x$cnt] $base"
  else
    out="$("$Z3_BIN" "$f")"
    echo "$out" | grep -q '^unsat$' || { echo "Z3 expected unsat in $base, got: $out"; exit 1; }
    echo "$out" | grep -qE '^(sat|unknown)$' && { echo "Unexpected sat/unknown in $base"; exit 1; }
    cnt="$(echo "$out" | grep -c '^unsat$')"
    z3_total=$((z3_total + cnt))
    echo "  -> [Z3 UNSAT x$cnt] $base"
  fi
done
echo "SMT2_ALL${smt_files}_UNSAT_PASS | z3_unsat=$z3_total | bitwuzla_unsat=$bwz_total | total=$((z3_total + bwz_total))"

echo "=== [3/4] Automated SMT-LIB2 Non-Vacuity SAT Audit (Premises Satisfiable) ==="
nv_total=0
for base in theorem_ym4d_confinement_and_altpaths_z3.smt2 theorem_ym4d_center_bitmask_and_4k_bwz.smt2 theorem_ym4d_transfer_operator_relay_z3.smt2 theorem_ym4d_transfer_operator_relay_bwz.smt2; do
  src="$ROOT/smt2/$base"
  [[ -f "$src" ]] || continue
  dst="$BUILD_DIR/smt2_nonvac/$base"
  awk '/^\(assert \(or$/ { skip=1; next } skip && /^\)\)$/ { skip=0; next } !skip { print }' "$src" > "$dst"
  if [[ "$base" == *_bwz.smt2 ]]; then
    nv_out="$("$BWZ_BIN" "$dst")"
  else
    nv_out="$("$Z3_BIN" "$dst")"
  fi
  echo "$nv_out" | grep -qE '^(unsat|unknown)$' && { echo "VACUOUS_PREMISE_IN_$base: $nv_out"; exit 1; }
  scnt="$(echo "$nv_out" | grep -c '^sat$')"
  nv_total=$((nv_total + scnt))
  echo "  -> [Non-Vacuity SAT x$scnt] $base"
done
echo "SMT2_NONVAC_SAT_PASS | total_sat=$nv_total"

echo "=== [4/4] SHA-256 Catalog & Merkle Root Verification ==="
python3 "$ROOT/scripts/verify_catalog.py"
echo "YM4D_ALL13_VERIFY_ALL_PASS"
