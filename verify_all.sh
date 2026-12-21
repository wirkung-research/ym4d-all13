#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && pwd)"
LEAN="${LEAN:-lean}"
LEAN_CHK="${LEAN_CHK:-leanchecker-paranoid}"
Z3_BIN="${Z3_BIN:-z3}"
BWZ_BIN="${BWZ_BIN:-bitwuzla}"
BUILD_DIR="${BUILD_DIR:-/tmp/ym4d_all13_verify}"

mkdir -p "$BUILD_DIR/lean"
cp "$ROOT/proofs/"*.lean "$BUILD_DIR/lean/"
if [[ "$LEAN" == */* ]]; then
  export PATH="$(dirname "$LEAN"):$PATH"
fi

echo "=== [1/3] Pure Lean 4.36.0 Init-Core + leanchecker-paranoid ==="
(
  cd "$BUILD_DIR/lean"
  for mod in Ym4dTrue4dWilsonCore Ym4dAll13AkltCore QrsiFr05TheoremUCore Ym4dAllCompactSimpleLieCore Ym4dCartanGramAndQuotientSubspectrumCore; do
    echo "  -> $mod.lean"
    LEAN_PATH=. "$LEAN" -o "${mod}.olean" "${mod}.lean"
    LEAN_PATH=. "$LEAN_CHK" "$mod"
  done
)
echo "LEAN436_PARANOID_ALL5_PASS"

echo "=== [2/3] Standalone SMT-LIB2 UNSAT Obligations (Z3 + Bitwuzla) ==="
for f in "$ROOT/smt2/"*.smt2; do
  base="$(basename "$f")"
  if [[ "$base" == *_bwz.smt2 || "$base" == *_all65536.smt2 ]]; then
    out="$("$BWZ_BIN" "$f")"
    echo "$out" | grep -q '^unsat$' || { echo "Bitwuzla expected unsat in $base, got: $out"; exit 1; }
    echo "$out" | grep -qE '^(sat|unknown)$' && { echo "Unexpected sat/unknown in $base"; exit 1; }
    echo "  -> [Bitwuzla UNSAT] $base"
  else
    out="$("$Z3_BIN" "$f")"
    echo "$out" | grep -q '^unsat$' || { echo "Z3 expected unsat in $base, got: $out"; exit 1; }
    echo "$out" | grep -qE '^(sat|unknown)$' && { echo "Unexpected sat/unknown in $base"; exit 1; }
    cnt="$(echo "$out" | grep -c '^unsat$')"
    echo "  -> [Z3 UNSAT x$cnt] $base"
  fi
done
echo "SMT2_ALL15_Z3_BITWUZLA_UNSAT_PASS"

echo "=== [3/3] SHA-256 Catalog & Merkle Root Verification ==="
python3 "$ROOT/scripts/verify_catalog.py"
echo "YM4D_ALL13_VERIFY_ALL_PASS"
