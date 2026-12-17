#!/usr/bin/env bash
set -euo pipefail

# Verify thomassen-orientations-lean without invoking `leanchecker`.
#
# Environment variables:
#   LEAN_BIN            Path to Lean 4.36.0 binary (defaults to `elan which lean` or `lean` in PATH).
#   MATHLIB_PKGS        Path to prebuilt `.lake/packages` matching lake-manifest.json
#                       (mathlib4 rev fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Required.
#   PREBUILT_OLEAN_DIR  Optional directory containing prebuilt `.olean` files for all 35 `src/*.lean`
#                       modules. When unset, builds into `./local_olean` via `scripts/build_local.py`.

REPO="$(cd "$(dirname "$0")/.." && pwd)"
EXPECTED_LEAN_COMMIT="611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
EXPECTED_TARGETS_SHA="721128bcb5533a2ec33eb81268fbc874114a199f91d3acdd43125eea68f66cc5"

if [[ -z "${LEAN_BIN:-}" ]]; then
  if command -v elan >/dev/null 2>&1; then
    LEAN_BIN="$(cd "$REPO" && elan which lean)"
  elif command -v lean >/dev/null 2>&1; then
    LEAN_BIN="$(command -v lean)"
  else
    echo "ERROR: set LEAN_BIN to the Lean 4.36.0 executable." >&2
    exit 2
  fi
fi

if [[ -z "${MATHLIB_PKGS:-}" ]]; then
  echo "ERROR: set MATHLIB_PKGS to a prebuilt .lake/packages directory (or run \`lake build\`)." >&2
  exit 2
fi

LEAN_VER="$("$LEAN_BIN" --version)"
echo "Lean: $LEAN_VER"
if ! printf '%s\n' "$LEAN_VER" | grep -qF "$EXPECTED_LEAN_COMMIT"; then
  echo "ERROR: expected Lean 4.36.0 commit $EXPECTED_LEAN_COMMIT." >&2
  exit 1
fi

if command -v shasum >/dev/null 2>&1; then
  ACTUAL_TARGETS_SHA="$(shasum -a 256 "$REPO/src/Targets.lean" | awk '{print $1}')"
elif command -v sha256sum >/dev/null 2>&1; then
  ACTUAL_TARGETS_SHA="$(sha256sum "$REPO/src/Targets.lean" | awk '{print $1}')"
else
  ACTUAL_TARGETS_SHA="$(python3 -c 'import hashlib,sys; print(hashlib.sha256(open(sys.argv[1],"rb").read()).hexdigest())' "$REPO/src/Targets.lean")"
fi
if [[ "$ACTUAL_TARGETS_SHA" != "$EXPECTED_TARGETS_SHA" ]]; then
  echo "ERROR: src/Targets.lean SHA-256 mismatch: $ACTUAL_TARGETS_SHA != $EXPECTED_TARGETS_SHA" >&2
  exit 1
fi
echo "Targets.lean SHA-256 OK: $ACTUAL_TARGETS_SHA"

echo "Running forbidden-token scan..."
python3 "$REPO/scripts/audit_forbidden.py"

if [[ -n "${PREBUILT_OLEAN_DIR:-}" ]]; then
  OLEAN_DIR="$PREBUILT_OLEAN_DIR"
  echo "Using prebuilt .olean directory: $OLEAN_DIR"
  for f in "$REPO"/src/*.lean; do
    mod="$(basename "$f" .lean)"
    if [[ ! -f "$OLEAN_DIR/$mod.olean" ]]; then
      echo "ERROR: missing prebuilt $OLEAN_DIR/$mod.olean" >&2
      exit 1
    fi
  done
else
  OLEAN_DIR="$REPO/local_olean"
  echo "Building closure via scripts/build_local.py..."
  TOOLCHAIN_BIN="$(dirname "$LEAN_BIN")" PKGS="$MATHLIB_PKGS" OLEAN_DIR="$OLEAN_DIR" \
    python3 "$REPO/scripts/build_local.py" Theorem1_2_Final
fi

PKG_PATH=""
for d in "$MATHLIB_PKGS"/*/.lake/build/lib/lean; do
  if [[ -d "$d" ]]; then
    PKG_PATH="${PKG_PATH:+$PKG_PATH:}$d"
  fi
done
if [[ -z "$PKG_PATH" ]]; then
  echo "ERROR: no */.lake/build/lib/lean directories found under MATHLIB_PKGS=$MATHLIB_PKGS" >&2
  exit 2
fi

export LEAN_PATH="$OLEAN_DIR:$PKG_PATH"

echo "Checking universe-polymorphic type match and #print axioms..."
AUDIT_OUT="$(mktemp)"
trap 'rm -f "$AUDIT_OUT"' EXIT

"$LEAN_BIN" --stdin << 'LEAN_EOF' > "$AUDIT_OUT" 2>&1
import Targets
import Theorem1_2_Final

universe u

example : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (k : ℕ), Thomassen.Theorem1_2 G k :=
  @Thomassen.theorem1_2_unconditional.{u}

#print axioms Thomassen.rigidityPackingSystem
#print axioms Thomassen.theorem16_rigidity_packing
#print axioms Thomassen.sparsePacking_of_connected
#print axioms Thomassen.theorem1_2_unconditional
LEAN_EOF

cat "$AUDIT_OUT"

python3 - "$AUDIT_OUT" << 'PY_EOF'
import re
import sys

allowed = {"propext", "Classical.choice", "Quot.sound"}
required = [
    "Thomassen.rigidityPackingSystem",
    "Thomassen.theorem16_rigidity_packing",
    "Thomassen.sparsePacking_of_connected",
    "Thomassen.theorem1_2_unconditional",
]
text = open(sys.argv[1], encoding="utf-8").read()
found = {}
for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
    decl = m.group(1)
    axs = [x.strip() for x in m.group(2).split(",") if x.strip()]
    found[decl] = axs

missing = [d for d in required if d not in found]
if missing:
    print(f"ERROR: missing #print axioms lines for {missing}", file=sys.stderr)
    sys.exit(1)

for d in required:
    extra = sorted(set(found[d]) - allowed)
    if extra:
        print(f"ERROR: {d} uses disallowed axioms: {extra}", file=sys.stderr)
        sys.exit(1)
    print(f"AXIOMS OK: {d} -> {found[d]}")
PY_EOF

echo "ALL CHECKS PASSED (note: leanchecker is intentionally not invoked)."
