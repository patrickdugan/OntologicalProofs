#!/usr/bin/env bash
# Optional isolated replay using the actual independently verified Schoenfeld theorem.
set -euo pipefail
root="$(git rev-parse --show-toplevel)"
cd "$root"
pin=0e52d7b1a83fb548f6395546828a923a2e3d9627
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
up="$tmp/schoenfeld"
git init -q "$up"
git -C "$up" remote add origin https://github.com/AndrewVSutherland/schoenfeld-rh-lean.git
git -C "$up" fetch --depth=1 origin "$pin"
git -C "$up" checkout --detach FETCH_HEAD
test "$(git -C "$up" rev-parse HEAD)" = "$pin"
cmp "$root/lean-toolchain" "$up/lean-toolchain"
# Both projects must have byte-equivalent dependency revisions before sharing
# the already-populated Mathlib package directory. Never modify tracked sources.
python3 - "$root/lake-manifest.json" "$up/lake-manifest.json" <<'PY'
import json, sys
def pins(path):
    with open(path) as f:
        return sorted((p["name"], p["rev"]) for p in json.load(f)["packages"])
assert pins(sys.argv[1]) == pins(sys.argv[2]), "dependency pins differ"
PY
lake build Neoplatonic
mkdir -p "$up/.lake"
ln -s "$root/.lake/packages" "$up/.lake/packages"
(cd "$up" && lake build Solution)
# Concatenate the standalone ledger source with a real theorem import.
# This avoids adding another Lake dependency to the normal lightweight build.
merged="$tmp/VerifiedLedger.lean"
printf 'import SchoenfeldRH.Main\n' > "$merged"
cat "$root/grammy-and-primes/proof-mechanics/SplitLedger.lean" >> "$merged"
cat "$root/grammy-and-primes/proof-mechanics/VerifiedLedger.lean.inc" >> "$merged"
cd "$up"
lake env bash -c 'export LEAN_PATH="$1/.lake/build/lib/lean:$LEAN_PATH"; lean "$2"' _ "$root" "$merged" | tee "$tmp/replay.log"
if grep -q 'sorryAx' "$tmp/replay.log"; then
  echo "unexpected sorryAx in integrated declaration audit" >&2
  exit 1
fi

# Replay the actual xi correspondence and its analytic continuation reduction.
xi="$tmp/VerifiedXi.lean"
printf 'import SchoenfeldRH.Main\n' > "$xi"
cat "$root/grammy-and-primes/proof-mechanics/AnalyticLogos.lean" >> "$xi"
cat "$root/grammy-and-primes/proof-mechanics/VerifiedXi.lean.inc" >> "$xi"
lake env bash -c 'export LEAN_PATH="$1/.lake/build/lib/lean:$LEAN_PATH"; lean "$2"' _ "$root" "$xi" | tee "$tmp/xi-replay.log"
if grep -q 'sorryAx' "$tmp/xi-replay.log"; then
  echo "unexpected sorryAx in xi declaration audit" >&2
  exit 1
fi
