#!/usr/bin/env bash
# Judge a challenge with `lake comparator`: `root` (Challenge/) or `solver` (solver/Challenge/).
#
#   scripts/challenge/run-comparator.sh root|solver [--from-oleans] [--paranoid]
#
# With bubblewrap (`bwrap`) on Linux, the comparator builds and exports the challenge and the
# solution in its sandbox. Elsewhere (macOS has no `bwrap`) it runs with
# `--inadvisably-no-sandbox`: the build of the solution is not isolated from this machine, which is
# fine for this repository's own library but not for code one does not trust.
#
# --from-oleans: build nothing. Exports the challenge and the solution from their built `.olean`
# files with the toolchain's exporter, the same export the comparator makes, and judges the
# exports; the comparator then compares the statements, checks the axioms, and replays the
# solution through Lean's kernel. It stops if a module is not up to date. Use it while others are
# editing the library, so that the comparator does not rebuild shared modules.
#
# --paranoid: also run every external checker bundled with Lean (`leanchecker-paranoid`,
# `lean4lean`, `nanoda`, `con-leche`, `con-ron`) besides Lean's own kernel.
set -euo pipefail

repo="$(cd "$(dirname "$0")/../.." && pwd)"
case "${1:-}" in
  root) dir="$repo" ;;
  solver) dir="$repo/solver" ;;
  *) echo "usage: $0 root|solver [--from-oleans] [--paranoid]" >&2; exit 2 ;;
esac
from_oleans=false
extra=()
for arg in "${@:2}"; do
  case "$arg" in
    --from-oleans) from_oleans=true ;;
    --paranoid) extra+=(--paranoid) ;;
    *) echo "usage: $0 root|solver [--from-oleans] [--paranoid]" >&2; exit 2 ;;
  esac
done
cd "$dir"
config=Challenge/comparator.json

sandbox=()
if [ "$(uname -s)" = Linux ] && command -v "${COMPARATOR_BWRAP:-bwrap}" > /dev/null; then
  echo "Running sandboxed (bwrap)."
else
  echo "No bwrap sandbox here: running with --inadvisably-no-sandbox (trusted code only)."
  sandbox=(--inadvisably-no-sandbox)
fi

if ! $from_oleans; then
  exec lake comparator "${sandbox[@]}" "${extra[@]}" --config "$config"
fi

read -r challenge solution < <(python3 -c '
import json, sys
c = json.load(open(sys.argv[1]))
print(c["challenge_module"], c["solution_module"])' "$config")
if ! lake build --no-build "+$challenge" "+$solution" > /dev/null 2>&1; then
  echo "error: $challenge or $solution is not built and up to date; build them first" \
    "(lake build +$challenge +$solution)." >&2
  exit 2
fi
# The constants the comparator exports (`Lake.Check.compareIt`): the kernel's primitive and builtin
# constants, the theorems, the permitted axioms, and the definition holes.
targets=$(python3 -c '
import json, sys
c = json.load(open(sys.argv[1]))
primitive = ("Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land "
             "Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List "
             "eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam")
builtin = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"] if "Quot.sound" in c["permitted_axioms"] else []
print(" ".join(builtin + c["theorem_names"] + c["permitted_axioms"] + primitive.split()
               + c.get("definition_names", [])))' "$config")
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
echo "Exporting $challenge and $solution"
# shellcheck disable=SC2086 # the targets are words
LEAN_ABORT_ON_PANIC=1 lake env leanexport "$challenge" -- $targets > "$tmp/challenge.ndjson"
# shellcheck disable=SC2086
LEAN_ABORT_ON_PANIC=1 lake env leanexport "$solution" -- $targets > "$tmp/solution.ndjson"
lake comparator "${sandbox[@]}" "${extra[@]}" --config "$config" \
  --challenge-from-export "$tmp/challenge.ndjson" --solution-from-export "$tmp/solution.ndjson"
