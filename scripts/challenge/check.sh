#!/usr/bin/env bash
# The quick statement check of a challenge: `root` (Challenge/) or `solver` (solver/Challenge/).
#
#   scripts/challenge/check.sh root|solver
#
# Checks that the cited names are in the challenge and in `comparator.json`, builds the challenge
# module, and runs `Compare.lean`. That script checks what `lake comparator` checks of the
# statements: each theorem's statement, and every constant it uses, through the values of
# definitions, is the same in the challenge and in the built library. It needs no kernel replay
# and no export. It rebuilds no library module: the challenge imports only Mathlib (and, for the
# solver, one CSLib module), and the library is read from its built `.olean` files, so build the
# library first. Run `generate.py` first if the writeup or a definition changed.
set -euo pipefail

repo="$(cd "$(dirname "$0")/../.." && pwd)"
case "${1:-}" in
  root) dir="$repo"; challenge=SoSChallenge; library=SumOfSquares ;;
  solver) dir="$repo/solver"; challenge=SolverChallenge; library=SumOfSquaresSolver ;;
  *) echo "usage: $0 root|solver" >&2; exit 2 ;;
esac

python3 "$repo/scripts/challenge/generate.py" "$1" --check
if [ "$1" = root ]; then
  # The writeup's provenance lines and bibliography match the Lean docstrings and the bib file.
  python3 "$repo/scripts/writeup/sources.py" --check
fi
cd "$dir"
if ! out=$(lake build "+$challenge" 2>&1); then
  echo "$out" | grep -v "declaration uses .sorry." >&2
  exit 1
fi
echo "$out" | grep -v "declaration uses .sorry." | tail -1 || true
lake env lean --run "$repo/scripts/challenge/Compare.lean" "$challenge" "$library" \
  Challenge/comparator.json
