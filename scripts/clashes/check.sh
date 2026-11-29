#!/usr/bin/env bash
# Check that no constant of the core or the solver is also declared by a dependency (Mathlib, Tau
# Ceti, CSLib, cslib-frontier, and theirs): a project that imports both modules would fail with
# "environment already contains". Reads the built `.olean` files, so build both packages first;
# `Clashes.lean` describes what it compares.
set -euo pipefail

repo="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$repo"
deps=()
for d in .lake/packages/*/.lake/build/lib/lean; do
  deps+=("$d")
done
lake env lean --run scripts/clashes/Clashes.lean \
  .lake/build/lib/lean:SumOfSquares solver/.lake/build/lib/lean:SumOfSquaresSolver -- "${deps[@]}"
