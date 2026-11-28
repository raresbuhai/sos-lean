#!/usr/bin/env bash
# Download prebuilt Mathlib outputs for the core package, and cslib-frontier's for the solver
# package, so that `lake build` doesn't compile them. The solver shares the root's
# `.lake/packages`, so one download serves both. CSLib has no published cache, and Tau Ceti's is
# for its own Mathlib; the parts of them that the packages need compile in a few minutes. Pass
# `--core` to skip the solver.
set -eu
cd "$(dirname "$0")/.."
lake exe cache get
if [ "${1:-}" = "--core" ]; then exit 0; fi
cd solver
# The cache keeps the library's former name, complexitylib, in its bucket and scope.
url=https://storage.googleapis.com/complexitylib-lake-cache
# A cache miss is not an error: `lake build` then compiles cslib-frontier.
LAKE_CACHE_ARTIFACT_ENDPOINT="$url/a0" LAKE_CACHE_REVISION_ENDPOINT="$url/r0" \
  lake cache get --repo=cslib-community/complexitylib --package=cslib-frontier ||
  echo "note: no cached cslib-frontier outputs; lake build will compile them" >&2
