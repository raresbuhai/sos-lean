#!/usr/bin/env bash
# Download prebuilt Mathlib outputs for the core package, and complexitylib's for the solver
# package, so that `lake build` doesn't compile them. The solver shares the root's
# `.lake/packages`, so one download serves both. CSLib has no published cache; the parts of it that
# the solver needs compile in a few minutes. Pass `--core` to skip the solver.
set -eu
cd "$(dirname "$0")/.."
lake exe cache get
if [ "${1:-}" = "--core" ]; then exit 0; fi
cd solver
url=https://storage.googleapis.com/complexitylib-lake-cache
# A cache miss is not an error: `lake build` then compiles complexitylib.
LAKE_CACHE_ARTIFACT_ENDPOINT="$url/a0" LAKE_CACHE_REVISION_ENDPOINT="$url/r0" \
  lake cache get --repo=cslib-community/complexitylib --package=complexitylib ||
  echo "note: no cached complexitylib outputs; lake build will compile them" >&2
