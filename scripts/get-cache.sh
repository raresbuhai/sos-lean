#!/usr/bin/env bash
# Download prebuilt outputs of Mathlib and Tau Ceti for the core package, and of cslib-frontier for
# the solver package, so that `lake build` doesn't compile them. The solver shares the root's
# `.lake/packages`, so one download serves both. CSLib is the only dependency without a published
# cache; the parts of it that the solver needs compile in a few minutes. Pass `--core` to skip the
# solver.
#
# The caches of Tau Ceti and cslib-frontier, declared in the lakefiles, hold their whole libraries,
# of which the packages need a part. So only their mappings are downloaded here, into Lake's cache,
# and `lake build` downloads the outputs it needs. A cache miss is not an error: `lake build` then
# compiles what is missing.
set -eu
cd "$(dirname "$0")/.."
lake exe cache get
lake cache get --service=tauceti --repo=TauCetiProject/TauCeti --package=TauCeti \
    --mappings-only ||
  echo "note: no cached Tau Ceti outputs; lake build will compile them" >&2
if [ "${1:-}" = "--core" ]; then exit 0; fi
cd solver
# The cache keeps cslib-frontier's former name, complexitylib, in its bucket and scope. Its first
# origin answers 403 to everything while a budget kill switch has closed it; then try the mirror.
for service in complexitylib complexitylib-mit; do
  lake cache get --service=$service --repo=cslib-community/complexitylib \
      --package=cslib-frontier --mappings-only && exit 0
done
echo "note: no cached cslib-frontier outputs; lake build will compile them" >&2
