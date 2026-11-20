# Comparator challenge: the toolkit's statements

[`SoSChallenge.lean`](SoSChallenge.lean) states every theorem that the toolkit's writeup
([`toolkit.tex`](../docs/toolkit.tex)) cites, each with `sorry`, together with every definition
of this repository that the statements use. It imports only Mathlib.
[`SoSSolution.lean`](SoSSolution.lean) imports the library. `lake comparator` checks that the
library proves exactly these statements, using only the standard axioms. So a reader who trusts
Lean, Mathlib and `SoSChallenge.lean` can trust the cited theorems without reading the library.

## What is certified

For each name in `theorem_names` of [`comparator.json`](comparator.json), `lake comparator` checks
three things:

* The library declares a theorem of that name whose statement is the one in `SoSChallenge.lean`.
  Every constant the statement uses, recursively through the types and values of definitions,
  must be the same constant in both, value included. A definition of the library that differed
  from its copy in `SoSChallenge.lean`, even in a proof inside it, would be rejected.
* The proof uses no axioms beyond `propext`, `Quot.sound` and `Classical.choice`. `sorryAx` and
  `native_decide`'s `Lean.ofReduceBool` are excluded.
* Lean's kernel accepts the library's proofs, replayed from an export (`leanchecker`).

The names are those the writeup cites: `\nm{…}` (`SoS.Derives.…`), the names in `\lean{…}{…}` and
`\leanmany{…}`, and `\texttt{SoS.…}` in the text. Today these are 135 theorems; the Facts come by
section of the writeup, with the Fact's number, title and label above each statement. The writeup
also cites the definitions `SoS.Cube.coeff`, `SoS.indepExpect` and `SoS.momentExpect`. They are
not theorems, so they are not in `theorem_names`; the statements use them, so `SoSChallenge.lean`
restates them and the comparator compares them. [`generated.json`](generated.json) records what the
last generation found; a cited name that does not resolve fails the check.

## What a reader must trust

* Lean (toolchain `leanprover/lean4:v4.36.0-rc2`), with its kernel and its `lake comparator`.
* Mathlib, at the commit in [`lake-manifest.json`](../lake-manifest.json)
  (`69552756cd8a2d2d48763cf7279fd814d6a1224d`). `SoSChallenge.lean` imports some of its modules (see
  below).
* `SoSChallenge.lean`: that its definitions mean what their docstrings say, and that its statements
  are the ones the writeup states.

Nothing else needs to be trusted: the library (`SumOfSquares/`), the imported files under
`Imported/`, and the proofs, all of which the comparator checks.

## How `SoSChallenge.lean` is built

The file has two parts.

1. **Definitions.** These are every definition, structure and instance of the library that the
   statements use, recursively, copied verbatim from the library file named in the header above
   them. Each sits in that file's namespaces, `open`s and `variable`s, so that it elaborates to
   the same constant as in the library. The blocks are in import order. Three additions make the
   copies agree with the library:
   * `run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})` clears Lean's cache of
     auxiliary proofs, as at the start of a library file. Lean abstracts a proof inside a
     definition into a theorem named after the first definition of the file that needs it (for
     example `SoS.Cube.fourierCoeff._proof_1 : Nat.AtLeastTwo (1 + 1)`, for the numeral `2 : ℝ`).
     The comparator requires these names to agree. The command only affects such names: a change
     of meaning would show up as a mismatch.
   * A definition that only creates an auxiliary proof other definitions use is copied too
     (`SoS.Cube.fourierCoeff`, `SoS.MIS.boxA`).
   * `attribute [-instance] …` hides, in one file's block, a Mathlib instance that the library
     file does not import (today only `InnerProductSpace.toNormedSpace`, in
     `Toolkit/Distributions/Integral.lean`). Without it, instance search would find another,
     definitionally equal, instance than the library found.
2. **Statements.** Each cited theorem is copied with its docstring, in its file's namespace and
   `open`s, with `sorry` for its proof. Only the `variable`s that Lean includes in the theorem are
   kept: those the statement mentions, those their types mention, and the instance binders all of
   whose variables are included. Earlier `Type*` binders are also kept, because they fix the
   names of the universe parameters.

Like the library's files, `SoSChallenge.lean` is a `module`, with `public import` and
`@[expose] public section`. This matters. Outside the module system, Lean abstracts some proofs
inside definitions differently: as a plain file, the challenge's `FunLike` instance of
`SoS.PseudoExpectation` does not match the library's.

`SoSChallenge.lean` imports a minimal set of Mathlib modules that covers those imported by the
library files it copies from (41 modules today), not all of `Mathlib`. With all of Mathlib, some
instances that the library does not see would be found instead (for example
`MvPolynomial.instModuleSelf` from `Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic`).

## Status

As of 2026-11-20: **passed in full.** `lake comparator` (macOS, unsandboxed, from the built files:
`run-comparator.sh root --from-oleans`) accepted the library for the 135 cited theorems, with the
statements and every definition they use, the axioms of the proofs and the kernel replay, and
printed `Your solution is okay!` in 6 minutes, with a peak memory footprint of about 2.5 GB. The
quick check below passes too: the 135 statements and the 35,185 constants they use agree.

An earlier replay, on 2026-11-17, did not finish: one auxiliary lemma
(`SoS.MIS.aeval_endpoints`, in `Toolkit/Hypercube/MajorityIsStablest/Tensorization.lean`) ended
with a definitional equality that the elaborator checks quickly but that took Lean's kernel minutes
and gigabytes to check again from the stored proof. Its proof now rewrites explicitly, and the
kernel checks it in milliseconds; the whole replay takes about 2.5 minutes of kernel time.

## Workflow

**During development.** Compile as usual (`lake build`). After a change to the cited Facts or to a
definition they use, regenerate the challenge and run the quick check:

```sh
python3 scripts/challenge/generate.py root
scripts/challenge/check.sh root
```

Neither command replays proofs or rebuilds a library module. The generator reads the built
library, and stops if the sources are not the ones it was built from. `check.sh` checks that every
cited name resolves and every cited theorem is in `SoSChallenge.lean` and in `comparator.json`
(`generate.py root --check`), checks the writeup's provenance lines and bibliography
(`scripts/writeup/sources.py --check`), builds the module `SoSChallenge` (it imports only
Mathlib), and runs
[`Compare.lean`](../scripts/challenge/Compare.lean) against the built library:

```sh
lake env lean --run scripts/challenge/Compare.lean SoSChallenge SumOfSquares \
  Challenge/comparator.json
```

This checks, in under a minute, what the comparator checks of the statements. Each statement,
and every constant it uses through the types and values of definitions, must be the same in the
challenge and in the library. It reports every mismatch with the first subterm where the two
differ. When a definition differs because a library file does not import a Mathlib instance that
the challenge sees, it names the instance and the entry to add to `erased_instances` in
`generate.py`. Do not edit `SoSChallenge.lean` by hand.

**Before publication.** Run the full comparator once, kernel replay included, on a lightly loaded
machine (the run peaks at about 2.5 GB and takes about 6 minutes on a laptop) or in CI:

```sh
lake build && lake build SoSChallenge
scripts/challenge/run-comparator.sh root
```

The script runs `lake comparator --config Challenge/comparator.json` from the repository root. It
ends with `Your solution is okay!` and exit code 0 when the solution is accepted.

* **On Linux with [bubblewrap](https://github.com/containers/bubblewrap)** (`bwrap`), the
  comparator builds and exports the challenge and the solution inside a sandbox: the home
  directory is hidden, only `.lake` is writable, and the build has no network. This is how to
  judge a solution one does not trust.
* **On macOS** there is no `bwrap`, and the script passes `--inadvisably-no-sandbox`. The build of
  the solution then runs as an ordinary process on this machine. That is fine for this
  repository's own library, whose code we run anyway, but not for untrusted code: a hostile
  solution could, while being built, change files or the verdict. The checks themselves (the
  comparison, the axioms and the kernel replay) are the same.
* `scripts/challenge/run-comparator.sh root --from-oleans` builds nothing. It exports the already
  built `SoSChallenge` and `SoSSolution` with the toolchain's exporter (`leanexport`, the export the
  comparator makes) and passes them with `--challenge-from-export` and `--solution-from-export`.
  Use it while the library is being edited, so that the comparator does not rebuild shared
  modules.

A CI recipe for Linux, with the library built inside the sandbox (untested here, since this
machine runs macOS):

```sh
sudo apt-get install -y bubblewrap   # needs unprivileged user namespaces, or a setuid bwrap
scripts/get-cache.sh --core          # Mathlib's prebuilt files, from Mathlib's cache
lake comparator --config Challenge/comparator.json
```

## How the generator works

[`generate.py`](../scripts/challenge/generate.py) collects the cited names from the writeup and
runs [`Closure.lean`](../scripts/challenge/Closure.lean) on the built library. That script
resolves the names and computes three things: the definitions they use, the Mathlib modules to
import, and the namespaces that exist. The generator then copies the declarations from the
sources. It writes `SoSChallenge.lean`, `SoSSolution.lean`, `comparator.json` and `generated.json`.
Rerunning it on the same library gives the same files.
