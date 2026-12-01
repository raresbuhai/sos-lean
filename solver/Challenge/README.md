# Comparator challenge: the solver's specification

[`SolverChallenge.lean`](SolverChallenge.lean) states the nine theorems of the solver, with
`sorry`: `SoS.Solver.exists_solver` and `SoS.Solver.exists_solver_quadratic`;
`SoS.Solver.Correct.neg_le_of_derives` and `SoS.Solver.Correct.abs_le_of_derivesEq`
([`Soundness.lean`](../SumOfSquaresSolver/Soundness.lean): sum-of-squares proofs from the system
apply to a correct output); the prover `SoS.Solver.exists_prover`
([`ProverMain.lean`](../SumOfSquaresSolver/ProverMain.lean)); and
`SoS.Solver.ProofData.IsProof.derives`, `SoS.Solver.ProofData.IsProof.derives_neg_one`,
`SoS.Solver.ProverCorrect.not_derives_neg_one`, and `SoS.Solver.Correct.eq_none_of_derives_neg_one`
([`ProverDecode.lean`](../SumOfSquaresSolver/ProverDecode.lean): the prover's output is a proof,
and refutations). It restates every definition of this repository that they use: those of
[`Spec.lean`](../SumOfSquaresSolver/Spec.lean), [`ProverSpec.lean`](../SumOfSquaresSolver/ProverSpec.lean),
[`ProverDecode.lean`](../SumOfSquaresSolver/ProverDecode.lean), and
[`Encoding.lean`](../SumOfSquaresSolver/Encoding.lean), and from the core library
pseudo-expectations, systems, positive semidefiniteness of functionals, coefficient norms, and
sum-of-squares proofs (`SoS.Derives`, `SoS.DerivesEq`). It imports Mathlib and one CSLib module,
`Cslib.Computability.Machines.Turing.MultiTape.Deterministic`, for Turing machines. cslib-frontier,
which the proof uses, is not needed. [`SolverSolution.lean`](SolverSolution.lean) imports the
solver. `lake comparator` checks that the solver proves exactly these statements, using only the
standard axioms.

The modules are `SolverChallenge` and `SolverSolution`, not `SoSChallenge` and `SoSSolution` as in
the root's [`Challenge/`](../../Challenge/README.md). The solver's workspace contains the root
package, and Lean looks up a module in the first directory of its search path that holds the
module's first name component. So these modules must not be named `SoSChallenge` or
`SoSChallenge.…`, nor `SoSSolution`.

## What is certified

For each name in `theorem_names` of [`comparator.json`](comparator.json), `lake comparator` checks
three things:

* The solver declares a theorem of that name whose statement is the one in
  `SolverChallenge.lean`. Every constant the statement uses, recursively through the types and
  values of definitions, must be the same constant in both, value included.
* The proof uses no axioms beyond `propext`, `Quot.sound`, and `Classical.choice`.
* Lean's kernel accepts the proof, replayed from an export.

Besides the nine theorems, `theorem_names` has three theorems that the definitions use. The encodings
are embeddings `α ↪ List Bool`, so their values contain proofs of injectivity, and the comparator
compares those proofs as well. For a theorem in `theorem_names` it compares only the statement and
checks the solver's proof. Proofs do not change what a definition means, so this certifies the
same thing. The three are:

* `SoS.Solver.Encoding.frame_append_inj`, a named lemma that `encPair` and `encList` use.
  `SolverChallenge.lean` states it with `sorry`.
* `SoS.Solver.Encoding.encInt._proof_3`, the injectivity proof of `encInt`, which Lean abstracts
  from the definition. `omega` creates a private auxiliary lemma inside it, and a private name of
  another module cannot be declared in a challenge. The challenge copies the definition unchanged,
  so its abstracted proof has the same name and statement; only its proof is not compared.
* `SoS.Solver.GramTerm.gram._proof_2`, the bound on the index of an exponent vector in
  `SoS.Solver.GramTerm.gram`, which Lean abstracts from the definition in the same way.

The other proofs inside the encodings (`encList`, `encNat`, `encRat`, `encOption`) are copied with
the definitions, and the comparator checks that they are the same terms.

## What a reader must trust

* Lean (toolchain `leanprover/lean4:v4.37.0-rc1`), with its kernel and its `lake comparator`.
* Mathlib, at the commit in [`lake-manifest.json`](../lake-manifest.json)
  (`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`).
* CSLib, at the commit in the manifest (`5d861be63267a0680e6123f6a0e90a56b4c9fc22`). Its machine
  model is what makes "a Turing machine computes the solver" mean what it should. The statements
  rest on these definitions (and the constructors and projections of its structures), and on
  nothing else from CSLib:
  * `Turing.MultiTapeTM.ComputableInTimeAndSpace`: some deterministic machine, with `k` work tapes,
    the binary alphabet, and finitely many states, computes `f`, from `encIn a` to `encOut (f a)`,
    within the time bound `t a` and the space bound `s a`. Its parts are
    `Turing.MultiTapeTM.ComputesFunInTimeAndSpace`, `Turing.MultiTapeTM.ComputesInTimeAndSpace`,
    `Turing.MultiTapeTM.Computes`, `Turing.MultiTapeTM.runFrom`, and `Turing.MultiTapeTM.step`
    (`Deterministic.lean`).
  * `Turing.MultiTapeTM`: a nondeterministic machine `Turing.MultiTapeNTM` that is deterministic
    (`Turing.MultiTapeNTM.IsDeterministic`, `Turing.MultiTapeTM.toMultiTapeNTM`).
  * `Turing.MultiTapeNTM` and its runs: `Tr`, `q₀`, `Step`, `stepRel`, `initCfg`,
    `ComputationPath` (with `time` and `toRunPath`), `RunPath` (with `time`), and `RunsInTime`
    (`Nondeterministic.lean`); `RunsInSpace`, `ComputationPath.space`, `RunPath.space`,
    `RunPath.spaceUsedByTape`, and `RunPath.visitedByTapeHead` (`Space.lean`).
  * Configurations and actions: `Turing.Cfg` (with `init`, `state`, `inputPos`, `inputSymbol`,
    `workTapes`, `workTapePos`, `workTapeSymbols`, `output`, and `Halted`), `Turing.Action` (with
    `apply`, `state`, `inputTape`, `workTapes`, and `output`), and `Turing.moveInputPos`
    (`Configuration.lean`).

  All are in `Cslib/Computability/Machines/Turing/MultiTape/`. The list is
  `allowed_module_constants` in [`generated.json`](generated.json).
* `SolverChallenge.lean`: that its definitions mean what their docstrings say. The specification
  is the module documentation of [`Spec.lean`](../SumOfSquaresSolver/Spec.lean) and
  [`ProverSpec.lean`](../SumOfSquaresSolver/ProverSpec.lean).

As for the core's challenge (see [Challenge/README.md](../../Challenge/README.md)), the reading
must account for docstrings, notations and instances in scope, and Lean's total versions of partial
operations, which the comparator does not compare. Given these, no proof needs to be read: the core
library, the solver, and cslib-frontier are checked by the comparator.

## Status

As of 2026-12-01, for the current statement file (the nine theorems of the solver and the
prover): **passed in full.** `lake comparator` (macOS, unsandboxed, from the built files:
`run-comparator.sh solver --from-oleans --paranoid`) accepted the solver, with the statements, the
axioms, and the kernel replay, and printed `Your solution is okay!`. With `--paranoid`, every
external checker bundled with Lean also accepted the exported closure of 47,809 declarations. The
run took 3.8 minutes. The comparator workflow on GitHub Actions
(`.github/workflows/comparator.yml`) also passed, on 2026-11-30, from the built files; it does not
run this challenge in the sandbox (see below). On 2026-11-17 an earlier version, with the two
theorems of the algorithm, had also passed on its own build and export. The quick check below
passes too: the 12 statements (the nine theorems and three that the definitions use) and the
13,527 constants they use agree.

## Workflow

**During development.** Compile as usual (`cd solver && lake build`). After a change to the
specification or to a definition it uses, regenerate the challenge and run the quick check, from
the repository root:

```sh
python3 scripts/challenge/generate.py solver
scripts/challenge/check.sh solver
```

Neither command replays proofs or rebuilds a library module. `check.sh` checks that the nine
theorems are in `SolverChallenge.lean` and `comparator.json`, builds the module `SolverChallenge`
(it imports only Mathlib and the CSLib module), and runs `Compare.lean` against the built solver:

```sh
cd solver && lake env lean --run ../scripts/challenge/Compare.lean SolverChallenge SumOfSquaresSolver Challenge/comparator.json
```

**Before publication.** Run the full comparator, kernel replay included:

```sh
(cd solver && lake build && lake build SolverChallenge)
scripts/challenge/run-comparator.sh solver
```

This runs `lake comparator --config Challenge/comparator.json` in `solver/`. As for the root
challenge, on macOS there is no `bwrap` and the script passes `--inadvisably-no-sandbox`. The
build of the solution then runs as an ordinary process on this machine: fine for this repository's
own code, but not for untrusted code. `--from-oleans` judges exports of the built modules and
builds nothing.

On Linux the sandbox cannot build this package, so judge it there with `--from-oleans`. The
sandbox hides the home directory and binds back only the package directory, `solver/`, with only
`solver/.lake` writable, while this package reaches outside it, to the core package
(`path = ".."`) and to the shared `../.lake/packages`. On GitHub's Ubuntu runners (2026-11-30),
from a checkout in the home directory, Lake did not find the core package. From a checkout
elsewhere the sandbox saw both, read-only, but the build stopped: cslib-frontier enables Lake's
artifact cache, and saving its outputs to that cache changes the permissions of files in
`../.lake/packages`. With `--from-oleans` the comparator still compares the statements, checks the
axioms, and replays the proofs in Lean's kernel; only the build runs outside the sandbox, which is
fine for this repository's own code.

See [`Challenge/README.md`](../../Challenge/README.md) for how the generator works. The solver's
run differs in three ways. The CSLib module counts as trusted, together with what it imports. The
imports cover only the files of the copied definitions, since two of the statements' own files,
`Main.lean` and `ProverMain.lean`, import the whole proof. And theorems that definitions use become theorem targets, as
above.
