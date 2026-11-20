# Sum of squares in Lean

A Lean 4 library for the sum-of-squares (SoS) method as it is used in algorithm design: SoS proofs
with explicit degrees and sizes, pseudo-expectations and soundness, a toolkit of 82 classical facts
in SoS form, and the SoS algorithm on Turing machines. The toolkit is written up in
[toolkit.pdf](docs/toolkit.pdf), with the sources of each fact and an appendix on which parameters
are optimal. Every theorem the writeup cites is checked by `lake comparator` against one statement
file that imports only Mathlib (see [Verification](#verification)).

There are two packages:

* **`sum-of-squares`** (this directory, library `SumOfSquares`): the framework and the toolkit. It
  requires only Mathlib.
* **`sum-of-squares-solver`** ([`solver/`](solver/), library `SumOfSquaresSolver`): the SoS
  algorithm on Turing machines. It requires the first package and
  [complexitylib](https://github.com/cslib-community/complexitylib), the complexity-theory library
  of the [CSLib](https://www.cslib.io/) community.

## Contents

**The framework.** Sums of squares, SoS proofs and their calculus, pseudo-expectations, exact and
approximate soundness, and Cauchy–Schwarz, Hölder and reweighting for pseudo-expectations.

**The toolkit** ([SumOfSquares/Toolkit/](SumOfSquares/Toolkit/)). Facts in one canonical form,
`SoS.Derives A k q Z g`: from the constraints `A`, in degree `k`, with at most `q` hypotheses in
each term of the proof, and with size `Z`. They compose by substitution, and the size gives
approximate soundness for the algorithm's output. By area, as in the writeup:

* **Inequalities:** Jensen's inequality for SoS-convex polynomials, power means, Cauchy–Schwarz,
  Hölder, AM–GM, Lyapunov's inequality, Minkowski's inequality for the geometric mean; Newton's,
  Maclaurin's and Muirhead's inequalities; powers and cancellation; bounds on the unit ball; the
  determinant inequalities of Hadamard, Fischer and Koteljanskii.
* **Nonnegativity:** nonnegative quadratics, eigenvalue and bilinear form bounds, the S-lemma;
  univariate polynomials and binary forms; nonnegative coefficients and Pólya's theorem; Reznick's
  uniform denominators; exact duality with explicit sizes for systems with a strictly feasible
  pseudo-expectation, also with no constraints, on the cube and on the sphere.
* **The hypercube:** completeness, powers of sums of Boolean variables; Nesterov's `π/2` theorem,
  Goemans–Williamson and Grothendieck's inequality (Krivine's constant) in degree 2; the Poincaré
  inequality, hypercontractivity, Bonami's lemma, reverse hypercontractivity, small-set expansion,
  the level-`k` inequality and Chang's lemma, FKN, KKL (which gives Friedgut's junta theorem),
  Kindler–Safra, and Majority is Stablest (for two functions and any means, in explicit degree).
* **Product spaces:** the Efron–Stein inequality, hypercontractivity with derivatives and global
  hypercontractivity.
* **Gaussian space:** hypercontractivity, Bonami's lemma with an explicit certificate, reverse
  hypercontractivity and the Poincaré inequality.
* **Distributions:** moment comparison for products (with Khintchine's inequality for independent
  symmetric variables with moments at most Gaussian, and the domination of moments on the
  hypercube by those on Gaussian space), Rosenthal's inequality, Bonami's lemma for product laws
  and the invariance principle for moments; moment bounds for Poincaré distributions and for
  polynomials of them, with the Poincaré inequality in `L^{2t}`; and, with explicit constants,
  moment bounds for subgaussian distributions and anti-concentration certificates for the Gaussian,
  for products of subgaussian marginals with a Poincaré inequality (such as the solid cube), for
  strongly log-concave distributions, and for isotropic log-concave distributions with a Poincaré
  constant `P`, such as products of log-concave distributions (dimension-free, by Stein
  interpolation on conditioned pseudo-expectations).
* **Graphs:** the Lovász theta bound (with Hoffman's ratio bound) and the theta bound for
  colorings; completeness on independent sets in degree `max(2α(G), deg g)`, with
  `∑ᵢ wᵢ ≤ α(G)` in degree about `α(G)`; small-set expansion from hypercontractivity.

**The algorithm** (`SoS.Solver.exists_solver`, stated in
[solver/SumOfSquaresSolver/Spec.lean](solver/SumOfSquaresSolver/Spec.lean)). One multitape Turing
machine for systems of polynomial inequalities and equalities with an explicit ball constraint.
Given such a system, an even degree `ℓ ≥ 2`, a linear objective to minimize and accuracies
`η, γ > 0`, it either outputs the pseudo-moments of a degree-`ℓ` pseudo-expectation that satisfies
the system up to `η + γ` and whose objective is at most `γ` more than that of every
pseudo-expectation satisfying it up to `η`, or reports that no degree-`ℓ` pseudo-expectation
satisfies the system up to `η`. It runs in time `n^{O(ℓ)}` for a problem of `poly(n)` bits, and
polynomial in the bit lengths of `η` and `γ`; [solver/README.md](solver/README.md) gives the exact
bound. `SoS.Solver.exists_solver_quadratic` also allows the convex quadratic objectives
`Ẽ[q₀] + ∑ⱼ Ẽ[qⱼ]²`.

## Verification

* **One file to trust.** [Challenge/SoSChallenge.lean](Challenge/SoSChallenge.lean) imports only
  Mathlib. It restates every definition that the 135 theorems cited in the writeup use, then each
  of these theorems with `sorry`. `lake comparator` checks that the library proves exactly these
  statements, with these definitions, using only the standard axioms, and replays the proofs
  through Lean's kernel. A reader who trusts Lean, Mathlib and this file can trust the cited
  theorems without reading the library; see [Challenge/README.md](Challenge/README.md).
* **The solver** has its own challenge, for its two theorems, in
  [solver/Challenge/](solver/Challenge/).
* **Status:** both passed in full on 2026-11-20, kernel replay included.
* **Axioms:** everything in both packages is proved with only `propext`, `Classical.choice` and
  `Quot.sound`.
* **Sources:** each fact's provenance is written once, at the end of the docstring of its Lean
  theorem: `Known; …` (an SoS proof is in the literature), `Extends [X] (what X proves): …` or
  `No SoS source found; …` (with the classical source), with keys from
  [docs/references.bib](docs/references.bib). `scripts/writeup/sources.py` copies these lines into
  the writeup and writes its bibliography.

## Using the packages

In the `lakefile.toml` of a Lake project, for the core and the toolkit:

```toml
[[require]]
name = "sum-of-squares"
git = "https://github.com/raresbuhai/sos-lean"
rev = "main"
```

and for the solver, which brings the core with it:

```toml
[[require]]
name = "sum-of-squares-solver"
git = "https://github.com/raresbuhai/sos-lean"
rev = "main"
subDir = "solver"
```

The project needs the same Lean toolchain, [lean-toolchain](lean-toolchain) (currently the release
candidate `leanprover/lean4:v4.36.0-rc2`), and the same Mathlib commit. Mathlib is pinned to the
commit that complexitylib uses, so both packages build against one Mathlib;
[lakefile.toml](lakefile.toml) describes how to upgrade them together. If a project requires both
packages, the core comes from its own requirement, so give both the same `rev`.

## Building and checking

```sh
scripts/get-cache.sh                        # prebuilt Mathlib, and complexitylib for the solver
lake build                                  # the core and the toolkit
(cd solver && lake build)                   # the solver
```

The checks of [Verification](#verification), after building:

```sh
scripts/challenge/check.sh root             # quick: the cited statements match (about a minute)
scripts/challenge/check.sh solver
scripts/challenge/run-comparator.sh root    # the full comparator, kernel replay included
scripts/challenge/run-comparator.sh solver  # (about 6 and 2 minutes)
```

After a change to a cited statement or to a definition it uses, regenerate the challenge with
`python3 scripts/challenge/generate.py root` (or `solver`). On macOS the comparator runs without a
sandbox; [Challenge/README.md](Challenge/README.md) describes the sandboxed run on Linux and in CI.

The writeup:

```sh
python3 scripts/writeup/sources.py          # the Source lines and the bibliography of toolkit.tex
(cd docs && latexmk -pdf toolkit.tex)       # toolkit.pdf
```

## Layout

[SumOfSquares/README.md](SumOfSquares/README.md) describes the design of the core and the
toolkit, and [solver/README.md](solver/README.md) that of the solver; both list every file.

```
lakefile.toml                 the core package
SumOfSquares.lean             imports the core and the toolkit
SumOfSquares/
  README.md                   design notes and a map of the files
  Proof.lean, Soundness.lean, … the framework
  Finset.lean, MvPolynomial.lean, … general lemmas that Mathlib lacks
  LogConcave/, Conditioning/, … analysis and probability that the toolkit's proofs use
  Toolkit/                    SoS proofs of classical inequalities
Challenge/                    the theorems toolkit.pdf cites, for `lake comparator`
docs/
  toolkit.tex, toolkit.pdf    the writeup, with the Tightness appendix
  references.bib              the literature cited by the toolkit (docstrings and writeup)
  references.tex              its bibliography, written by scripts/writeup/sources.py
Imported/
  TauCeti/                    files copied from TauCeti: Gaussian moments, integration by parts
  OAI/                        a file copied from OpenAI's library: Borell's Gaussian function
solver/
  lakefile.toml, lean-toolchain  the solver package, sharing the root's `.lake/packages`
  README.md                   design notes and a map of the files
  SumOfSquaresSolver.lean     imports the solver
  SumOfSquaresSolver/
    Spec.lean                 the specification of the algorithm
    Algorithm/                the algorithm on Turing machines, and its proof
    Encoding.lean             encodings as bit strings
    PolyTime/Rat.lean         rational arithmetic in polynomial time
    Ellipsoid.lean            the ellipsoid method with rounding
    Moments.lean, Lifted.lean, … the algorithm stated mathematically
  Challenge/                  the solver's statements, for `lake comparator`
scripts/
  get-cache.sh                downloads prebuilt dependencies
  challenge/                  generates the challenges and checks them against the library
  writeup/                    writes the writeup's provenance lines and bibliography
```

## License

Apache-2.0, see [LICENSE](LICENSE). The files copied into `Imported/TauCeti` and `Imported/OAI` are
Apache-2.0 as well and keep their own `LICENSE` and notices.

*Written and formalized with Claude (Anthropic) and GPT (OpenAI).*
