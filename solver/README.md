# Sum of squares: the solver

The sum-of-squares algorithm on multitape Turing machines, stated in
[Spec.lean](SumOfSquaresSolver/Spec.lean) as `SoS.Solver.SolverExists` and proved as
`SoS.Solver.exists_solver` ([Main.lean](SumOfSquaresSolver/Main.lean)).
[Spec.lean](SumOfSquaresSolver/Spec.lean) and [Encoding.lean](SumOfSquaresSolver/Encoding.lean),
with the core definitions they use (pseudo-expectations, systems, coefficient norms) and CSLib's
Turing machines, are all a reader needs to check for the algorithm, and the core's proofs
(`SoS.Derives`, `SoS.DerivesEq`) for the application of proofs to its output;
[Challenge/SolverChallenge.lean](Challenge/SolverChallenge.lean) restates all of them. It is a
function, computed by one Turing machine, for systems of polynomial inequalities and equalities with an explicit ball
constraint. Given such a system, an even degree `ℓ ≥ 2`, a linear objective to minimize, and
accuracies `η, γ > 0`, it either outputs the pseudo-moments of a degree-`ℓ` pseudo-expectation that
satisfies the system up to `η + γ` and whose objective is at most `γ` more than that of every
degree-`ℓ` pseudo-expectation satisfying it up to `η`, or reports that no degree-`ℓ` pseudo-expectation
satisfies the system up to `η`. It runs in time `(|P| + 2)^{C(ℓ+1)} (|η, γ| + 2)^C` for a constant
`C`, where `|P|` and `|η, γ|` are the bit lengths of the problem and of the accuracies: `n^{O(ℓ)}`
for a problem of `poly(n)` bits, and polynomial in the bit lengths of `η` and `γ` (polylogarithmic
in `1/η` and `1/γ` for accuracies such as `2^{-k}`). `SoS.Solver.exists_solver_quadratic`
(`SoS.Solver.SolverExistsQuadratic`) also allows the convex quadratic
objectives `Ẽ[q₀] + ∑ⱼ Ẽ[qⱼ]²`.

A second machine finds SoS proofs, stated in [ProverSpec.lean](SumOfSquaresSolver/ProverSpec.lean)
as `SoS.Solver.ProverExists` and proved as `SoS.Solver.exists_prover`
([ProverMain.lean](SumOfSquaresSolver/ProverMain.lean)). Its input is that of the solver, with the
linear objective `g` as the target and a size `Z` and a slack `ε > 0` in the place of `(η, γ)`, and
it runs within the same time bound. It either outputs a degree-`ℓ` proof of `g + ε ≥ 0` from the
system, as rational positive semidefinite Gram matrices and multipliers of the equalities with an
exact identity (`SoS.Solver.ProofData.IsProof`), or reports that the system has no degree-`ℓ` proof
of `g ≥ 0` of size at most `Z`. The proof data are a proof in the sense of the core
(`SoS.Solver.ProofData.IsProof.derives`), and for `g = -1` the prover finds refutations.

This package requires the core library ([`SumOfSquares`](../SumOfSquares/README.md), from the
root of this repository), for systems, pseudo-expectations, and their satisfaction, and
[cslib-frontier](https://github.com/cslib-community/cslib-frontier), the frontier formalization
library for [CSLib](https://www.cslib.io/), for Turing machines and their running times; its
`polytime` tactic proves ordinary Lean functions polynomial-time on multitape Turing machines.
The guarantee is stated with the core's `SoS.PseudoExpectation.ApproxSatisfies`, so SoS proofs
from the core and the toolkit apply to the output through approximate soundness
(`SoS.Solver.Correct.neg_le_of_derives`, `SoS.Solver.Correct.abs_le_of_derivesEq`). All of the
solver's declarations are in the namespace `SoS.Solver`.

| File | Contents |
| --- | --- |
| [Spec.lean](SumOfSquaresSolver/Spec.lean) | The specification of the algorithm, with the headline statements `SoS.Solver.SolverExists` and `SoS.Solver.SolverExistsQuadratic`: for a system of inequalities and equalities with a ball constraint, an approximately optimal, approximately satisfying degree-`ℓ` pseudo-expectation, or a report that none satisfies the system up to `η`, computed by a Turing machine in time `n^O(ℓ)`; proved in [Main.lean](SumOfSquaresSolver/Main.lean) |
| [Encoding.lean](SumOfSquaresSolver/Encoding.lean) | Encodings as bit strings, for the statement of the algorithm: frames, pairs, lists, options, natural numbers in binary, integers, rationals; by definition those of cslib-frontier |
| [PolyTime/Rat.lean](SumOfSquaresSolver/PolyTime/Rat.lean) | Rational arithmetic in polynomial time over `SoS.Solver.Encoding.encRat`: `+ - * ⁻¹ /`, `≤ <`, casts, floor, squares, `min`, `max`, `\|·\|`, `2^k`, sums and products of lists |
| [Ellipsoid.lean](SumOfSquaresSolver/Ellipsoid.lean) | The ellipsoid method with rounding, and its guarantee `SoS.Solver.Ellipsoid.exists_feasible_le` |
| [ListSystem.lean](SumOfSquaresSolver/ListSystem.lean) | The solver's form of the inequalities: a list, its products over sets of indices, and its approximate satisfaction, which is equivalent to approximate satisfaction of the corresponding system when no inequality is listed twice |
| [Moments.lean](SumOfSquaresSolver/Moments.lean) | Moments and Riesz functionals; pseudo-expectations from their moments; approximate satisfaction as a semidefinite condition (distance to a positive semidefinite moment sequence, by cone duality); constant inequalities; equalities as a norm bound (`abs_apply_le_iff`) |
| [GridMoments.lean](SumOfSquaresSolver/GridMoments.lean) | The uniform distribution on the grid `{0, …, d}ⁿ`: rational moments, and a moment matrix with smallest eigenvalue at least an explicit `λ > 0` (by interpolation with the inverse Vandermonde matrix) |
| [Lifted.lean](SumOfSquaresSolver/Lifted.lean) | The algorithm stated mathematically: the set it searches (moments and auxiliary sequences, relaxed by `τ` and boxed), the lift of every competitor into it, a ball around every lift, the Lipschitz objective, and the output after mixing with the grid moments |
| [PDTest.lean](SumOfSquaresSolver/PDTest.lean) | An exact positive definiteness test by determinants and adjugates, which otherwise returns a witness `v ≠ 0` with `vᵀAv ≤ 0`; it commutes with sign-preserving ring maps such as `ℤ → ℝ` |
| [Separation.lean](SumOfSquaresSolver/Separation.lean) | Moment matrices (`MinEigGE` is `M + τI ⪰ 0`), the gradients of moment functionals, and a valid cut for every failed test: box, positive semidefiniteness of the moments and of each auxiliary sequence, distance, equality; the objective cut |
| [Algorithm/](SumOfSquaresSolver/Algorithm/) | The algorithm on lists of rationals, its polynomial-time certificates, and its correctness (see [Proving the solver](#proving-the-solver)) |
| [Main.lean](SumOfSquaresSolver/Main.lean) | The headline theorems `SoS.Solver.exists_solver` and `SoS.Solver.exists_solver_quadratic`, the statements of [Spec.lean](SumOfSquaresSolver/Spec.lean) |
| [ProverSpec.lean](SumOfSquaresSolver/ProverSpec.lean) | The specification of the prover: proof data (Gram terms `(S, (m_a), Q)` and multipliers), `SoS.Solver.ProofData.IsProof`, the correct outputs `SoS.Solver.ProverCorrect`, and the headline statement `SoS.Solver.ProverExists`; proved in [ProverMain.lean](SumOfSquaresSolver/ProverMain.lean) |
| [ProverDecode.lean](SumOfSquaresSolver/ProverDecode.lean) | Proof data are proofs: `SoS.Derives` in degree `ℓ`, with the largest `\|S\|` hypotheses in each term and the certificate's size (`SoS.Solver.ProofData.IsProof.derives`, by `SoS.isSumSq_kernel`); refutations (`SoS.Solver.ProofData.IsProof.derives_neg_one`, `SoS.Solver.ProverCorrect.not_derives_neg_one`); a refutation of size `Z` with `(η + γ) Z < 1` forces the solver's output none (`SoS.Solver.Correct.eq_none_of_derives_neg_one`) |
| [ProverMain.lean](SumOfSquaresSolver/ProverMain.lean) | The headline theorem `SoS.Solver.exists_prover`, the statement of [ProverSpec.lean](SumOfSquaresSolver/ProverSpec.lean) |
| [Soundness.lean](SumOfSquaresSolver/Soundness.lean) | SoS proofs applied to the output: if the system proves `g ≥ 0` in degree `k ≤ ℓ` with size `Z`, a correct output `M` has `∑_α g_α M_α ≥ -(η + γ) Z` (`SoS.Solver.Correct.neg_le_of_derives`); for a derived equality `b = 0`, `\|∑_α b_α M_α\| ≤ (η + γ) Z` (`SoS.Solver.Correct.abs_le_of_derivesEq`) |

## Proving the solver

`SoS.Solver.exists_solver` is proved in the parts below. The method is the standard one (Shor, Nesterov,
Parrilo, Lasserre; the ellipsoid method of Grötschel–Lovász–Schrijver), but its bit complexity is
subtle [O'Donnell 2017; Raghavendra–Weitz 2017; Gribling–Polak–Slot 2023], and we found no source that writes out a
complete proof of this version, so the parts assemble one.

| Files | Content |
| --- | --- |
| [Moments.lean](SumOfSquaresSolver/Moments.lean) | The moment formulation. Approximate satisfaction of each set `S` of nonconstant inequalities is a semidefinite condition on the moments `y`, with an auxiliary moment sequence `w_S`. Approximate satisfaction of an equality `h` is the Euclidean-norm condition `∑_α Ẽ[xᵅ h]² ≤ (η ‖h‖₂)²` over the monomials of degree at most `ℓ - deg h`, by Cauchy–Schwarz (`abs_apply_le_iff`). So the algorithm optimizes over a convex set described by semidefinite and Euclidean-norm constraints. The explicit ball constraint bounds that set. |
| [GridMoments.lean](SumOfSquaresSolver/GridMoments.lean) | A distribution with a well-conditioned moment matrix: uniform on the grid `{0, …, ℓ / 2}ⁿ`, with smallest eigenvalue at least `λ`, `log (1/λ) = O(n ℓ² log ℓ + ℓ log n)`. Mixing it in makes the output exactly positive semidefinite (`SoS.Solver.MinEigGE.isPosSemidef_add_smul`), and it converts the algorithm's slack into the distances of the moment formulation. Its moments are products of power sums, so the algorithm computes them without listing the grid. |
| [Ellipsoid.lean](SumOfSquaresSolver/Ellipsoid.lean) | The ellipsoid method with rounding: the step with slack `σ = 1/(4n)` that absorbs entrywise rounding errors `δ`, containment of the half-ellipsoid, `det` shrinking by `1 - 3σ/4` per step (via monotonicity of `det` in the Loewner order), eigenvalue bounds `λ/4^k ≤ P_k ≤ 2^k Λ`, and the iteration. Ellipsoids are defined by `(uᵀ(x - c))² ≤ uᵀPu`, so no inverses appear. |
| [Lifted.lean](SumOfSquaresSolver/Lifted.lean) | The algorithm, mathematically, with `SoS.Solver.Ellipsoid.exists_feasible_le`. The set `InSet A H ℓ η τ R`: moment matrices `⪰ -τ`, localized moments within `η ∏ ‖fᵢ‖₂` of auxiliary sequences, the localized moments `Ẽ[xᵅ h]` of each equality `h ∈ H` within `η ‖h‖₂` of `0`, coordinates at most `R`. Every competitor lifts into it with `τ = 0` (`exists_lift`); everything within `ρ` of a lift is in the relaxed set with `η + γ/2` and `τ = ρ (n + 1)^ℓ` (`mem_of_near`); the objective is Lipschitz (`abs_obj_sub_le`); the ellipsoid method with objective cuts finds a feasible center at least as good as any point with a ball around it; mixing that center with the grid moments gives an exact pseudo-expectation satisfying the constraints up to `η + γ` (`output`) with almost the same objective (`abs_obj_mix_sub_le`). |
| [PDTest.lean](SumOfSquaresSolver/PDTest.lean), [Separation.lean](SumOfSquaresSolver/Separation.lean) | The separation oracle. Positive definiteness of `M + τI` is tested by peeling off the last row: with `d = det B`, `u = adj(B) b`, `s = c d - bᵀu`, either `s ≤ 0` and `(-u, d)` is a witness, or `d² vᵀAv = (dw + yu)ᵀB(dw + yu) + d s y²` shows `A` positive definite. Only determinants and adjugates are computed, so numbers stay as large as minors. Each failed test gives a cut (`validAnswer_of_box`, `validAnswer_of_psd`, `validAnswer_of_psd_aux`, `validAnswer_of_dist`, `validAnswer_of_eq`), passing all tests certifies membership (`validAnswer_none`), and the objective is cut by its gradient (`objective_cut`). Points are declared feasible for `τ` and cuts keep the set for `τ/2`; `SoS.Solver.Ellipsoid.exists_feasible_le` allows this. |
| [Algorithm/](SumOfSquaresSolver/Algorithm/) | Turing machines, through cslib-frontier's polynomial-time calculus (plain Lean functions on `ℕ`, `ℤ`, `ℚ`, and lists, certified by `fun_prop` and explicit combinators, folds and iterations with size bounds). See [below](#turing-machines-in-detail). |
| [Algorithm/Budget.lean](SumOfSquaresSolver/Algorithm/Budget.lean) | For a valid problem, every budget `L` that suffices (`BudgetOK`: it covers the monomials and the products of inequalities, e.g. `L ≥ (n + m + 2)^(ℓ + 1)` and `L ≥ (\|P\| + 2)^min(m, ℓ)` for `n` variables and `m` inequalities by `budgetOK_of_le`, and `SoS.Solver.budget`) cuts nothing (`ctx_eq_of_budget`) |
| [Algorithm/Parameters.lean](SumOfSquaresSolver/Algorithm/Parameters.lean), [Algorithm/Sizes.lean](SumOfSquaresSolver/Algorithm/Sizes.lean) | Every quantity of the argument lies between `2^-Z` and `2^(Z²)` for the size `Z = \|x\| + L + 4`. The parameters are powers of `2`: `R = 2^(3Z²+1)`, `τ = 2^(-16Z⁴)`, `t = 2^(-8Z²)`, the starting ball `s = 2^(8Z²)`, the ball radius `ρ = 2^(-32Z⁴)` around each lifted competitor, `K = 6N²(64Z⁴ + 8Z² + 1)` steps, precision `2^-(2K + 3N + 16)`, and clamp `2^(2K + 1 + 8Z²)`; `Parameters.lean` proves the inequalities between them, as facts about real numbers |
| [Algorithm/Correct.lean](SumOfSquaresSolver/Algorithm/Correct.lean) | Assembly: a correct answer for every budget that suffices (`core_correct_of_budget`). `SoS.Solver.Ellipsoid.exists_feasible_le` runs on the algorithm's own trajectory (`exists_good`); its steps may assume the eigenvalue and drift bounds at their start, which show that the clamps never act. The competitors satisfy the system as a set, hence the list of inequalities, which has no repetitions. If there is a competitor, a center is declared feasible, so declaring none feasible reports infeasibility correctly (`not_found`); otherwise the best center (`best_good`), mixed with the grid moments, is the output (`core_correct`). |

### Turing machines in detail

The algorithm is a function `core (x, L)` of the input and a *budget* `L` in unary: every loop
runs at most `L` times, every list is cut at length `L`, and every number is clamped to `poly(L)`
bits. Then `core` is polynomial-time on all inputs, and with the budget `(|P| + 2)^(ℓ + 1)` none
of the cuts happens, so it computes the true answer.

| Files | Content |
| --- | --- |
| [Algorithm/Padding.lean](SumOfSquaresSolver/Algorithm/Padding.lean) | The budget: if `core` is polynomial-time, then `x ↦ core (x, (\|P\| + 2)^(ℓ + 1))` runs within `timeBound C` (`SoS.Solver.exists_computableInTimeAndSpace_of_budget`). The budget is written in unary in time polynomial in itself. |
| [PolyTime/Rat.lean](SumOfSquaresSolver/PolyTime/Rat.lean) | Rational arithmetic: `+ - * ⁻¹ /`, `≤ <`, casts, floor, squares, `min`, `max`, `\|·\|`, `2^k`, and sums and products of lists (over the common denominator `∏ dᵢ`, so that only integer arithmetic is iterated), as `fun_prop` rules over `SoS.Solver.Encoding.encRat`. |
| [Algorithm/PDTestRows.lean](SumOfSquaresSolver/Algorithm/PDTestRows.lean), [Algorithm/PDTestRat.lean](SumOfSquaresSolver/Algorithm/PDTestRat.lean) | The positive definiteness test on lists. `PDTest.test_eq_find` unrolls the recursive test: it stops at the first leading block with `s ≤ 0`. [Algorithm/PDTestRows.lean](SumOfSquaresSolver/Algorithm/PDTestRows.lean) computes that on integer matrices with cslib-frontier's polynomial-time determinant `Cslib.Circuits.Rational.detRows` and Cramer's rule, proves it equal to `PDTest.test`, correct, and polynomial-time; [Algorithm/PDTestRat.lean](SumOfSquaresSolver/Algorithm/PDTestRat.lean) runs it on rational matrices scaled by the product of their denominators. |
| [Algorithm/Monomials.lean](SumOfSquaresSolver/Algorithm/Monomials.lean), [Algorithm/RawPoly.lean](SumOfSquaresSolver/Algorithm/RawPoly.lean), [Algorithm/Coords.lean](SumOfSquaresSolver/Algorithm/Coords.lean) | Polynomials and coordinates. [Algorithm/Monomials.lean](SumOfSquaresSolver/Algorithm/Monomials.lean): the exponent vectors of length `n` and degree at most `D`, each once (`Mono.all`), at most `(n + 1)^D` of them, budgeted (`Mono.allB`). [Algorithm/RawPoly.lean](SumOfSquaresSolver/Algorithm/RawPoly.lean): coefficients, degrees (capped at `ℓ + 1`, since exponents are binary), Riesz functionals and squared norms of raw polynomials term by term, shifts, and products of constraints as budgeted lists of one term from each factor (`sectB`), so that rational sizes only add. [Algorithm/Coords.lean](SumOfSquaresSolver/Algorithm/Coords.lean): sets of constraints as indicator vectors, the coordinate list and its equivalence with `Lifted.Coord`, the moments of a point, and cuts as sparse vectors made dense. |
| [Algorithm/Oracle.lean](SumOfSquaresSolver/Algorithm/Oracle.lean) | The oracle on lists. Every test gives a list of cuts, empty if it passes; the oracle declares the center feasible exactly when there is none. Every cut is valid (`validAnswer_of_mem_cuts`), no cut means the center is in the set (`inSet_of_cuts_eq_nil`), and the objective cut keeps the better points (`oracle_spec`). |
| [Algorithm/Loop.lean](SumOfSquaresSolver/Algorithm/Loop.lean) | The ellipsoid loop. The step avoids `√(aᵀPa)` by `(Pa)ᵢ/√(aᵀPa) = sign((Pa)ᵢ) √((Pa)ᵢ²/aᵀPa)`, with an integer square root; every number is rounded down to a multiple of `2^-p` and clamped. The step is within `2/2^p` of the exact one when the clamps do not act (`stepL_spec`), and keeps the shape symmetric. The loop remembers the best center declared feasible (`best_spec`); [Ellipsoid.lean](SumOfSquaresSolver/Ellipsoid.lean) bounds the step (`abs_stepCenter_sub_le`, `abs_stepShape_le`). |
| [Algorithm/Core.lean](SumOfSquaresSolver/Algorithm/Core.lean), [Algorithm/PolyTime/](SumOfSquaresSolver/Algorithm/PolyTime/), [Algorithm/PolyTime.lean](SumOfSquaresSolver/Algorithm/PolyTime.lean) | `core` and its certificates: for coordinates and sparse vectors (`PolyTime/Coords.lean`), the oracle (`PolyTime/Oracle.lean`), the loop (`PolyTime/Loop.lean`), and the setup and `core` itself (`core_polytime`, in `PolyTime.lean`). The loop's states stay small: every number is a multiple of `2^-p` at most `2^b` (`length_encState_le`). |

## Proving the prover

The prover reduces to the solver. A degree-`ℓ` proof from `A` is a family of positive
semidefinite Gram matrices and multipliers subject to linear equations, and a positive
semidefinite matrix is the second-moment matrix of a degree-`2` pseudo-expectation. So the prover
runs `core` on a problem `P'` of degree `2`, whose variables are the entries of the Gram vectors
and of the multipliers, with one equation per coefficient of the identity
`∑ s_S ∏ A_i + ∑ r_j h_j = g + ε - μ ∑_β x^(2β)` and a ball constraint, and reads the proof off the
degree-`2` pseudo-moments. The constants (`μ = ε / 2^(4 Zx²)`, the ball `2^(64 Zx⁴)`, the accuracies)
are explicit, for the size `Zx = |x| + L + 4` of the solver's argument.

| Files | Content |
| --- | --- |
| [Prover/Defs.lean](SumOfSquaresSolver/Prover/Defs.lean) | Every computable piece, as a function of the input and the budget: the blocks of products and their exponent vectors, the variables, the problem `P'` (`reduced`), the accuracy, the budget of the inner run, the extraction of the output, and `proverCore` |
| [Prover/Semantics.lean](SumOfSquaresSolver/Prover/Semantics.lean) | What the pieces mean as real polynomials, for a valid problem and a budget that suffices: the blocks are the products of the solver, the equations of `P'` evaluate to the coefficients of the identity (`apply_hEq`), and the degrees |
| [Prover/Valid.lean](SumOfSquaresSolver/Prover/Valid.lean) | `P'` is valid and its budget suffices |
| [Prover/Ball.lean](SumOfSquaresSolver/Prover/Ball.lean) | From the ball constraint, `ε - μ ∑_β x^(2β) ≥ 0` with size `2ε`, which absorbs the solver's tolerance |
| [Prover/Gram.lean](SumOfSquaresSolver/Prover/Gram.lean) | A proof of size `Z'` as Gram matrices and multipliers, with trace and squared multipliers at most `(Z' + 1)² 2^(20 Zx⁴)` (by the grid moments of [GridMoments.lean](SumOfSquaresSolver/GridMoments.lean)) |
| [Prover/Lift.lean](SumOfSquaresSolver/Prover/Lift.lean) | A proof of `g ≥ 0` of size `Z` gives a degree-`2` pseudo-expectation that satisfies `P'` exactly, so the solver does not report none |
| [Prover/Spread.lean](SumOfSquaresSolver/Prover/Spread.lean), [Prover/Extract.lean](SumOfSquaresSolver/Prover/Extract.lean) | The output: the Gram matrices and multipliers read from the pseudo-moments, with the residual of the identity spread over the first Gram matrix and absorbed by `μ I` (diagonal dominance), so the identity holds exactly and every matrix is positive semidefinite (`extract_isProof`) |
| [Prover/PolyTime.lean](SumOfSquaresSolver/Prover/PolyTime.lean), [Prover/Correct.lean](SumOfSquaresSolver/Prover/Correct.lean) | Polynomial-time certificates of every piece and of `proverCore`, and its correctness for every budget that suffices |
