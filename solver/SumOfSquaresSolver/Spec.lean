module

public import SumOfSquares.PseudoExpectation
public import SumOfSquaresSolver.Encoding
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic

/-!
# The sum-of-squares algorithm

The specification of the algorithm that finds pseudo-expectations, stated for multitape Turing
machines (CSLib's `Turing.MultiTapeTM.ComputableInTimeAndSpace`). This file and
`SumOfSquaresSolver/Encoding.lean`, with the core definitions they use (pseudo-expectations,
systems, coefficient norms) and CSLib's Turing machines, are all a reader needs to check for the
algorithm: the theorems are stated here, as `SoS.Solver.SolverExists` for linear objectives and
`SoS.Solver.SolverExistsQuadratic` for the objectives below, and proved as
`SoS.Solver.exists_solver` and `SoS.Solver.exists_solver_quadratic` in
`SumOfSquaresSolver/Main.lean`. Sum-of-squares proofs applied to the output
(`SumOfSquaresSolver/Soundness.lean`) also use the core's proofs, `SoS.Derives` and
`SoS.DerivesEq`.

## What it computes

The input is a problem `(n, ℓ, (A, H), (q₀, [q₁, …, qₛ]))` and accuracies `η, γ > 0`. The problem
asks for a degree-`ℓ` pseudo-expectation `Ẽ` in `n` variables that satisfies the inequalities
`f ≥ 0` (`f ∈ A`) and the equalities `h = 0` (`h ∈ H`), the system `SoS.Solver.Problem.system`,
and minimizes `Ẽ[q₀] + ∑ⱼ Ẽ[qⱼ]²`. The standard case is a linear objective `Ẽ[q₀]`, with no `qⱼ`
(`SoS.Solver.Problem.IsLinear`); the squared terms add convex quadratic objectives such as
`‖Ẽ[x]‖²`. The output is either the pseudo-moments `Ẽ[xᵅ]`, `|α| ≤ ℓ`, as the polynomial
`∑_{|α| ≤ ℓ} Ẽ[xᵅ] xᵅ` (`SoS.Solver.HasMoments`), a list of terms with rational coefficients,
or `none`.

The guarantee (`SoS.Solver.Correct`):

* An output `some M` is the pseudo-moments of an exact degree-`ℓ` pseudo-expectation that
  satisfies the system up to `η + γ` (`SoS.PseudoExpectation.ApproxSatisfies`) and has objective
  at most `γ` more than every degree-`ℓ` pseudo-expectation that satisfies it up to `η`.
* The output `none` reports that no degree-`ℓ` pseudo-expectation satisfies the system up to `η`.

So the output is `some M` whenever some pseudo-expectation satisfies the system up to `η`
(`SoS.Solver.Correct.isSome`). The evaluation at a real point where the constraints hold is one:
it satisfies the system exactly (`SoS.PseudoExpectation.satisfies_ofPoint`), hence up to every
`η ≥ 0` (`SoS.PseudoExpectation.Satisfies.approxSatisfies`,
`SoS.PseudoExpectation.ApproxSatisfies.weaken`). Conversely, `none` shows that the constraints
have no common real solution.

The two accuracies make approximate optimality usable. A convex combination of the output with a
true solution satisfies the system up to `(1 - λ)(η + γ)`, which is at most `η` when
`λ ≥ γ / (η + γ)`; so it is a valid competitor.

## On which problems

`SoS.Solver.Problem.Valid`, conditions on the input alone:

* `ℓ` is even and at least `2`, and the objective has degree at most `ℓ`.
* One of the inequalities is an explicit bound `B - ∑ i, xᵢ² ≥ 0`. Without it the objective can
  be unbounded below on the competitors, and no output is correct.
* No inequality is listed twice, as a real polynomial. The algorithm multiplies the listed
  inequalities over sets of indices, and a repeated one would enter a product twice, while the
  system, a set, contains it once.
* Every constant inequality `c ≥ 0` has `c ≥ 0`. The algorithm leaves constants out of its
  products, which keeps their number polynomial. A negative constant `c` is not refuted by
  approximate satisfaction once `η ≥ 1`, but constrains the products that contain it, which the
  algorithm does not check.
* There is at least one variable. With none, the algorithm has no coordinates to search.

## Running time

`(|P| + 2)^(C (ℓ + 1)) (|η, γ| + 2)^C`, where `|P|` and `|η, γ|` are the encoded lengths of the
problem and of the accuracies, for a constant `C`: so `n^{O(ℓ)}` for a problem of `poly(n)` bits,
and polynomial in the bit lengths of `η` and `γ` (polylogarithmic in `1/η` and `1/γ` for
accuracies such as `2^{-k}`).

## Encodings

Polynomials are lists of terms (`SoS.Solver.RawPoly`), with no canonical form; their meaning is
`SoS.Solver.RawPoly.toPoly`. Numbers, pairs, lists, and options use
`SumOfSquaresSolver/Encoding.lean`.
-/

@[expose] public section

namespace SoS.Solver

open MvPolynomial SoS.Solver.Encoding

/-- A polynomial with rational coefficients, as a list of terms `(e, c)`: `c` times the monomial
with exponent `e[i]` on the variable `i`. Missing exponents are `0`, exponents past the number of
variables are ignored, and a monomial may appear in several terms. -/
abbrev RawPoly := List (List ℕ × ℚ)

/-- A polynomial: the list of its terms, each the pair of its exponents (natural numbers in
binary) and its coefficient. -/
def encRawPoly : RawPoly ↪ List Bool := encList (encPair (encList encNat) encRat)

/-- The real polynomial in the variables `Fin n` that a list of terms stands for. -/
noncomputable def RawPoly.toPoly (n : ℕ) (p : RawPoly) : MvPolynomial (Fin n) ℝ :=
  (p.map fun t ↦ C (t.2 : ℝ) * ∏ i : Fin n, X i ^ t.1.getD i 0).sum

/-- A problem `(n, ℓ, (A, H), (q₀, [q₁, …, qₛ]))`: the number of variables, the degree, the
inequalities `f ≥ 0` for `f ∈ A`, the equalities `h = 0` for `h ∈ H`, and the objective
`Ẽ[q₀] + ∑ⱼ Ẽ[qⱼ]²` to minimize. -/
abbrev Problem := ℕ × ℕ × (List RawPoly × List RawPoly) × (RawPoly × List RawPoly)

/-- A problem, as nested pairs: `n` and `ℓ` in binary, the lists `A` and `H`, then `q₀` and the
list `[q₁, …, qₛ]`. -/
def encProblem : Problem ↪ List Bool :=
  encPair encNat (encPair encNat (encPair (encPair (encList encRawPoly) (encList encRawPoly))
    (encPair encRawPoly (encList encRawPoly))))

/-- An input: a problem and the accuracies `(η, γ)`. -/
abbrev Input := Problem × (ℚ × ℚ)

/-- An input: the problem, then the pair `(η, γ)`. -/
def encInput : Input ↪ List Bool := encPair encProblem (encPair encRat encRat)

/-- An output: the pseudo-moments, as the polynomial `∑_{|α| ≤ ℓ} Ẽ[xᵅ] xᵅ`, or `none` to report
that no pseudo-expectation satisfies the system. -/
abbrev Output := Option RawPoly

/-- An output: `none` as the empty string, `some M` as `true` followed by the polynomial. -/
def encOutput : Output ↪ List Bool := encOption encRawPoly

namespace Problem

variable (P : Problem)

/-- The number of variables `n`. -/
abbrev numVars : ℕ := P.1

/-- The degree `ℓ`. -/
abbrev degree : ℕ := P.2.1

/-- The inequalities `A`, as lists of terms. -/
abbrev ineqs : List RawPoly := P.2.2.1.1

/-- The equalities `H`, as lists of terms. -/
abbrev eqs : List RawPoly := P.2.2.1.2

/-- The linear term `q₀` of the objective. -/
abbrev linearTerm : RawPoly := P.2.2.2.1

/-- The squared terms `q₁, …, qₛ` of the objective. -/
abbrev squaredTerms : List RawPoly := P.2.2.2.2

/-- The inequalities, as real polynomials. -/
noncomputable def ineqList : List (MvPolynomial (Fin P.numVars) ℝ) :=
  P.ineqs.map (RawPoly.toPoly P.numVars)

/-- The equalities, as real polynomials. -/
noncomputable def eqList : List (MvPolynomial (Fin P.numVars) ℝ) :=
  P.eqs.map (RawPoly.toPoly P.numVars)

/-- The system of the problem: the inequalities `f ≥ 0`, `f ∈ A`, and the equalities `h = 0`,
`h ∈ H`. -/
noncomputable def system : System (Fin P.numVars) := ⟨{f | f ∈ P.ineqList}, {h | h ∈ P.eqList}⟩

/-- The linear part `q₀` of the objective, as a polynomial. -/
noncomputable def linearPart : MvPolynomial (Fin P.numVars) ℝ := P.linearTerm.toPoly P.numVars

/-- The objective `Ẽ[q₀] + ∑ⱼ Ẽ[qⱼ]²` at a pseudo-expectation `Ẽ`. -/
noncomputable def objective {ℓ : ℕ} (E : PseudoExpectation (Fin P.numVars) ℓ) : ℝ :=
  E P.linearPart + (P.squaredTerms.map fun q ↦ E (q.toPoly P.numVars) ^ 2).sum

/-- The objective is linear, `Ẽ[q₀]`: the problem has no squared terms `qⱼ`. -/
def IsLinear : Prop := P.squaredTerms = []

theorem objective_of_isLinear {P : Problem} (h : P.IsLinear) {ℓ : ℕ}
    (E : PseudoExpectation (Fin P.numVars) ℓ) : P.objective E = E P.linearPart := by
  rw [objective, show P.squaredTerms = [] from h, List.map_nil, List.sum_nil, add_zero]

/-- The problems the algorithm is specified on (see the module documentation for the reasons). -/
structure Valid : Prop where
  /-- The degree is even. -/
  even_degree : Even P.degree
  /-- The degree is at least `2`. -/
  two_le_degree : 2 ≤ P.degree
  /-- The objective has degree at most `ℓ`. -/
  totalDegree_objective_le :
    ∀ q ∈ P.linearTerm :: P.squaredTerms, (q.toPoly P.numVars).totalDegree ≤ P.degree
  /-- One of the inequalities is an explicit bound `B - ∑ i, xᵢ² ≥ 0`. -/
  ball : ∃ B : ℝ, (C B - ∑ i : Fin P.numVars, X i ^ 2) ∈ P.ineqList
  /-- No inequality is listed twice. -/
  nodup : P.ineqList.Nodup
  /-- Every constant inequality `c ≥ 0` has `c ≥ 0`. -/
  const_nonneg : ∀ f ∈ P.ineqList, f.totalDegree = 0 → 0 ≤ f.coeff 0
  /-- There is at least one variable. -/
  numVars_pos : 0 < P.numVars

end Problem

/-- `M` is the polynomial `∑_{|α| ≤ ℓ} Ẽ[xᵅ] xᵅ`: its coefficient of `xᵅ` is `Ẽ[xᵅ]` for
`|α| ≤ ℓ`, and `0` above. -/
def HasMoments {n ℓ : ℕ} (E : PseudoExpectation (Fin n) ℓ) (M : MvPolynomial (Fin n) ℝ) : Prop :=
  (∀ α : Fin n →₀ ℕ, α.degree ≤ ℓ → E (monomial α 1) = M.coeff α) ∧
    ∀ α : Fin n →₀ ℕ, ℓ < α.degree → M.coeff α = 0

/-- The output is correct for the problem `P` with accuracies `η, γ`: either it lists the
pseudo-moments of a degree-`ℓ` pseudo-expectation that satisfies the system up to `η + γ`, and
whose objective is at most `γ` more than that of every degree-`ℓ` pseudo-expectation satisfying
it up to `η`; or it is `none`, and no degree-`ℓ` pseudo-expectation satisfies the system up to
`η`. -/
def Correct (P : Problem) (η γ : ℚ) : Output → Prop
  | some out => ∃ E : PseudoExpectation (Fin P.numVars) P.degree,
      HasMoments E (out.toPoly P.numVars) ∧
      E.ApproxSatisfies P.system ((η : ℝ) + γ) ∧
      ∀ E' : PseudoExpectation (Fin P.numVars) P.degree, E'.ApproxSatisfies P.system η →
        P.objective E ≤ P.objective E' + γ
  | none => ∀ E' : PseudoExpectation (Fin P.numVars) P.degree, ¬ E'.ApproxSatisfies P.system η

/-- When some pseudo-expectation satisfies the system up to `η`, for instance the evaluation at a
point where the constraints hold, a correct output is not `none`. -/
theorem Correct.isSome {P : Problem} {η γ : ℚ} {out : Output} (h : Correct P η γ out)
    {E' : PseudoExpectation (Fin P.numVars) P.degree} (hE' : E'.ApproxSatisfies P.system η) :
    out.isSome := by
  cases out with
  | none => exact absurd hE' (h E')
  | some _ => rfl

/-- The running time `(|P| + 2)^(C (ℓ + 1)) (|η, γ| + 2)^C`. -/
def timeBound (C : ℕ) (x : Input) : ℕ :=
  ((encProblem x.1).length + 2) ^ (C * (x.1.degree + 1)) *
    ((encPair encRat encRat x.2).length + 2) ^ C

/-- **The sum-of-squares algorithm, for the objectives `Ẽ[q₀] + ∑ⱼ Ẽ[qⱼ]²`**: a function
`solve`, computed by one multitape Turing machine within the time bound `timeBound C`, answers
every valid problem correctly, for all accuracies `η, γ > 0`. (The space bound, the time plus the
length of the input, is no restriction: a machine with `k` work tapes visits at most `k (T + 1)`
cells in `T` steps, and `C` may be enlarged.) -/
def SolverExistsQuadratic : Prop :=
  ∃ (C : ℕ) (solve : Input → Output),
    Turing.MultiTapeTM.ComputableInTimeAndSpace solve encInput encOutput
      (timeBound C) (fun x ↦ timeBound C x + (encInput x).length) ∧
    ∀ P : Problem, P.Valid → ∀ η γ : ℚ, 0 < η → 0 < γ → Correct P η γ (solve (P, η, γ))

/-- **The sum-of-squares algorithm**: a function `solve`, computed by one multitape Turing machine
within the time bound `timeBound C`, answers every valid problem with a linear objective `Ẽ[q₀]`
correctly, for all accuracies `η, γ > 0`. For such problems the objective of
`SoS.Solver.Correct` is `Ẽ[q₀]` (`SoS.Solver.Problem.objective_of_isLinear`). -/
def SolverExists : Prop :=
  ∃ (C : ℕ) (solve : Input → Output),
    Turing.MultiTapeTM.ComputableInTimeAndSpace solve encInput encOutput
      (timeBound C) (fun x ↦ timeBound C x + (encInput x).length) ∧
    ∀ P : Problem, P.Valid → P.IsLinear → ∀ η γ : ℚ, 0 < η → 0 < γ →
      Correct P η γ (solve (P, η, γ))

end SoS.Solver
