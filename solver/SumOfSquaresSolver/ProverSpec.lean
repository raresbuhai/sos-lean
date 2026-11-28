module

public import SumOfSquares.Proof
public import SumOfSquaresSolver.Spec
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Finding sum-of-squares proofs

The specification of the algorithm that finds sum-of-squares proofs, stated for multitape Turing
machines as `SoS.Solver.ProverExists` and proved as `SoS.Solver.exists_prover`
(`SumOfSquaresSolver/ProverMain.lean`). It reuses the problems, inputs, encodings, and time bound
of the solver (`SumOfSquaresSolver/Spec.lean`). This file, `SumOfSquaresSolver/Spec.lean`, and
`SumOfSquaresSolver/Encoding.lean`, with the core's systems and proofs (`SoS.Derives`), are all a
reader needs to check for the statement.

## What it computes

The input is a problem `P = (n, ℓ, (A, H), (g, []))` with a linear objective `g`, and a pair
`(Z, ε)` of rationals in the place of the solver's accuracies `(η, γ)`. The objective `g` is the
polynomial to prove nonnegative: the prover is the dual of minimizing `Ẽ[g]`, as a proof of
`g + ε ≥ 0` shows that `Ẽ[g] ≥ -ε` for every pseudo-expectation satisfying the system (soundness).
The output is either a degree-`ℓ` sum-of-squares proof of `g + ε ≥ 0` from the system, written out
as data (`SoS.Solver.ProofData`), or `none`.

The data `π` of a proof (`SoS.Solver.ProofData.IsProof`) are

* a list of *Gram terms* `(S, (m_a)_a, Q)`: distinct indices `S` of inequalities `A_i`, exponent
  vectors `m_a`, and a positive semidefinite rational matrix `Q` indexed by them, for the term
  `s_S ∏_{i ∈ S} A_i` with the sum of squares `s_S = ∑_{a,b} Q_ab x^(m_a) x^(m_b)`;
* a list of multipliers `r_j` of the equalities, the `j`-th for the `j`-th equality `H_j`
  (missing multipliers are `0`, and extra ones are ignored), for the terms `r_j H_j`;

with every term of degree at most `ℓ`, as in a proof (`SoS.Certificate.DegreeLE`), and
`∑_S s_S ∏_{i ∈ S} A_i + ∑_j r_j H_j = g + ε` exactly. Such data is a certificate of
`SoS.Derives` (`SoS.Solver.ProofData.IsProof.derives`, `SumOfSquaresSolver/ProverDecode.lean`).

The guarantee (`SoS.Solver.ProverCorrect`):

* An output `some π` is a degree-`ℓ` proof of `g + ε ≥ 0` from the system of `P`.
* The output `none` reports that the system has no degree-`ℓ` proof of `g ≥ 0` of size at most `Z`
  (`SoS.Derives`, with any number of hypotheses in each term).

So whenever the system proves `g ≥ 0` in degree `ℓ` with size `Z`, the output is a proof of
`g ≥ -ε`. With `g = -1` and `ε < 1`, a refutation of size `Z` gives a refutation.

## Why the size and the slack

O'Donnell observed that the running time `n^O(ℓ)` often claimed for finding degree-`ℓ` proofs is
not obviously correct, as proofs may need numbers of exponential bit length [ODo17]. Here the
running time is polynomial in the bit lengths of `Z` and `ε`, so in `log Z` and `log (1/ε)` for
numbers such as `2^k` and `2^-k`: a proof of `g ≥ 0` with huge coefficients only costs `log Z`. The
slack `ε` cannot be dropped by this method, which, like the solver, works up to a tolerance.

## On which problems

`SoS.Solver.Problem.Valid` problems with a linear objective (`SoS.Solver.Problem.IsLinear`); see
`SumOfSquaresSolver/Spec.lean` for the reasons behind each condition. The degree `ℓ` is even,
`deg g ≤ ℓ`, and one inequality is an explicit ball constraint, which the proof uses to absorb the
tolerance of the computation into `ε`.

## Running time

`SoS.Solver.timeBound C`, with `(Z, ε)` in the place of `(η, γ)`:
`(|P| + 2)^(C (ℓ + 1)) (|Z, ε| + 2)^C`, so `n^O(ℓ)` times a polynomial in the bit lengths of `Z`
and `ε` for a problem of `poly(n)` bits.

## Encodings

A Gram term is the triple of its indices, its exponent vectors, and the rows of its matrix; the
proof data is the pair of the list of Gram terms and the list of multipliers; the output is an
option. All use `SumOfSquaresSolver/Encoding.lean`.
-/

@[expose] public section

namespace SoS.Solver

open MvPolynomial SoS.Solver.Encoding

/-- A Gram term `(S, (m_a)_a, Q)`: the indices `S` of inequalities in the product, the exponent
vectors `m_a`, and the rows of the matrix `Q`. -/
abbrev GramTerm := List ℕ × List (List ℕ) × List (List ℚ)

/-- The data of a proof: the Gram terms, and the multipliers `r_j` of the equalities. -/
abbrev ProofData := List GramTerm × List RawPoly

/-- A Gram term: its indices (natural numbers in binary), its exponent vectors, and the rows of its
matrix. -/
def encGramTerm : GramTerm ↪ List Bool :=
  encPair (encList encNat) (encPair (encList (encList encNat)) (encList (encList encRat)))

/-- The data of a proof: the list of Gram terms, then the list of multipliers. -/
def encProofData : ProofData ↪ List Bool := encPair (encList encGramTerm) (encList encRawPoly)

/-- An output of the prover: the data of a proof, or `none` to report that there is no proof of
size at most `Z`. -/
abbrev ProverOutput := Option ProofData

/-- An output: `none` as the empty string, `some π` as `true` followed by the data. -/
def encProverOutput : ProverOutput ↪ List Bool := encOption encProofData

/-- The monomial `xᵉ = ∏ᵢ xᵢ^(eᵢ)` of an exponent vector `e`: missing exponents are `0`, and
exponents past `n` are ignored, as in `SoS.Solver.RawPoly.toPoly`. -/
noncomputable def monomialOf (n : ℕ) (e : List ℕ) : MvPolynomial (Fin n) ℝ :=
  ∏ i : Fin n, X i ^ e.getD i 0

namespace GramTerm

variable (t : GramTerm)

/-- The indices `S` of the inequalities in the product. -/
abbrev indices : List ℕ := t.1

/-- The exponent vectors `m_a`. -/
abbrev monomials : List (List ℕ) := t.2.1

/-- The rows of the matrix `Q`. -/
abbrev rows : List (List ℚ) := t.2.2

/-- The matrix `Q`, as a real matrix indexed by the exponent vectors; missing entries are `0`. -/
noncomputable def matrix : Matrix (Fin t.monomials.length) (Fin t.monomials.length) ℝ :=
  fun a b ↦ ((t.rows.getD a []).getD b 0 : ℝ)

/-- The polynomial `s_S = ∑_{a,b} Q_ab x^(m_a) x^(m_b)`, a sum of squares when `Q` is positive
semidefinite. -/
noncomputable def gram (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  ∑ a, ∑ b, C (t.matrix a b) * (monomialOf n t.monomials[a] * monomialOf n t.monomials[b])

end GramTerm

namespace ProofData

variable (P : Problem) (π : ProofData)

/-- The product `∏_{i ∈ S} A_i` of the inequalities with indices in `S`. -/
noncomputable def ineqProd (S : List ℕ) : MvPolynomial (Fin P.numVars) ℝ :=
  (S.map fun i ↦ P.ineqList.getD i 0).prod

/-- The sum `∑_{i ∈ S} deg A_i` of the degrees of the inequalities with indices in `S`. -/
noncomputable def ineqDegree (S : List ℕ) : ℕ :=
  (S.map fun i ↦ (P.ineqList.getD i 0).totalDegree).sum

/-- The value `∑_S s_S ∏_{i ∈ S} A_i + ∑_j r_j H_j` of the proof data. -/
noncomputable def value : MvPolynomial (Fin P.numVars) ℝ :=
  (π.1.map fun t ↦ t.gram P.numVars * ineqProd P t.indices).sum +
    (List.zipWith (fun r h ↦ r.toPoly P.numVars * h) π.2 P.eqList).sum

/-- **`π` is a degree-`ℓ` proof of `f ≥ 0` from the system of `P`**: in every Gram term the indices
are distinct indices of inequalities, the matrix is square, of the size of the list of exponent
vectors, and positive semidefinite; every term has degree at most `ℓ`, as in
`SoS.Certificate.DegreeLE`; and the value is `f`. -/
structure IsProof (f : MvPolynomial (Fin P.numVars) ℝ) : Prop where
  /-- The indices of every Gram term are distinct indices of inequalities. -/
  indices : ∀ t ∈ π.1, t.indices.Nodup ∧ ∀ i ∈ t.indices, i < P.ineqs.length
  /-- The matrix of every Gram term is square, of the size of its list of exponent vectors. -/
  square : ∀ t ∈ π.1, t.rows.length = t.monomials.length ∧
    ∀ row ∈ t.rows, row.length = t.monomials.length
  /-- The matrix of every Gram term is positive semidefinite. -/
  posSemidef : ∀ t ∈ π.1, t.matrix.PosSemidef
  /-- Every Gram term has degree at most `ℓ`: `deg s_S + ∑_{i ∈ S} deg A_i ≤ ℓ`. -/
  degree_gram : ∀ t ∈ π.1, (t.gram P.numVars).totalDegree + ineqDegree P t.indices ≤ P.degree
  /-- Every nonzero multiplier has `deg r_j + deg H_j ≤ ℓ`. -/
  degree_mul : ∀ p ∈ List.zip π.2 P.eqList, p.1.toPoly P.numVars ≠ 0 →
    (p.1.toPoly P.numVars).totalDegree + p.2.totalDegree ≤ P.degree
  /-- The value is `f`. -/
  value_eq : π.value P = f

end ProofData

/-- The output is correct for the problem `P` with the size `Z` and the slack `ε`: either it is a
degree-`ℓ` proof of `g + ε ≥ 0` from the system of `P`, where `g` is the linear term of the
objective; or it is `none`, and the system has no degree-`ℓ` proof of `g ≥ 0` of size at most `Z`,
with any number of hypotheses in each term. -/
def ProverCorrect (P : Problem) (Z ε : ℚ) : ProverOutput → Prop
  | some π => π.IsProof P (P.linearPart + C (ε : ℝ))
  | none => ∀ q : ℕ, ¬ Derives P.system P.degree q Z P.linearPart

/-- **Finding sum-of-squares proofs**: a function `prove`, computed by one multitape Turing machine
within the time bound `timeBound C`, answers every valid problem with a linear objective `g`
correctly, for every size `Z` and slack `ε > 0`: if the system proves `g ≥ 0` in degree `ℓ` with
size `Z`, it outputs a degree-`ℓ` proof of `g + ε ≥ 0`, and every output other than `none` is
one. -/
def ProverExists : Prop :=
  ∃ (C : ℕ) (prove : Input → ProverOutput),
    Turing.MultiTapeTM.ComputableInTimeAndSpace prove encInput encProverOutput
      (timeBound C) (fun x ↦ timeBound C x + (encInput x).length) ∧
    ∀ P : Problem, P.Valid → P.IsLinear → ∀ Z ε : ℚ, 0 < ε →
      ProverCorrect P Z ε (prove (P, Z, ε))

end SoS.Solver
