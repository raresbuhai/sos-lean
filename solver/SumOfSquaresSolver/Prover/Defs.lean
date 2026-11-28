module

public import SumOfSquaresSolver.ProverSpec
public import SumOfSquaresSolver.Algorithm.Core

/-!
# The prover, on lists

The algorithm that finds sum-of-squares proofs (`SumOfSquaresSolver/ProverSpec.lean`), as plain
Lean functions of the input `x = (P, (Z, ε))` and a budget `L`, like `SoS.Solver.Core.core`. It
reduces the search for a proof to the solver itself, in degree `2`.

**Gram matrices as moments.** A proof of `g + ε ≥ 0` in degree `ℓ` is a family of positive
semidefinite Gram matrices `Q_S`, one for each set `S` of inequalities (`S = ∅` included), with
multipliers `r_j` of the equalities, subject to the linear equations
`∑_S ⟨Q_S, m_S m_Sᵀ⟩ ∏_{i ∈ S} A_i + ∑_j r_j H_j = g + ε` on the coefficients. A positive
semidefinite matrix is the second moment matrix of a degree-`2` pseudo-expectation. So the
*reduced problem* (`SoS.Solver.Prover.reduced`) has a variable `z_{k,a}` for each block `k` (a set
of inequalities) and monomial `m_a` of its Gram matrix, and a variable `w_{j,b}` for each equality
`H_j` and monomial `m_b` of its multiplier; one equality `h_α = 0` for each monomial `xᵅ` of degree
at most `ℓ`, saying that the coefficient of `xᵅ` matches when `Q_k = (Ẽ[z_{k,a} z_{k,b}])_{a,b}`
and `r_{j,b} = Ẽ[w_{j,b}]`; and one ball constraint `B' - ‖(z, w)‖² ≥ 0`.

**The target.** The equations ask for `g + ε - μ ‖m_∅(x)‖²` rather than `g + ε`, where
`‖m_∅(x)‖² = ∑_β x^(2β)` over the monomials of the block `∅`. The solver satisfies the equations
only up to its tolerance; the slack `μ I` in the Gram matrix of `∅` absorbs the residual, which is
spread over that matrix (`SoS.Solver.Prover.spread`) and makes the identity exact.

**The parameters**, for `Zx = |x| + L + 4` (`SoS.Solver.Core.sizeZ`):
* `μ = ε / 2^(4 Zx²)` (`SoS.Solver.Prover.mu`), small enough that the ball constraint of `P`
  proves `ε - μ ‖m_∅(x)‖² ≥ 0`;
* `B' = 2^(64 Zx⁴)` (`SoS.Solver.Prover.bigB`), large enough for the Gram matrices and
  multipliers of every proof of size `Z`;
* `η = γ = μ / (2 ∑_α ‖h_α‖₁ + 2)` (`SoS.Solver.Prover.eta`), so that the residual has `ℓ₁` norm
  at most `μ`;
* the budget `L' = (|P'| + 4)³` of the solver on the reduced problem `P'`
  (`SoS.Solver.Prover.budgetR`).

**The output** (`SoS.Solver.Prover.extract`): from the pseudo-moments `M` of the solver, the Gram
matrices `Q_k = (M_{z_{k,a} z_{k,b}})`, with `μ I` and the spread residual added for `∅`, and the
multipliers `r_j = ∑_b M_{w_{j,b}} x^(m_b)`. `SoS.Solver.Prover.proverCore` runs it all.
-/

@[expose] public section

namespace SoS.Solver.Prover

open SoS.Solver.Poly SoS.Solver.Coords SoS.Solver.Core

/-! ### Exponent vectors of the reduced problem -/

/-- The exponent vector of `y_p y_q` in `N` variables. -/
def pairV (N p q : ℕ) : List ℕ :=
  (List.range N).map fun i => (if i = p then 1 else 0) + (if i = q then 1 else 0)

/-- The exponent vector of `y_p` in `N` variables. -/
def unitV (N p : ℕ) : List ℕ := (List.range N).map fun i => if i = p then 1 else 0

/-- The `ℓ₁` norm of the coefficients of the terms of a raw polynomial, an upper bound on the
coefficient norms of the polynomial. -/
def rawAbs1 (p : RawPoly) : ℚ := (p.map fun t => |t.2|).sum

/-- The exponent vectors `m_a + m_b` for all pairs of exponent vectors of `ms`, with
repetitions. -/
def pairSums (n : ℕ) (ms : List (List ℕ)) : List (List ℕ) :=
  ms.flatMap fun a => ms.map fun b => addE n a b

variable (x : Input × ℕ)

/-! ### The problem, within the budget -/

/-- The number of variables, capped at the budget. -/
def nV : ℕ := min x.2 x.1.1.numVars

/-- The degree `ℓ`, capped at the budget. -/
def deg : ℕ := min x.2 x.1.1.degree

/-- The degrees of the inequalities, capped at `ℓ + 1`. -/
def ds : List ℕ := x.1.1.ineqs.map (degCap (nV x) (deg x + 1))

/-- The blocks: the indicator vectors of the sets of inequalities of the Gram terms, the empty set
first, then the nonempty sets of nonconstant inequalities of degree at most `ℓ`
(`SoS.Solver.Core.setsB`). -/
def blocks : List (List ℕ) := [] :: setsB x.2 (deg x) (ds x)

/-- The block of index `k`. -/
def blk (k : ℕ) : List ℕ := (blocks x).getD k []

/-- The indices of the inequalities of the set with indicator vector `v`. -/
def idx (v : List ℕ) : List ℕ :=
  (List.range x.1.1.ineqs.length).filter fun i => decide (v.getD i 0 = 1)

/-- The exponent vectors of the Gram matrix of the set `v`: degree at most `⌊(ℓ - deg v) / 2⌋`. -/
def ms (v : List ℕ) : List (List ℕ) :=
  Mono.allB x.2 (nV x) ((deg x - dsum (ds x) v) / 2)

/-- The product of the inequalities of the set `v`. -/
def prodOf (v : List ℕ) : RawPoly := prodRaw (nV x) x.2 (pick x.1.1.ineqs v)

/-- The size of the Gram matrix of the block `k`. -/
def gsz (k : ℕ) : ℕ := (ms x (blk x k)).length

/-- The equality `H_j`. -/
def eqP (j : ℕ) : RawPoly := x.1.1.eqs.getD j []

/-- The capped degree of the equality `H_j`. -/
def eqDeg (j : ℕ) : ℕ := degCap (nV x) (deg x + 1) (eqP x j)

/-- The exponent vectors of the multiplier of `H_j`: degree at most `ℓ - deg H_j`, and none if
`deg H_j > ℓ`. -/
def mr (j : ℕ) : List (List ℕ) :=
  if eqDeg x j ≤ deg x then Mono.allB x.2 (nV x) (deg x - eqDeg x j) else []

/-! ### The variables of the reduced problem -/

/-- The first variable `z_{k,0}` of the block `k`. -/
def zOff (k : ℕ) : ℕ := ((List.range k).map (gsz x)).sum

/-- The number of variables `z`. -/
def nZ : ℕ := zOff x (blocks x).length

/-- The first variable `w_{j,0}` of the multiplier of `H_j`. -/
def wOff (j : ℕ) : ℕ := nZ x + ((List.range j).map fun j' => (mr x j').length).sum

/-- The number of variables of the reduced problem: the `z`, then the `w`. -/
def nVars : ℕ := wOff x x.1.1.eqs.length

/-! ### The reduced problem -/

/-- The slack `μ = ε / 2^(4 Zx²)` of the Gram matrix of `∅`. -/
def mu : ℚ := x.1.2.2 / 2 ^ (4 * sizeZ x.1 x.2 ^ 2)

/-- The target `g + ε - μ ∑_β x^(2β)`, over the exponent vectors `β` of the block `∅`. -/
def tgt : RawPoly :=
  x.1.1.linearTerm ++ [([], x.1.2.2)] ++ (ms x []).map fun β => (addE (nV x) β β, -mu x)

/-- The exponent vectors of the monomials `xᵅ` of degree at most `ℓ`, one equality each. -/
def alphas : List (List ℕ) := Mono.allB x.2 (nV x) (deg x)

/-- The coefficient of `xᵅ` in `x^(m_a + m_b) ∏_{i ∈ S} A_i`, for the block `k`. -/
def zCoef (α : List ℕ) (k a b : ℕ) : ℚ :=
  coeff (nV x) (shift (nV x) (addE (nV x) ((ms x (blk x k)).getD a [])
    ((ms x (blk x k)).getD b [])) (prodOf x (blk x k))) α

/-- The coefficient of `xᵅ` in `x^(m_b) H_j`. -/
def wCoef (α : List ℕ) (j b : ℕ) : ℚ :=
  coeff (nV x) (shift (nV x) ((mr x j).getD b []) (eqP x j)) α

/-- The equality `h_α`: the coefficient of `xᵅ` in
`∑_k ∑_{a,b} z_{k,a} z_{k,b} x^(m_a + m_b) ∏_{i ∈ S_k} A_i + ∑_j ∑_b w_{j,b} x^(m_b) H_j`, minus
that of the target. -/
def hEq (α : List ℕ) : RawPoly :=
  ((List.range (blocks x).length).flatMap fun k => (List.range (gsz x k)).flatMap fun a =>
    (List.range (gsz x k)).map fun b =>
      (pairV (nVars x) (zOff x k + a) (zOff x k + b), zCoef x α k a b)) ++
  ((List.range x.1.1.eqs.length).flatMap fun j => (List.range (mr x j).length).map fun b =>
    (unitV (nVars x) (wOff x j + b), wCoef x α j b)) ++
  [([], -coeff (nV x) (tgt x) α)]

/-- The radius `B' = 2^(64 Zx⁴)` of the ball constraint of the reduced problem. -/
def bigB : ℚ := 2 ^ (64 * sizeZ x.1 x.2 ^ 4)

/-- The ball constraint `B' - ∑ᵢ yᵢ²` of the reduced problem. -/
def ballR : RawPoly :=
  ([], bigB x) :: (List.range (nVars x)).map fun i => (pairV (nVars x) i i, -1)

/-- **The reduced problem**: degree `2`, the ball constraint, the equalities `h_α`, and no
objective. -/
def reduced : Problem := (nVars x, 2, ([ballR x], (alphas x).map (hEq x)), ([], []))

/-- The accuracy `η = μ / (2 ∑_α ‖h_α‖₁ + 2)` of the solver on the reduced problem. -/
def eta : ℚ := mu x / (2 * ((alphas x).map fun α => rawAbs1 (hEq x α)).sum + 2)

/-- The budget `(|P'| + 4)³` of the solver on the reduced problem `P'`. -/
def budgetR : ℕ := ((encProblem (reduced x)).length + 4) ^ 3

/-! ### The output -/

variable (M : RawPoly)

/-- The entry `Q_k(a, b) = M_{z_{k,a} z_{k,b}}` read from the pseudo-moments `M`. -/
def readQ (k a b : ℕ) : ℚ := coeff (nVars x) M (pairV (nVars x) (zOff x k + a) (zOff x k + b))

/-- The coefficient `r_{j,b} = M_{w_{j,b}}` read from the pseudo-moments `M`. -/
def readR (j b : ℕ) : ℚ := coeff (nVars x) M (unitV (nVars x) (wOff x j + b))

/-- The residual `g + ε - μ ∑_β x^(2β) - ∑_k ∑_{a,b} Q_k(a, b) x^(m_a + m_b) ∏_{i ∈ S_k} A_i -
∑_j ∑_b r_{j,b} x^(m_b) H_j`, term by term. -/
def resid : RawPoly :=
  tgt x ++
  ((List.range (blocks x).length).flatMap fun k => (List.range (gsz x k)).flatMap fun a =>
    (List.range (gsz x k)).flatMap fun b =>
      (shift (nV x) (addE (nV x) ((ms x (blk x k)).getD a []) ((ms x (blk x k)).getD b []))
        (prodOf x (blk x k))).map fun t => (t.1, -readQ x M k a b * t.2)) ++
  ((List.range x.1.1.eqs.length).flatMap fun j => (List.range (mr x j).length).flatMap fun b =>
    (shift (nV x) ((mr x j).getD b []) (eqP x j)).map fun t => (t.1, -readR x M j b * t.2))

/-- The residual spread over the Gram matrix of `∅`: entry `(a, b)` is the coefficient of
`x^(m_a + m_b)` in the residual, divided by the number of pairs with that sum. -/
def spread (a b : ℕ) : ℚ :=
  coeff (nV x) (resid x M) (addE (nV x) ((ms x []).getD a []) ((ms x []).getD b [])) /
    ((pairSums (nV x) (ms x [])).count (addE (nV x) ((ms x []).getD a []) ((ms x []).getD b []))
      : ℚ)

/-- The rows of the Gram matrix of the block `k`: the moments, plus `μ I` and the spread residual
for the block `∅` (`k = 0`). -/
def gramRows (k : ℕ) : List (List ℚ) :=
  (List.range (gsz x k)).map fun a => (List.range (gsz x k)).map fun b =>
    readQ x M k a b + if k = 0 then (if a = b then mu x else 0) + spread x M a b else 0

/-- The multiplier `r_j = ∑_b r_{j,b} x^(m_b)` of `H_j`. -/
def multRaw (j : ℕ) : RawPoly :=
  (List.range (mr x j).length).map fun b => ((mr x j).getD b [], readR x M j b)

/-- **The output**: a Gram term for every block, and a multiplier for every equality. -/
def extract : ProofData :=
  ((List.range (blocks x).length).map fun k => (idx x (blk x k), ms x (blk x k), gramRows x M k),
    (List.range x.1.1.eqs.length).map (multRaw x M))

/-- **The prover** on the input `x` with the budget `L`: the solver on the reduced problem, with
the accuracies `(η, η)` and the budget `L'`; its pseudo-moments, if any, give the proof.
Irreducible, so that statements about `SoS.Solver.ProverCorrect` of its output are not unfolded
into the solver's computation. -/
@[irreducible] def proverCore : ProverOutput :=
  (core ((reduced x, eta x, eta x), budgetR x)).map (extract x)

end SoS.Solver.Prover
