module

public import SumOfSquaresSolver.Prover.Lift
public import SumOfSquaresSolver.Prover.Extract
public import SumOfSquaresSolver.Algorithm.Correct

/-!
# The prover is correct

`SoS.Solver.Prover.proverCore_correct_of_budget`: on a valid problem and a slack `ε > 0`, the
prover with every budget `L` that suffices (`SoS.Solver.Correctness.BudgetOK`) outputs a correct
answer (`SoS.Solver.ProverCorrect`); so does the budget `SoS.Solver.budget`
(`SoS.Solver.Prover.proverCore_correct`).

The reduced problem is valid and its budget suffices (`SoS.Solver.Prover.reduced_valid`,
`SoS.Solver.Prover.budgetOK_reduced`), so the solver answers it correctly
(`SoS.Solver.Correctness.core_correct_of_budget`). If it reports that no degree-`2`
pseudo-expectation satisfies it up to `η`, there is no proof of `g ≥ 0` of size `Z`, since one would
give a pseudo-expectation satisfying it exactly (`SoS.Solver.Prover.exists_satisfies_reduced`).
Otherwise its pseudo-moments satisfy it up to `2η`, and give a proof of `g + ε ≥ 0`
(`SoS.Solver.Prover.extract_isProof`).
-/

@[expose] public section

namespace SoS.Solver.Prover

open SoS.Solver.Core SoS.Solver.Correctness

/-- **The prover is correct with every budget that suffices**, for the input and budget `x`. -/
theorem proverCore_correct_of_budget' (x : Input × ℕ) (hP : x.1.1.Valid) (hε : 0 < x.1.2.2)
    (hL : BudgetOK x.1.1 x.2) : ProverCorrect x.1.1 x.1.2.1 x.1.2.2 (proverCore x) := by
  have hc := core_correct_of_budget (reduced x) (reduced_valid hP hL) (eta x) (eta x)
    (eta_pos hε) (eta_pos hε) (budgetOK_reduced hP hL)
  rw [proverCore]
  cases hcore : core ((reduced x, eta x, eta x), budgetR x) with
  | none =>
    rw [hcore] at hc
    intro q hq
    obtain ⟨E, hE⟩ := exists_satisfies_reduced hP hL hε hq
    exact hc E (hE.approxSatisfies.weaken (by exact_mod_cast (eta_pos hε).le))
  | some M =>
    rw [hcore] at hc
    obtain ⟨E, hM, hE, -⟩ := hc
    exact extract_isProof hP hL hε hM hE

/-- **The prover is correct with every budget that suffices.** -/
theorem proverCore_correct_of_budget (P : Problem) (hP : P.Valid) (Z ε : ℚ) (hε : 0 < ε)
    {L : ℕ} (hL : BudgetOK P L) : ProverCorrect P Z ε (proverCore ((P, Z, ε), L)) :=
  proverCore_correct_of_budget' ((P, Z, ε), L) hP hε hL

/-- **The prover is correct**, with the budget `SoS.Solver.budget`. -/
theorem proverCore_correct (P : Problem) (hP : P.Valid) (Z ε : ℚ) (hε : 0 < ε) :
    ProverCorrect P Z ε (proverCore ((P, Z, ε), budget (P, Z, ε))) :=
  proverCore_correct_of_budget P hP Z ε hε (budgetOK_budget hP (Z, ε))

end SoS.Solver.Prover
