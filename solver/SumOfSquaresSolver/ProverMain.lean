module

public import SumOfSquaresSolver.Prover.Correct
public import SumOfSquaresSolver.Prover.PolyTime

/-!
# Finding sum-of-squares proofs: the theorem

The proof of the statement of `SumOfSquaresSolver/ProverSpec.lean`: `SoS.Solver.exists_prover`
proves `SoS.Solver.ProverExists`, with the machine of
`SoS.Solver.exists_computableInTimeAndSpace_of_budget` running `SoS.Solver.Prover.proverCore` with
the budget `SoS.Solver.budget`, which is correct (`SoS.Solver.Prover.proverCore_correct`).
-/

@[expose] public section

namespace SoS.Solver

/-- **Finding sum-of-squares proofs** (`SoS.Solver.ProverExists`). The machine runs
`SoS.Solver.Prover.proverCore` with the budget `SoS.Solver.budget`
(`SoS.Solver.Prover.proverCore_polytime`, `SoS.Solver.exists_computableInTimeAndSpace_of_budget`):
the solver on the reduced problem, whose degree-`2` pseudo-moments are the Gram matrices and
multipliers of the proof; its answer is correct (`SoS.Solver.Prover.proverCore_correct`). -/
theorem exists_prover : ProverExists := by
  obtain ⟨C, hC⟩ := exists_computableInTimeAndSpace_of_budget Prover.proverCore_polytime
  exact ⟨C, fun x => Prover.proverCore (x, budget x), hC,
    fun P hP _ Z ε hε => Prover.proverCore_correct P hP Z ε hε⟩

end SoS.Solver
