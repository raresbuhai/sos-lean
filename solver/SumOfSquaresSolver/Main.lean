module

public import SumOfSquaresSolver.Algorithm.Correct

/-!
# The theorems

The proofs of the statements of `SumOfSquaresSolver/Spec.lean`: `SoS.Solver.exists_solver_quadratic`
proves `SoS.Solver.SolverExistsQuadratic`, with the machine of
`SoS.Solver.exists_computableInTimeAndSpace_of_budget` running `SoS.Solver.Core.core` with the
budget `SoS.Solver.budget`, which is correct (`SoS.Solver.Correctness.core_correct`); and
`SoS.Solver.exists_solver` proves `SoS.Solver.SolverExists`.
-/

@[expose] public section

namespace SoS.Solver

/-- **The sum-of-squares algorithm, for the objectives `Ẽ[q₀] + ∑ⱼ Ẽ[qⱼ]²`**
(`SoS.Solver.SolverExistsQuadratic`). The machine runs `SoS.Solver.Core.core` with the budget
`SoS.Solver.budget` (`SoS.Solver.PolyTime.core_polytime`,
`SoS.Solver.exists_computableInTimeAndSpace_of_budget`), and its answer is correct
(`SoS.Solver.Correctness.core_correct`). The squared terms are the form of the algorithm used by
Buhai, Kothari, and Steurer (*Algorithms approaching the threshold for semi-random planted clique*,
STOC 2023; arXiv 2212.05619v2, §2.3 and Algorithm 5.2). -/
theorem exists_solver_quadratic : SolverExistsQuadratic := by
  obtain ⟨C, hC⟩ := exists_computableInTimeAndSpace_of_budget SoS.Solver.PolyTime.core_polytime
  exact ⟨C, fun x => SoS.Solver.Core.core (x, budget x), hC,
    fun P hP η γ hη hγ => SoS.Solver.Correctness.core_correct P hP η γ hη hγ⟩

/-- **The sum-of-squares algorithm** (`SoS.Solver.SolverExists`), for linear objectives. -/
theorem exists_solver : SolverExists := by
  obtain ⟨C, solve, hC, hsolve⟩ := exists_solver_quadratic
  exact ⟨C, solve, hC, fun P hP _ η γ hη hγ => hsolve P hP η γ hη hγ⟩

end SoS.Solver
