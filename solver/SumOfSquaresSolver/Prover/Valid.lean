module

public import SumOfSquaresSolver.Prover.Semantics

/-!
# The reduced problem is valid, and its budget suffices

For a valid problem `P` and a budget `L` that suffices for it, the reduced problem `P'`
(`SoS.Solver.Prover.reduced`) is a valid problem of the solver (`SoS.Solver.Prover.reduced_valid`):
degree `2`, its ball constraint `B' - ‖y‖²`, a single inequality, no objective, and at least one
variable, `z` for the monomial `1` of the block `∅`. Its budget `L' = (|P'| + 4)³`
(`SoS.Solver.Prover.budgetR`) suffices (`SoS.Solver.Prover.budgetOK_reduced`, by
`SoS.Solver.Correctness.budgetOK_of_le`, as `P'` has `n' ≤ |P'|` variables and one inequality).
The accuracies are positive (`SoS.Solver.Prover.eta_pos`).
-/

@[expose] public section

namespace SoS.Solver.Prover

open MvPolynomial SoS.Solver.Poly SoS.Solver.Coords SoS.Solver.Core SoS.Solver.Correctness

variable {x : Input × ℕ}

theorem mu_pos (hε : 0 < x.1.2.2) : 0 < mu x := by
  unfold mu
  positivity

/-- **The accuracy of the solver is positive.** -/
theorem eta_pos (hε : 0 < x.1.2.2) : 0 < eta x := by
  have hs : 0 ≤ ((alphas x).map fun α => rawAbs1 (hEq x α)).sum :=
    List.sum_nonneg fun q hq => by
      obtain ⟨α, -, rfl⟩ := List.mem_map.1 hq
      exact List.sum_nonneg fun c hc => by
        obtain ⟨t, -, rfl⟩ := List.mem_map.1 hc
        exact abs_nonneg _
  unfold eta
  have := mu_pos hε
  positivity

section Budget

variable (hP : x.1.1.Valid) (hL : BudgetOK x.1.1 x.2)
include hP hL

/-- The reduced problem has a variable: `z` for the monomial `1` of the block `∅`. -/
theorem nVars_pos : 0 < nVars x := by
  have h1 : List.replicate x.1.1.numVars 0 ∈ ms x [] := by
    rw [ms_nil hP hL, Mono.mem_all]
    simp
  have h0 : 0 < gsz x 0 := List.length_pos_of_mem h1
  have hmem : gsz x 0 ∈ (List.range (blocks x).length).map (gsz x) :=
    List.mem_map.2 ⟨0, List.mem_range.2 (by simp [blocks]), rfl⟩
  calc 0 < gsz x 0 := h0
    _ ≤ nZ x := List.le_sum_of_mem hmem
    _ ≤ nVars x := nZ_le_nVars

/-- **The reduced problem is valid.** -/
theorem reduced_valid : (reduced x).Valid where
  even_degree := even_two
  two_le_degree := le_rfl
  totalDegree_objective_le q hq := by
    obtain rfl : q = [] := List.mem_singleton.1 hq
    simp [RawPoly.toPoly]
  ball := ⟨bigB x, by
    rw [ineqList_reduced, toPoly_ballR]
    exact List.mem_singleton.2 rfl⟩
  nodup := by
    rw [ineqList_reduced]
    exact List.nodup_singleton _
  const_nonneg f hf _ := by
    rw [ineqList_reduced] at hf
    obtain rfl : f = (ballR x).toPoly (nVars x) := List.mem_singleton.1 hf
    change (0 : ℝ) ≤ ((ballR x).toPoly (nVars x)).coeff 0
    rw [toPoly_ballR]
    have : (0 : ℝ) ≤ bigB x := by
      unfold bigB
      positivity
    simpa [coeff_X_pow, @eq_comm _ (0 : Fin (nVars x) →₀ ℕ)] using this
  numVars_pos := nVars_pos hP hL

/-- **The budget of the solver on the reduced problem suffices.** -/
theorem budgetOK_reduced : BudgetOK (reduced x) (budgetR x) := by
  have hn : nVars x ≤ (encProblem (reduced x)).length := numVars_le_length (reduced_valid hP hL)
  unfold budgetR
  refine budgetOK_of_le ?_ ?_
  · change (nVars x + 1 + 2) ^ 3 ≤ ((encProblem (reduced x)).length + 4) ^ 3
    exact Nat.pow_le_pow_left (by omega) 3
  · change ((encProblem (reduced x)).length + 2) ^ 1 ≤ ((encProblem (reduced x)).length + 4) ^ 3
    rw [pow_one]
    exact (Nat.le_add_right _ 2).trans (Nat.le_self_pow (by norm_num) _)

end Budget

end SoS.Solver.Prover
