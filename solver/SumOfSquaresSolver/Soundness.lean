module

public import SumOfSquares.Soundness
public import SumOfSquaresSolver.Spec

/-!
# Sum-of-squares proofs applied to the output

A correct output `some M` is the pseudo-moments of a pseudo-expectation that satisfies the system
of the problem up to `η + γ` (`SoS.Solver.Correct`), so the sum-of-squares proofs from that system
apply to it, by approximate soundness (`SoS.Derives.neg_le_apply`, `SoS.DerivesEq.abs_apply_le`).
The pseudo-moments are applied to a polynomial `g = ∑_α g_α xᵅ` as `∑_α g_α M_α`.

* `SoS.Solver.Correct.neg_le_of_derives`: if the system proves `g ≥ 0` in degree `k ≤ ℓ` with
  size `Z`, then `∑_α g_α M_α ≥ -(η + γ) Z`.
* `SoS.Solver.Correct.abs_le_of_derivesEq`: if the system proves `b = 0` in degree `k ≤ ℓ` with
  size `Z`, then `|∑_α b_α M_α| ≤ (η + γ) Z`.

A proof from a smaller system applies through `SoS.Derives.of_subset` and
`SoS.DerivesEq.of_subset`.
-/

@[expose] public section

namespace SoS.Solver

open MvPolynomial

/-- If `M` is the polynomial of the pseudo-moments of `Ẽ`, then `Ẽ f = ∑_α f_α M_α` for every
polynomial `f` of degree at most `ℓ`. -/
theorem HasMoments.apply_eq_sum {n ℓ : ℕ} {E : PseudoExpectation (Fin n) ℓ}
    {M : MvPolynomial (Fin n) ℝ} (hM : HasMoments E M) {f : MvPolynomial (Fin n) ℝ}
    (hf : f.totalDegree ≤ ℓ) : E f = ∑ α ∈ f.support, f.coeff α * M.coeff α := by
  rw [← E.coe_toLinearMap, apply_eq_sum_coeff_mul E.toLinearMap f, E.coe_toLinearMap]
  exact Finset.sum_congr rfl fun α hα ↦ by rw [hM.1 α ((le_totalDegree hα).trans hf)]

/-- **Sum-of-squares proofs apply to the output**: if the output `some out` is correct for the
problem `P` with accuracies `η, γ`, where `η + γ ≥ 0`, and the system of `P` proves `g ≥ 0` in
degree `k ≤ ℓ` with size `Z`, then the pseudo-moments of the output, applied to `g`, are at least
`-(η + γ) Z`. -/
theorem Correct.neg_le_of_derives {P : Problem} {η γ : ℚ} {out : RawPoly}
    (h : Correct P η γ (some out)) (hηγ : 0 ≤ η + γ) {k q : ℕ} (hk : k ≤ P.degree) {Z : ℝ}
    {g : MvPolynomial (Fin P.numVars) ℝ} (hg : Derives P.system k q Z g) :
    -((η + γ) * Z) ≤ ∑ α ∈ g.support, g.coeff α * (out.toPoly P.numVars).coeff α := by
  obtain ⟨E, hM, hE, -⟩ := h
  rw [← hM.apply_eq_sum (hg.totalDegree_le.trans hk)]
  exact hg.neg_le_apply (by exact_mod_cast hηγ) hE hk

/-- **Derived equalities apply to the output**: if the output `some out` is correct for the
problem `P` with accuracies `η, γ`, where `η + γ ≥ 0`, and the system of `P` proves `b = 0` in
degree `k ≤ ℓ` with size `Z`, then the pseudo-moments of the output, applied to `b`, are at most
`(η + γ) Z` in absolute value. -/
theorem Correct.abs_le_of_derivesEq {P : Problem} {η γ : ℚ} {out : RawPoly}
    (h : Correct P η γ (some out)) (hηγ : 0 ≤ η + γ) {k : ℕ} (hk : k ≤ P.degree) {Z : ℝ}
    {b : MvPolynomial (Fin P.numVars) ℝ} (hb : DerivesEq P.system k Z b) :
    |∑ α ∈ b.support, b.coeff α * (out.toPoly P.numVars).coeff α| ≤ (η + γ) * Z := by
  obtain ⟨E, hM, hE, -⟩ := h
  rw [← hM.apply_eq_sum (hb.totalDegree_le.trans hk)]
  exact hb.abs_apply_le (by exact_mod_cast hηγ) hE hk

end SoS.Solver
