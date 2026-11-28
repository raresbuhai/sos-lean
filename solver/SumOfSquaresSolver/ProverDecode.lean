module

public import SumOfSquaresSolver.ProverSpec
public import SumOfSquaresSolver.Soundness
public import SumOfSquares.Gram

/-!
# The prover's output is a sum-of-squares proof

The data of a proof (`SoS.Solver.ProofData.IsProof`, `SumOfSquaresSolver/ProverSpec.lean`) is a
certificate of the core's proofs: `SoS.Solver.ProofData.IsProof.derives` gives
`SoS.Derives` from the system of the problem, in degree `ℓ`, with the width and the size computed
from the data (`SoS.Solver.ProofData.width`, `SoS.Solver.ProofData.size`). The Gram polynomial
`∑_{a,b} Q_ab x^(m_a) x^(m_b)` of a positive semidefinite matrix is a sum of squares
(`SoS.isSumSq_kernel`), and the product of the listed inequalities is proved factor by factor
(`SoS.Solver.ProofData.Decode.derives_ineqProd`). So each Gram term is a proof
(`SoS.Solver.ProofData.Decode.derives_gram`), each nonzero multiplier gives a term `r_j H_j`, and
the zero multipliers, of any degree, contribute nothing.

Refutations:

* `SoS.Solver.ProofData.IsProof.derives_neg_one`: a proof of `-1 + ε ≥ 0` with `ε < 1` is a
  refutation, `-1 ≥ 0`, with the size divided by `1 - ε`.
* `SoS.Solver.ProverCorrect.not_derives_neg_one`: for `g = -1`, the output `none` reports that the
  system has no degree-`ℓ` refutation of size at most `Z`.
* `SoS.Solver.Correct.eq_none_of_derives_neg_one`: the solver's output is `none` whenever the
  system has a refutation of degree at most `ℓ` and size `Z` with `(η + γ) Z < 1`, by soundness
  (`SoS.Solver.Correct.neg_le_of_derives`).
-/

@[expose] public section

namespace SoS.Solver

open MvPolynomial

namespace ProofData

variable (P : Problem) (π : ProofData)

/-- The size of the proof: `∑_S ‖s_S‖₁ ∏_{i ∈ S} ‖A_i‖₁ + ∑_j ‖r_j‖₁ ‖H_j‖₁`, that of the
certificate (`SoS.Certificate.size`). -/
noncomputable def size : ℝ :=
  (π.1.map fun t ↦ coeffNorm1 (t.gram P.numVars) *
      (t.indices.map fun i ↦ coeffNorm1 (P.ineqList.getD i 0)).prod).sum +
    (List.zipWith (fun r h ↦ coeffNorm1 (r.toPoly P.numVars) * coeffNorm1 h) π.2 P.eqList).sum

/-- The width of the proof: the largest number of inequalities in a Gram term. -/
def width : ℕ := (π.1.map fun t ↦ t.indices.length).foldr max 0

variable {P π}

namespace Decode

/-- Every element of a list of naturals is at most its maximum `l.foldr max 0`. -/
theorem le_foldr_max {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- The Gram polynomial of a positive semidefinite matrix is a sum of squares. -/
theorem isSumSq_gram (n : ℕ) {t : GramTerm} (hpsd : t.matrix.PosSemidef) :
    IsSumSq (t.gram n) := by
  have hsym : ∀ a b, t.matrix a b = t.matrix b a := fun a b ↦ by
    simpa using congrFun (congrFun hpsd.1.eq b) a
  have hpos : ∀ x : Fin t.monomials.length → ℝ,
      0 ≤ ∑ a, ∑ b, t.matrix a b * (x a * x b) := fun x ↦ by
    have := hpsd.dotProduct_mulVec_nonneg x
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum] at this
    exact this.trans_eq (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring)
  exact isSumSq_kernel hsym hpos fun a ↦ monomialOf n t.monomials[a]

/-- **A product of inequalities is a proof**: `∏_{i ∈ S} A_i`, for a list `S` of indices of
inequalities (repetitions allowed), with one hypothesis for each index. -/
theorem derives_ineqProd {S : List ℕ} (hlt : ∀ i ∈ S, i < P.ineqs.length) :
    Derives P.system (ineqDegree P S) S.length
      ((S.map fun i ↦ coeffNorm1 (P.ineqList.getD i 0)).prod) (ineqProd P S) := by
  induction S with
  | nil => simpa [ineqDegree, ineqProd] using Derives.one P.system
  | cons i S ih =>
    have hi : i < P.ineqList.length := by
      rw [Problem.ineqList, List.length_map]; exact hlt i List.mem_cons_self
    have hmem : P.ineqList.getD i 0 ∈ P.system.ineq := by
      change P.ineqList.getD i 0 ∈ P.ineqList
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    have h := (Derives.of_mem hmem le_rfl (q := 1) le_rfl).mul
      (ih fun j hj ↦ hlt j (List.mem_cons_of_mem _ hj))
    have e1 : ineqDegree P (i :: S) = (P.ineqList.getD i 0).totalDegree + ineqDegree P S := by
      simp [ineqDegree]
    have e2 : ineqProd P (i :: S) = P.ineqList.getD i 0 * ineqProd P S := by
      simp [ineqProd]
    rw [e1, e2, List.length_cons, add_comm S.length 1, List.map_cons, List.prod_cons]
    exact h

/-- **A Gram term is a proof**: `s_S ∏_{i ∈ S} A_i`, for a list `S` of indices of inequalities and a
positive semidefinite matrix. -/
theorem derives_gram {t : GramTerm} (hlt : ∀ i ∈ t.indices, i < P.ineqs.length)
    (hpsd : t.matrix.PosSemidef)
    (hdeg : (t.gram P.numVars).totalDegree + ineqDegree P t.indices ≤ P.degree) {q : ℕ}
    (hq : t.indices.length ≤ q) :
    Derives P.system P.degree q (coeffNorm1 (t.gram P.numVars) *
      (t.indices.map fun i ↦ coeffNorm1 (P.ineqList.getD i 0)).prod)
      (t.gram P.numVars * ineqProd P t.indices) :=
  (((derives_ineqProd hlt).mul_left (isSumSq_gram P.numVars hpsd)).mono_degree hdeg).mono_width hq

end Decode

/-- **The data of a proof is a proof**: if `π` is a degree-`ℓ` proof of `f ≥ 0` from the system of
`P`, then `f ≥ 0` from the system, in degree `ℓ`, with the width and the size of `π`. -/
theorem IsProof.derives {f : MvPolynomial (Fin P.numVars) ℝ}
    (h : π.IsProof P f) : Derives P.system P.degree π.width (π.size P) f := by
  have hgram := Derives.list_sum π.1 fun t ht ↦ Decode.derives_gram
    (h.indices t ht).2 (h.posSemidef t ht) (h.degree_gram t ht)
    (Decode.le_foldr_max (List.mem_map_of_mem (f := fun t : GramTerm ↦ t.indices.length) ht))
  have hmul : Derives P.system P.degree π.width
      (List.zipWith (fun r h ↦ coeffNorm1 (r.toPoly P.numVars) * coeffNorm1 h) π.2 P.eqList).sum
      (List.zipWith (fun r h ↦ r.toPoly P.numVars * h) π.2 P.eqList).sum := by
    rw [← List.map_uncurry_zip_eq_zipWith, ← List.map_uncurry_zip_eq_zipWith]
    refine Derives.list_sum _ fun p hp ↦ ?_
    by_cases hr : p.1.toPoly P.numVars = 0
    · simpa [Function.uncurry, hr] using Derives.zero P.system P.degree π.width le_rfl
    · exact Derives.ideal (List.of_mem_zip hp).2 _ (h.degree_mul p hp hr)
  exact (hgram.add hmul).congr h.value_eq

/-- **A refutation**: a proof of `-1 + ε ≥ 0` with `ε < 1` gives `-1 ≥ 0`, with the size divided
by `1 - ε`. -/
theorem IsProof.derives_neg_one {ε : ℝ} (hε : ε < 1)
    (h : π.IsProof P (-1 + C ε)) :
    Derives P.system P.degree π.width (π.size P / (1 - ε)) (-1) := by
  have hε' : 0 < 1 - ε := sub_pos.2 hε
  have h1 := h.derives.C_mul (one_div_nonneg.2 hε'.le)
  have e : C (1 / (1 - ε)) * (-1 + C ε : MvPolynomial (Fin P.numVars) ℝ) = -1 := by
    rw [← C_1, ← C_neg, ← C_add, ← C_mul]
    congr 1
    field_simp
    ring
  rw [e, one_div_mul_eq_div] at h1
  exact h1

end ProofData

/-- **No small refutation**: for the objective `g = -1`, the output `none` of the prover reports
that the system has no degree-`ℓ` refutation of size at most `Z`. -/
theorem ProverCorrect.not_derives_neg_one {P : Problem} {Z ε : ℚ}
    (hg : P.linearPart = -1) (h : ProverCorrect P Z ε none) (q : ℕ) :
    ¬ Derives P.system P.degree q Z (-1) := by
  rw [← hg]
  exact h q

/-- **A small refutation forces `none`**: if the system of `P` refutes itself, `-1 ≥ 0`, in degree
at most `ℓ` with size `Z`, and `(η + γ) Z < 1`, then the only correct output of the solver is
`none`. -/
theorem Correct.eq_none_of_derives_neg_one {P : Problem} {η γ : ℚ} {out : Output}
    (h : Correct P η γ out) {k q : ℕ} (hk : k ≤ P.degree) {Z : ℝ}
    (hd : Derives P.system k q Z (-1)) (hZ : (η + γ) * Z < 1) : out = none := by
  cases out with
  | none => rfl
  | some M =>
    exfalso
    obtain ⟨E, -, hE, -⟩ := h
    have h1 := hd.neg_le_apply (le_max_right _ _)
      (hE.weaken (le_max_left ((η : ℝ) + γ) 0)) hk
    rw [map_neg, E.map_one] at h1
    have hZ0 : 0 ≤ Z := hd.size_nonneg
    rcases le_total ((η : ℝ) + γ) 0 with hle | hle
    · rw [max_eq_right hle] at h1; linarith
    · rw [max_eq_left hle] at h1; linarith

end SoS.Solver
