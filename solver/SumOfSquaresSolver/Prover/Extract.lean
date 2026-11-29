module

public import SumOfSquaresSolver.Prover.Semantics
public import SumOfSquaresSolver.Prover.Spread
public import SumOfSquaresSolver.Prover.Valid

/-!
# The output is a proof

If the solver outputs the pseudo-moments `M` of a degree-`2` pseudo-expectation `Ẽ` that satisfies
the reduced problem up to `2η`, then `SoS.Solver.Prover.extract` turns them into a proof of
`g + ε ≥ 0` (`SoS.Solver.Prover.extract_isProof`).

**Proof.** One lemma per field of `SoS.Solver.ProofData.IsProof`, with the helpers in
`SoS.Solver.Prover.Extract`.
* *Positive semidefinite* (`SoS.Solver.Prover.Extract.posSemidef_extract`). The matrix read for
  the block `k` is `(Ẽ[z_{k,a} z_{k,b}])_{a,b}` (`SoS.Solver.HasMoments`, as `z_{k,a} z_{k,b}` has
  degree `2`), positive semidefinite as `vᵀ Q v = Ẽ[(∑_a v_a z_{k,a})²] ≥ 0`, the variables
  `z_{k,a}` being below `nVars` (`SoS.Solver.Prover.zOff_add_lt`). For the block `∅`, `μ I + E` is
  positive semidefinite too (`SoS.Solver.Prover.posSemidef_smul_one_add`), since every row of the
  spread residual `E` has `∑_b |E a b| ≤ ∑_γ |e_γ| ≤ μ` (`SoS.Solver.Prover.sum_abs_spread_le`).
* *The residual is small* (`SoS.Solver.Prover.Extract.sum_abs_coeff_resid_le`). By
  `SoS.Solver.Prover.apply_hEq` and `SoS.Solver.Prover.toPoly_resid`, the coefficient of `xᵅ` in
  the residual `e` is `-Ẽ h_α`, and `|Ẽ (1 · h_α)| ≤ 2η ‖h_α‖₂ ≤ 2η ‖h_α‖₁`
  (`SoS.PseudoExpectation.ApproxSatisfies`, as `h_α` has degree at most `2`:
  `SoS.Solver.Prover.totalDegree_hEq_le`), with `‖h_α‖₁` at most the sum of the absolute values of
  the coefficients of its terms. The sums `γ` of pairs of exponent vectors of the block `∅` are
  distinct monomials of degree at most `ℓ`, so `∑_γ |e_γ| ≤ 2η ∑_α ‖h_α‖₁ ≤ μ` by the choice of
  `η` (`SoS.Solver.Prover.eta`).
* *The identity is exact* (`SoS.Solver.Prover.Extract.value_extract`). The residual has degree at
  most `ℓ` (`SoS.Solver.Prover.totalDegree_gramValue_sub_tgt_le`), and every monomial of degree at
  most `ℓ`, even, is `x^(m_a + m_b)` for exponent vectors of the block `∅`
  (`Finsupp.exists_add_eq_of_degree_le_add`), so the spread residual has Gram polynomial `e`
  (`SoS.Solver.Prover.sum_spread`). With `μ I` giving `μ ∑_β x^(2β)`, the value is
  `Gram value + μ ∑_β x^(2β) + e = target + μ ∑_β x^(2β) = g + ε` (`SoS.Solver.Prover.toPoly_tgt`).
* *Degrees and indices.* The Gram matrix of a block `S` has exponent vectors of degree at most
  `⌊(ℓ - deg S) / 2⌋`, and the multiplier of `H_j` of degree at most `ℓ - deg H_j`, or none
  (`SoS.Solver.Prover.ms_eq`, `SoS.Solver.Prover.mr_eq`, `SoS.Solver.Prover.dsum_eq_ineqDegree`).
  The indices of a block are distinct indices of inequalities (`SoS.Solver.Prover.idx`), and the
  rows of its matrix have the length of its list of exponent vectors.

The matrices of the block `∅` are indexed by `Fin (ms x (blk x 0)).length`, never by
`Fin (ms x []).length` next to `Fin (gsz x 0)`: unifying those two makes Lean unfold the exponent
vectors (`SoS.Solver.Mono.allB`) and time out.
-/

@[expose] public section

namespace SoS.Solver.Prover

open MvPolynomial SoS.Solver.Poly SoS.Solver.Coords SoS.Solver.Core SoS.Solver.Correctness

namespace Extract

/-! ### Monomials and exponent vectors -/

theorem monomialOf_eq (n : ℕ) (e : List ℕ) :
    monomialOf n e = monomial (Mono.toFinsupp n e) 1 := by
  rw [monomialOf, monomial_eq, C_1, one_mul,
    Finsupp.prod_fintype _ _ fun i => by simp only [pow_zero]]
  simp only [List.getD_eq_getElem?_getD, Mono.toFinsupp_apply]

theorem monomialOf_mul (n : ℕ) (u v : List ℕ) :
    monomialOf n u * monomialOf n v = monomial (Mono.toFinsupp n (addE n u v)) 1 := by
  rw [monomialOf_eq, monomialOf_eq, monomial_mul_monomial, toFinsupp_addE, one_mul]

theorem totalDegree_monomialOf {n : ℕ} {e : List ℕ} (he : e.length = n) :
    (monomialOf n e).totalDegree = e.sum := by
  rw [monomialOf_eq, totalDegree_monomial _ one_ne_zero]
  exact Mono.degree_toFinsupp he

theorem sum_addE {n : ℕ} {a b : List ℕ} (ha : a.length = n) (hb : b.length = n) :
    (addE n a b).sum = a.sum + b.sum := by
  rw [← Mono.degree_toFinsupp (length_addE n a b), toFinsupp_addE, map_add,
    Mono.degree_toFinsupp ha, Mono.degree_toFinsupp hb]

theorem addE_comm (n : ℕ) (a b : List ℕ) : addE n a b = addE n b a := by
  simp only [addE, add_comm]

theorem list_sum_range {R : Type*} [AddCommMonoid R] (f : ℕ → R) (m : ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  rw [sum_range_map, Fin.sum_univ_eq_sum_range]

theorem sum_range_ite_le (N p : ℕ) :
    ((List.range N).map fun i => if i = p then 1 else 0).sum ≤ 1 := by
  rw [list_sum_range, Finset.sum_ite_eq']
  split_ifs <;> omega

theorem length_pairV (N p q : ℕ) : (pairV N p q).length = N := by
  simp only [pairV, List.length_map, List.length_range]

theorem length_unitV (N p : ℕ) : (unitV N p).length = N := by
  simp only [unitV, List.length_map, List.length_range]

theorem sum_pairV_le (N p q : ℕ) : (pairV N p q).sum ≤ 2 := by
  rw [pairV, List.sum_map_add]
  have := sum_range_ite_le N p
  have := sum_range_ite_le N q
  omega

theorem sum_unitV_le (N p : ℕ) : (unitV N p).sum ≤ 1 := sum_range_ite_le N p

theorem pairV_comm (N p q : ℕ) : pairV N p q = pairV N q p := by
  simp only [pairV, add_comm]

theorem monomial_pairV {N p q : ℕ} (hp : p < N) (hq : q < N) :
    monomial (Mono.toFinsupp N (pairV N p q)) (1 : ℝ) = X ⟨p, hp⟩ * X ⟨q, hq⟩ := by
  rw [X, X, monomial_mul_monomial, one_mul]
  refine congrArg (fun s => monomial s (1 : ℝ)) ?_
  ext i
  simp only [pairV, eq_comm, Mono.toFinsupp_apply, List.getD_eq_getElem?_getD, List.length_map,
    List.length_range, Fin.is_lt, getElem?_pos, List.getElem_map, List.getElem_range,
    Option.getD_some, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Fin.ext_iff]

theorem rawAbs1_nonneg (p : RawPoly) : 0 ≤ rawAbs1 p :=
  List.sum_nonneg fun c hc => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hc
    exact abs_nonneg _

theorem coeffNorm1_toPoly_le_rawAbs1 (n : ℕ) (p : RawPoly) :
    coeffNorm1 (p.toPoly n) ≤ (rawAbs1 p : ℝ) := by
  rw [toPoly_eq_sum_monomial]
  refine (coeffNorm1_list_sum_le _).trans (le_of_eq ?_)
  rw [List.map_map, rawAbs1, Rat.cast_list_sum, List.map_map]
  congr 1
  exact List.map_congr_left fun t _ => by
    simp only [Function.comp_apply, coeffNorm1_monomial, Rat.cast_abs]

theorem mem_pairSums {n : ℕ} {ms : List (List ℕ)} {γ : List ℕ} :
    γ ∈ pairSums n ms ↔ ∃ a ∈ ms, ∃ b ∈ ms, addE n a b = γ := by
  simp only [pairSums, List.mem_flatMap, List.mem_map]

variable {x : Input × ℕ}

/-! ### The moments read from `M` -/

section Moments

variable {E : PseudoExpectation (Fin (nVars x)) 2} {M : RawPoly}

theorem apply_zz (hM : HasMoments E (M.toPoly (nVars x))) (k a b : ℕ) :
    E (zz x k a b) = readQ x M k a b := by
  rw [zz, hM.1 _ ((Mono.degree_toFinsupp (length_pairV _ _ _)).trans_le (sum_pairV_le _ _ _)),
    coeff_toPoly M (length_pairV _ _ _), readQ]

theorem apply_wv (hM : HasMoments E (M.toPoly (nVars x))) (j b : ℕ) :
    E (wv x j b) = readR x M j b := by
  rw [wv, hM.1 _ ((Mono.degree_toFinsupp (length_unitV _ _)).trans_le
    ((sum_unitV_le _ _).trans one_le_two)), coeff_toPoly M (length_unitV _ _), readR]

/-- The matrix read for a block is positive semidefinite: `vᵀ Q v = Ẽ[(∑_a v_a z_{k,a})²]`. -/
theorem posSemidef_readQ (hM : HasMoments E (M.toPoly (nVars x))) {k : ℕ}
    (hk : k < (blocks x).length) :
    (Matrix.of fun a b : Fin (gsz x k) => (readQ x M k a b : ℝ)).PosSemidef := by
  have hlt (a : Fin (gsz x k)) : zOff x k + a < nVars x :=
    (zOff_add_lt hk a.isLt).trans_le nZ_le_nVars
  let p (a : Fin (gsz x k)) : Fin (nVars x) := ⟨zOff x k + a, hlt a⟩
  have hQ (a b : Fin (gsz x k)) : (readQ x M k a b : ℝ) = E (X (p a) * X (p b)) := by
    rw [← apply_zz hM, zz, monomial_pairV (hlt a) (hlt b)]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun a b => ?_)
    fun v => ?_
  · simp only [Matrix.of_apply, star_trivial, readQ, pairV_comm]
  · let f : MvPolynomial (Fin (nVars x)) ℝ := ∑ a, C (v a) * X (p a)
    have hf : 2 * f.totalDegree ≤ 2 := by
      have : f.totalDegree ≤ 1 := totalDegree_finsetSum_le fun a _ =>
        (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X, zero_add])
      omega
    refine (E.map_mul_self_nonneg hf).trans_eq ?_
    rw [Finset.sum_mul_sum]
    simp only [map_sum, dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum,
      hQ]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hab : C (v a) * X (p a) * (C (v b) * X (p b)) = C (v a * v b) * (X (p a) * X (p b)) := by
      rw [C_mul]
      ring
    rw [hab, E.map_C_mul]
    ring

end Moments

/-! ### The residual is small -/

theorem two_mul_eta_mul_le (hε : 0 < x.1.2.2) :
    2 * eta x * ((alphas x).map fun α => rawAbs1 (hEq x α)).sum ≤ mu x := by
  set S := ((alphas x).map fun α => rawAbs1 (hEq x α)).sum
  have hS : 0 ≤ S := List.sum_nonneg fun q hq => by
    obtain ⟨α, -, rfl⟩ := List.mem_map.1 hq
    exact rawAbs1_nonneg _
  have hμ := mu_pos hε
  rw [eta]
  calc 2 * (mu x / (2 * S + 2)) * S = mu x * (2 * S / (2 * S + 2)) := by ring
    _ ≤ mu x * 1 :=
      mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) hμ.le
    _ = mu x := mul_one _

/-- The entries of the spread residual are symmetric. -/
theorem spread_comm (M : RawPoly) (a b : ℕ) : spread x M a b = spread x M b a := by
  simp only [spread, addE_comm (nV x) ((ms x []).getD a [])]

section Budget

variable (hP : x.1.1.Valid) (hL : BudgetOK x.1.1 x.2)
include hP hL

theorem length_of_mem_alphas {α : List ℕ} (hα : α ∈ alphas x) : α.length = x.1.1.numVars := by
  rw [alphas_eq hP hL] at hα
  exact (Mono.mem_all.1 hα).1

theorem length_of_mem_ms_nil {m : List ℕ} (hm : m ∈ ms x []) : m.length = x.1.1.numVars := by
  rw [ms_nil hP hL] at hm
  exact (Mono.mem_all.1 hm).1

theorem mem_alphas_of_mem_pairSums {γ : List ℕ} (hγ : γ ∈ pairSums x.1.1.numVars (ms x [])) :
    γ ∈ alphas x := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_pairSums.1 hγ
  rw [ms_nil hP hL, Mono.mem_all] at ha hb
  rw [alphas_eq hP hL, Mono.mem_all, sum_addE ha.1 hb.1, length_addE]
  exact ⟨rfl, by omega⟩

variable {E : PseudoExpectation (Fin (nVars x)) 2} {M : RawPoly}

/-- The coefficient of `xᵅ` in the residual is `-Ẽ h_α`. -/
theorem apply_hEq_eq (hM : HasMoments E (M.toPoly (nVars x))) {α : List ℕ}
    (hα : α ∈ alphas x) :
    E ((hEq x α).toPoly (nVars x)) = -(coeff x.1.1.numVars (resid x M) α : ℝ) := by
  have h := apply_hEq hP hL E.toLinearMap E.map_one hα
  simp only [PseudoExpectation.coe_toLinearMap, apply_zz hM, apply_wv hM] at h
  rw [h, ← coeff_toPoly _ (length_of_mem_alphas hP hL hα), toPoly_resid,
    AddMonoidAlgebra.coeff_sub_apply, AddMonoidAlgebra.coeff_sub_apply]
  ring

/-- `|e_α| ≤ 2η ‖h_α‖₁`, from the equality `h_α = 0` with the multiplier `1`. -/
theorem abs_coeff_resid_le (hε : 0 < x.1.2.2) (hM : HasMoments E (M.toPoly (nVars x)))
    (hE : E.ApproxSatisfies (reduced x).system ((eta x : ℝ) + eta x)) {α : List ℕ}
    (hα : α ∈ alphas x) :
    |(coeff x.1.1.numVars (resid x M) α : ℝ)| ≤ ((eta x : ℝ) + eta x) * rawAbs1 (hEq x α) := by
  have hmem : (hEq x α).toPoly (nVars x) ∈ (reduced x).system.eq := by
    change _ ∈ (reduced x).eqList
    rw [eqList_reduced]
    exact List.mem_map_of_mem hα
  have hdeg : (1 : MvPolynomial (Fin (nVars x)) ℝ).totalDegree +
      ((hEq x α).toPoly (nVars x)).totalDegree ≤ 2 := by
    rw [totalDegree_one, zero_add]
    exact totalDegree_hEq_le α
  have h := hE.2 _ hmem 1 hdeg
  rw [one_mul, apply_hEq_eq hP hL hM hα, abs_neg, coeffNorm_one, mul_one] at h
  have hη : (0 : ℝ) ≤ (eta x : ℝ) + eta x := by
    have := eta_pos hε
    positivity
  exact h.trans (mul_le_mul_of_nonneg_left
    ((coeffNorm_le_coeffNorm1 _).trans (coeffNorm1_toPoly_le_rawAbs1 _ _)) hη)

/-- **The residual is small**: `∑_γ |e_γ| ≤ μ` over the sums `γ` of pairs of exponent vectors of
the block `∅`. -/
theorem sum_abs_coeff_resid_le (hε : 0 < x.1.2.2) (hM : HasMoments E (M.toPoly (nVars x)))
    (hE : E.ApproxSatisfies (reduced x).system ((eta x : ℝ) + eta x)) :
    ∑ γ ∈ (pairSums x.1.1.numVars (ms x [])).toFinset,
      |(coeff x.1.1.numVars (resid x M) γ : ℝ)| ≤ mu x := by
  have hnd : (alphas x).Nodup := by
    rw [alphas_eq hP hL]
    exact Mono.nodup_all _ _
  calc _ ≤ ∑ γ ∈ (alphas x).toFinset, |(coeff x.1.1.numVars (resid x M) γ : ℝ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun γ hγ => List.mem_toFinset.2
          (mem_alphas_of_mem_pairSums hP hL (List.mem_toFinset.1 hγ))) fun _ _ _ => abs_nonneg _
    _ = ((alphas x).map fun γ => |(coeff x.1.1.numVars (resid x M) γ : ℝ)|).sum :=
        List.sum_toFinset _ hnd
    _ ≤ ((alphas x).map fun γ => ((eta x : ℝ) + eta x) * rawAbs1 (hEq x γ)).sum :=
        List.sum_le_sum fun γ hγ => abs_coeff_resid_le hP hL hε hM hE hγ
    _ = ((2 * eta x * ((alphas x).map fun α => rawAbs1 (hEq x α)).sum : ℚ) : ℝ) := by
        rw [List.sum_map_mul_left]
        push_cast [Rat.cast_list_sum, List.map_map, Function.comp_def]
        ring
    _ ≤ mu x := by exact_mod_cast two_mul_eta_mul_le hε

/-! ### The spread residual -/

theorem spread_eq (a b : ℕ) : (spread x M a b : ℝ) =
    (coeff x.1.1.numVars (resid x M)
      (addE x.1.1.numVars ((ms x []).getD a []) ((ms x []).getD b [])) : ℝ) /
    ((pairSums x.1.1.numVars (ms x [])).count
      (addE x.1.1.numVars ((ms x []).getD a []) ((ms x []).getD b [])) : ℝ) := by
  rw [spread, nV_eq hP hL]
  push_cast
  rfl

/-- Every row of the spread residual has `∑_b |E a b| ≤ μ`. -/
theorem sum_abs_spread_le_mu (hε : 0 < x.1.2.2) (hM : HasMoments E (M.toPoly (nVars x)))
    (hE : E.ApproxSatisfies (reduced x).system ((eta x : ℝ) + eta x))
    (a : Fin (ms x []).length) :
    ∑ b : Fin (ms x []).length, |(spread x M a b : ℝ)| ≤ mu x := by
  have hnd : (ms x []).Nodup := by
    rw [ms_nil hP hL]
    exact Mono.nodup_all _ _
  refine le_trans (le_of_eq ?_) ((sum_abs_spread_le hnd (fun m hm => length_of_mem_ms_nil hP hL hm)
    (fun γ => (coeff x.1.1.numVars (resid x M) γ : ℝ)) a).trans
      (sum_abs_coeff_resid_le hP hL hε hM hE))
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [spread_eq hP hL, abs_div, Nat.abs_cast, List.getD_eq_getElem _ _ a.isLt,
    List.getD_eq_getElem _ _ b.isLt]
  rfl

end Budget

/-! ### The Gram terms -/

theorem getD_gramRows (M : RawPoly) {k a b : ℕ} (ha : a < gsz x k) (hb : b < gsz x k) :
    ((gramRows x M k).getD a []).getD b 0 =
      readQ x M k a b + if k = 0 then (if a = b then mu x else 0) + spread x M a b else 0 := by
  simp only [gramRows, List.getD_eq_getElem?_getD, List.length_map, List.length_range, ha, hb,
    getElem?_pos, List.getElem_map, List.getElem_range, Option.getD_some]

theorem length_gramRows (M : RawPoly) (k : ℕ) : (gramRows x M k).length = gsz x k := by
  simp only [gramRows, List.length_map, List.length_range]

theorem length_of_mem_gramRows {M : RawPoly} {k : ℕ} {row : List ℚ} (h : row ∈ gramRows x M k) :
    row.length = gsz x k := by
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 h
  simp only [List.length_map, List.length_range]

theorem mem_extract_fst {M : RawPoly} {t : GramTerm} :
    t ∈ (extract x M).1 ↔
      ∃ k < (blocks x).length, (idx x (blk x k), ms x (blk x k), gramRows x M k) = t := by
  simp only [extract, List.mem_map, List.mem_range]

theorem blk_mem {k : ℕ} (hk : k < (blocks x).length) : blk x k ∈ blocks x := by
  rw [blk, List.getD_eq_getElem _ _ hk]
  exact List.getElem_mem hk

theorem blk_zero : blk x 0 = [] := rfl

theorem idx_nil : idx x [] = [] := by
  simp only [idx, List.getD_eq_getElem?_getD, List.length_nil, not_lt_zero, not_false_eq_true,
    getElem?_neg, Option.getD_none, zero_ne_one, decide_false, List.filter_false]

/-- The Gram polynomial, as a double sum over the ranges of the indices. -/
theorem gram_eq_sum_range (t : GramTerm) (n : ℕ) :
    t.gram n = ∑ a ∈ Finset.range t.monomials.length, ∑ b ∈ Finset.range t.monomials.length,
      C (((t.rows.getD a []).getD b 0 : ℚ) : ℝ) *
        (monomialOf n (t.monomials.getD a []) * monomialOf n (t.monomials.getD b [])) := by
  rw [GramTerm.gram]
  simp only [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [List.getD_eq_getElem _ _ a.isLt, List.getD_eq_getElem _ _ b.isLt]
  rfl

theorem list_sum_map_eq_sum_range {R : Type*} [AddCommMonoid R] (l : List (List ℕ))
    (f : List ℕ → R) : (l.map f).sum = ∑ a ∈ Finset.range l.length, f (l.getD a []) := by
  rw [sum_map_getElem, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [List.getD_eq_getElem _ _ a.isLt]
  rfl

section Budget

variable (hP : x.1.1.Valid) (hL : BudgetOK x.1.1 x.2)
include hP hL

variable {E : PseudoExpectation (Fin (nVars x)) 2} {M : RawPoly}

/-- **Positive semidefinite**: the matrix of every Gram term, `Q_k`, or `Q_∅ + μ I + E` for the
block `∅`. -/
theorem posSemidef_extract (hε : 0 < x.1.2.2) (hM : HasMoments E (M.toPoly (nVars x)))
    (hE : E.ApproxSatisfies (reduced x).system ((eta x : ℝ) + eta x)) {k : ℕ}
    (hk : k < (blocks x).length) :
    (GramTerm.matrix (idx x (blk x k), ms x (blk x k), gramRows x M k)).PosSemidef := by
  by_cases hk0 : k = 0
  · subst hk0
    have hQ : (Matrix.of fun a b : Fin (ms x (blk x 0)).length =>
        (readQ x M 0 a b : ℝ)).PosSemidef := posSemidef_readQ hM hk
    have hrow : ∀ a : Fin (ms x (blk x 0)).length,
        ∑ b : Fin (ms x (blk x 0)).length, |(spread x M a b : ℝ)| ≤ mu x := by
      rw [blk_zero]
      exact sum_abs_spread_le_mu hP hL hε hM hE
    have h : GramTerm.matrix (idx x (blk x 0), ms x (blk x 0), gramRows x M 0) =
        Matrix.of (fun a b : Fin (ms x (blk x 0)).length => (readQ x M 0 a b : ℝ)) +
          ((mu x : ℝ) • (1 : Matrix (Fin (ms x (blk x 0)).length) (Fin (ms x (blk x 0)).length) ℝ) +
            Matrix.of fun a b : Fin (ms x (blk x 0)).length => (spread x M a b : ℝ)) := by
      ext a b
      simp only [GramTerm.matrix]
      rw [getD_gramRows M a.isLt b.isLt, ite_eq_left rfl]
      by_cases hab : (a : ℕ) = b
      · simp only [hab, ↓reduceIte, Rat.cast_add, Matrix.add_apply, Matrix.of_apply,
          Matrix.smul_apply, Matrix.one_apply, Fin.ext_iff, smul_eq_mul, mul_one]
      · simp only [hab, ↓reduceIte, zero_add, Rat.cast_add, Matrix.add_apply, Matrix.of_apply,
          Matrix.smul_apply, ne_eq, Fin.ext_iff, not_false_eq_true, Matrix.one_apply_ne,
          smul_eq_mul, mul_zero]
    rw [h]
    refine hQ.add (posSemidef_smul_one_add (Matrix.ext fun a b => ?_) hrow)
    rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply, spread_comm]
  · have hQ : (Matrix.of fun a b : Fin (ms x (blk x k)).length =>
        (readQ x M k a b : ℝ)).PosSemidef := posSemidef_readQ hM hk
    have h : GramTerm.matrix (idx x (blk x k), ms x (blk x k), gramRows x M k) =
        Matrix.of fun a b : Fin (ms x (blk x k)).length => (readQ x M k a b : ℝ) := by
      ext a b
      simp only [GramTerm.matrix, Matrix.of_apply]
      rw [getD_gramRows M a.isLt b.isLt]
      simp only [hk0, ↓reduceIte, add_zero]
    rw [h]
    exact hQ

end Budget

/-! ### The value -/

theorem toPoly_multRaw (M : RawPoly) (j : ℕ) :
    (multRaw x M j).toPoly x.1.1.numVars = ∑ b ∈ Finset.range (mr x j).length,
      C ((readR x M j b : ℚ) : ℝ) * monomialOf x.1.1.numVars ((mr x j).getD b []) := by
  rw [multRaw, RawPoly.toPoly, List.map_map, list_sum_range]
  rfl

/-- The multipliers of the output, times the equalities. -/
theorem sum_mult_mul_eq (M : RawPoly) :
    (List.zipWith (fun r h => r.toPoly x.1.1.numVars * h) (extract x M).2 x.1.1.eqList).sum =
      ∑ j ∈ Finset.range x.1.1.eqs.length, ∑ b ∈ Finset.range (mr x j).length,
        C ((readR x M j b : ℚ) : ℝ) * (monomialOf x.1.1.numVars ((mr x j).getD b []) *
          (eqP x j).toPoly x.1.1.numVars) := by
  have h : List.zipWith (fun r h => r.toPoly x.1.1.numVars * h) (extract x M).2 x.1.1.eqList =
      (List.range x.1.1.eqs.length).map fun j =>
        (multRaw x M j).toPoly x.1.1.numVars * (eqP x j).toPoly x.1.1.numVars := by
    refine List.ext_getElem (by simp only [extract, Problem.eqList, List.zipWith_map,
      List.length_zipWith, List.length_range, min_self, List.length_map]) fun i h1 h2 => ?_
    simp only [List.length_map, List.length_range] at h2
    simp only [extract, Problem.eqList, List.zipWith_map, List.getElem_zipWith, List.getElem_range,
      eqP, List.getD_eq_getElem?_getD, List.getElem_map, List.getElem?_eq_getElem h2,
      Option.getD_some]
  rw [h, list_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [toPoly_multRaw, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem ineqProd_blk_zero : ProofData.ineqProd x.1.1 (idx x (blk x 0)) = 1 := by
  rw [blk_zero, idx_nil]
  rfl

theorem zero_lt_length_blocks : 0 < (blocks x).length := by
  rw [blocks, List.length_cons]
  omega

section Budget

variable (hP : x.1.1.Valid) (hL : BudgetOK x.1.1 x.2)
include hP hL

theorem toPoly_shift_prodOf {k : ℕ} (hk : k < (blocks x).length) (u v : List ℕ) :
    (shift (nV x) (addE (nV x) u v) (prodOf x (blk x k))).toPoly x.1.1.numVars =
      monomialOf x.1.1.numVars u * monomialOf x.1.1.numVars v *
        ProofData.ineqProd x.1.1 (idx x (blk x k)) := by
  rw [nV_eq hP hL, toPoly_shift, ← monomialOf_mul, toPoly_prodOf hP hL (blk_mem hk)]

theorem toPoly_shift_eqP (j : ℕ) (u : List ℕ) :
    (shift (nV x) u (eqP x j)).toPoly x.1.1.numVars =
      monomialOf x.1.1.numVars u * (eqP x j).toPoly x.1.1.numVars := by
  rw [nV_eq hP hL, toPoly_shift, monomialOf_eq]

/-- The Gram value, with the monomials as products. -/
theorem gramValue_eq (Q : ℕ → ℕ → ℕ → ℝ) (r : ℕ → ℕ → ℝ) :
    gramValue x Q r =
      (∑ k ∈ Finset.range (blocks x).length, ∑ a ∈ Finset.range (gsz x k),
        ∑ b ∈ Finset.range (gsz x k), C (Q k a b) *
          (monomialOf x.1.1.numVars ((ms x (blk x k)).getD a []) *
            monomialOf x.1.1.numVars ((ms x (blk x k)).getD b []) *
              ProofData.ineqProd x.1.1 (idx x (blk x k)))) +
      ∑ j ∈ Finset.range x.1.1.eqs.length, ∑ b ∈ Finset.range (mr x j).length,
        C (r j b) * (monomialOf x.1.1.numVars ((mr x j).getD b []) *
          (eqP x j).toPoly x.1.1.numVars) := by
  rw [gramValue]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    rw [toPoly_shift_prodOf hP hL (Finset.mem_range.1 hk)]
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
    rw [toPoly_shift_eqP hP hL]

/-- The spread residual has Gram polynomial `e`: every monomial of `e` has degree at most `ℓ`, so
it is `x^(m_a + m_b)` for exponent vectors of the block `∅`. -/
theorem sum_pairSums_eq_resid (M : RawPoly) :
    ∑ γ ∈ (pairSums x.1.1.numVars (ms x [])).toFinset,
      C (coeff x.1.1.numVars (resid x M) γ : ℝ) * monomial (Mono.toFinsupp x.1.1.numVars γ) 1 =
      (resid x M).toPoly x.1.1.numVars := by
  have hlen (γ : List ℕ) (hγ : γ ∈ (pairSums x.1.1.numVars (ms x [])).toFinset) :
      γ.length = x.1.1.numVars :=
    length_of_mem_alphas hP hL (mem_alphas_of_mem_pairSums hP hL (List.mem_toFinset.1 hγ))
  have hdeg : ((resid x M).toPoly x.1.1.numVars).totalDegree ≤ x.1.1.degree := by
    rw [toPoly_resid, ← neg_sub, totalDegree_neg]
    exact totalDegree_gramValue_sub_tgt_le hP hL _ _
  have hsupp : ((resid x M).toPoly x.1.1.numVars).support ⊆
      (pairSums x.1.1.numVars (ms x [])).toFinset.image (Mono.toFinsupp x.1.1.numVars) := by
    intro s hs
    have hs' : s.degree ≤ x.1.1.degree / 2 + x.1.1.degree / 2 := by
      obtain ⟨r, hr⟩ := hP.even_degree
      have : s.degree ≤ x.1.1.degree := (le_totalDegree hs).trans hdeg
      omega
    obtain ⟨u, v, rfl, hu, hv⟩ := Finsupp.exists_add_eq_of_degree_le_add hs'
    have hmem (w : Fin x.1.1.numVars →₀ ℕ) (hw : w.degree ≤ x.1.1.degree / 2) :
        List.ofFn w ∈ ms x [] := by
      rw [ms_nil hP hL, Mono.mem_all, List.length_ofFn, sum_ofFn_finsupp]
      exact ⟨rfl, hw⟩
    refine Finset.mem_image.2 ⟨addE x.1.1.numVars (List.ofFn u) (List.ofFn v),
      List.mem_toFinset.2 (mem_pairSums.2 ⟨_, hmem u hu, _, hmem v hv, rfl⟩), ?_⟩
    rw [toFinsupp_addE, toFinsupp_ofFn, toFinsupp_ofFn]
  calc _ = ∑ γ ∈ (pairSums x.1.1.numVars (ms x [])).toFinset,
        monomial (Mono.toFinsupp x.1.1.numVars γ)
          (((resid x M).toPoly x.1.1.numVars).coeff (Mono.toFinsupp x.1.1.numVars γ)) :=
        Finset.sum_congr rfl fun γ hγ => by
          rw [C_mul_monomial, mul_one, coeff_toPoly _ (hlen γ hγ)]
    _ = ∑ s ∈ (pairSums x.1.1.numVars (ms x [])).toFinset.image (Mono.toFinsupp x.1.1.numVars),
        monomial s (((resid x M).toPoly x.1.1.numVars).coeff s) :=
        (Finset.sum_image (g := Mono.toFinsupp x.1.1.numVars)
          (f := fun s => monomial s (((resid x M).toPoly x.1.1.numVars).coeff s))
          fun γ hγ γ' hγ' h => Mono.toFinsupp_inj (hlen γ hγ) (hlen γ' hγ') h).symm
    _ = ∑ s ∈ ((resid x M).toPoly x.1.1.numVars).support,
        monomial s (((resid x M).toPoly x.1.1.numVars).coeff s) :=
        (Finset.sum_subset hsupp fun s _ hs => by
          rw [notMem_support_iff.1 hs, monomial_zero]).symm
    _ = _ := ((resid x M).toPoly x.1.1.numVars).as_sum.symm

/-- The contribution of `μ I` and of the spread residual to the Gram polynomial of `∅`. -/
theorem sum_extra_eq (M : RawPoly) :
    ∑ a ∈ Finset.range (gsz x 0), ∑ b ∈ Finset.range (gsz x 0),
      C ((if a = b then (mu x : ℝ) else 0) + (spread x M a b : ℝ)) *
        (monomialOf x.1.1.numVars ((ms x (blk x 0)).getD a []) *
          monomialOf x.1.1.numVars ((ms x (blk x 0)).getD b [])) =
      C (mu x : ℝ) * sqSum x + (resid x M).toPoly x.1.1.numVars := by
  simp only [gsz, blk_zero, C_add, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [sqSum, list_sum_map_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_eq_single a (fun b _ hb => by rw [ite_eq_right (Ne.symm hb), C_0, zero_mul])
      (fun h => absurd ha h), ite_eq_left rfl, sq]
  · rw [← sum_pairSums_eq_resid hP hL M, ← sum_spread]
    simp only [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [spread_eq hP hL, monomialOf_mul, List.getD_eq_getElem _ _ a.isLt,
      List.getD_eq_getElem _ _ b.isLt]
    rfl

/-- The Gram polynomial of a block times its product: the moments, and for the block `∅` the
contribution of `μ I` and of the spread residual. -/
theorem gram_mul_ineqProd (M : RawPoly) (k : ℕ) :
    GramTerm.gram (idx x (blk x k), ms x (blk x k), gramRows x M k) x.1.1.numVars *
        ProofData.ineqProd x.1.1 (idx x (blk x k)) =
      (∑ a ∈ Finset.range (gsz x k), ∑ b ∈ Finset.range (gsz x k),
        C ((readQ x M k a b : ℚ) : ℝ) *
          (monomialOf x.1.1.numVars ((ms x (blk x k)).getD a []) *
            monomialOf x.1.1.numVars ((ms x (blk x k)).getD b []) *
              ProofData.ineqProd x.1.1 (idx x (blk x k)))) +
      if k = 0 then C (mu x : ℝ) * sqSum x + (resid x M).toPoly x.1.1.numVars else 0 := by
  rw [gram_eq_sum_range]
  by_cases hk0 : k = 0
  · subst hk0
    rw [ite_eq_left rfl, ← sum_extra_eq hP hL M, ineqProd_blk_zero, mul_one,
      ← Finset.sum_add_distrib]
    dsimp only [gsz, GramTerm.monomials, GramTerm.rows]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [getD_gramRows M (Finset.mem_range.1 ha) (Finset.mem_range.1 hb), ite_eq_left rfl,
      Rat.cast_add, Rat.cast_add, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_zero, C_add, C_add]
    ring
  · rw [ite_eq_right hk0, add_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [getD_gramRows M (Finset.mem_range.1 ha) (Finset.mem_range.1 hb), ite_eq_right hk0,
      add_zero]
    ring

/-- The Gram terms of the output: the Gram value of the moments, `μ ∑_β x^(2β)`, and the
residual. -/
theorem sum_gram_mul_ineqProd (M : RawPoly) :
    ((extract x M).1.map fun t => t.gram x.1.1.numVars * ProofData.ineqProd x.1.1 t.indices).sum =
      (∑ k ∈ Finset.range (blocks x).length, ∑ a ∈ Finset.range (gsz x k),
        ∑ b ∈ Finset.range (gsz x k), C ((readQ x M k a b : ℚ) : ℝ) *
          (monomialOf x.1.1.numVars ((ms x (blk x k)).getD a []) *
            monomialOf x.1.1.numVars ((ms x (blk x k)).getD b []) *
              ProofData.ineqProd x.1.1 (idx x (blk x k)))) +
      (C (mu x : ℝ) * sqSum x + (resid x M).toPoly x.1.1.numVars) := by
  rw [extract, List.map_map, list_sum_range]
  simp only [Function.comp_apply]
  rw [Finset.sum_congr rfl fun k _ => gram_mul_ineqProd hP hL M k, Finset.sum_add_distrib,
    Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 zero_lt_length_blocks)]

/-- **The identity is exact**: the value of the output is `g + ε`. -/
theorem value_extract (M : RawPoly) :
    (extract x M).value x.1.1 = x.1.1.linearPart + C (x.1.2.2 : ℝ) := by
  have h := toPoly_resid (x := x) M
  rw [gramValue_eq hP hL] at h
  rw [ProofData.value, sum_gram_mul_ineqProd hP hL, sum_mult_mul_eq, h, toPoly_tgt]
  ring

/-! ### Degrees -/

/-- **The degrees of the Gram terms**: the exponent vectors of the block `S` have degree at most
`⌊(ℓ - deg S) / 2⌋`. -/
theorem totalDegree_gram_add_le (M : RawPoly) {k : ℕ} (hk : k < (blocks x).length) :
    (GramTerm.gram (idx x (blk x k), ms x (blk x k), gramRows x M k)
      x.1.1.numVars).totalDegree + ProofData.ineqDegree x.1.1 (idx x (blk x k)) ≤
      x.1.1.degree := by
  have hv := blk_mem hk
  obtain ⟨hd, hdl⟩ := dsum_eq_ineqDegree hP hL hv
  have hmem (a : ℕ) (ha : a < (ms x (blk x k)).length) :
      ((ms x (blk x k)).getD a []).length = x.1.1.numVars ∧
        ((ms x (blk x k)).getD a []).sum ≤
          (x.1.1.degree - dsum (degs x.1.1) (blk x k)) / 2 := by
    have h : (ms x (blk x k)).getD a [] ∈ ms x (blk x k) := by
      rw [List.getD_eq_getElem _ _ ha]
      exact List.getElem_mem ha
    exact Mono.mem_all.1 (by rw [← ms_eq hP hL (blk x k)]; exact h)
  have hg : (GramTerm.gram (idx x (blk x k), ms x (blk x k), gramRows x M k)
      x.1.1.numVars).totalDegree ≤ (x.1.1.degree - dsum (degs x.1.1) (blk x k)) / 2 +
        (x.1.1.degree - dsum (degs x.1.1) (blk x k)) / 2 := by
    rw [gram_eq_sum_range]
    dsimp only [GramTerm.monomials, GramTerm.rows]
    refine totalDegree_finsetSum_le fun a ha => totalDegree_finsetSum_le fun b hb => ?_
    obtain ⟨ha1, ha2⟩ := hmem a (Finset.mem_range.1 ha)
    obtain ⟨hb1, hb2⟩ := hmem b (Finset.mem_range.1 hb)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_monomialOf ha1, totalDegree_monomialOf hb1]
    omega
  omega

/-- **The degrees of the multipliers**: the multiplier of `H_j` has degree at most `ℓ - deg H_j`,
and is `0` if `deg H_j > ℓ`. -/
theorem totalDegree_mult_add_le (M : RawPoly) {j : ℕ}
    (hne : (multRaw x M j).toPoly x.1.1.numVars ≠ 0) :
    ((multRaw x M j).toPoly x.1.1.numVars).totalDegree +
      ((eqP x j).toPoly x.1.1.numVars).totalDegree ≤ x.1.1.degree := by
  have hmr := mr_eq hP hL j
  by_cases hd : ((eqP x j).toPoly x.1.1.numVars).totalDegree ≤ x.1.1.degree
  · rw [ite_eq_left hd] at hmr
    have : ((multRaw x M j).toPoly x.1.1.numVars).totalDegree ≤
        x.1.1.degree - ((eqP x j).toPoly x.1.1.numVars).totalDegree := by
      rw [toPoly_multRaw]
      refine totalDegree_finsetSum_le fun b hb => ?_
      have hb' := Finset.mem_range.1 hb
      have h : (mr x j).getD b [] ∈ Mono.all x.1.1.numVars
          (x.1.1.degree - ((eqP x j).toPoly x.1.1.numVars).totalDegree) := by
        rw [← hmr, List.getD_eq_getElem _ _ hb']
        exact List.getElem_mem hb'
      obtain ⟨h1, h2⟩ := Mono.mem_all.1 h
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add, totalDegree_monomialOf h1]
      exact h2
    omega
  · rw [ite_eq_right hd] at hmr
    exact absurd (show (multRaw x M j).toPoly x.1.1.numVars = 0 by
      rw [toPoly_multRaw, hmr, List.length_nil, Finset.range_zero, Finset.sum_empty]) hne

end Budget

theorem exists_of_mem_zip_extract {M : RawPoly} {p : RawPoly × MvPolynomial (Fin x.1.1.numVars) ℝ}
    (hp : p ∈ List.zip (extract x M).2 x.1.1.eqList) :
    ∃ j, p = (multRaw x M j, (eqP x j).toPoly x.1.1.numVars) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have hi' : i < x.1.1.eqs.length := by
    simpa only [extract, Problem.eqList, List.length_zip, List.length_map, List.length_range,
      min_self] using hi
  exact ⟨i, by simp only [extract, Problem.eqList, List.getElem_zip, List.getElem_map,
    List.getElem_range, eqP, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
    Option.getD_some]⟩

end Extract

variable {x : Input × ℕ}

/-- **The output is a proof**: if `M` is the polynomial of the pseudo-moments of a degree-`2`
pseudo-expectation that satisfies the reduced problem up to `2η`, then the extracted data is a
degree-`ℓ` proof of `g + ε ≥ 0` from the system of the problem. -/
theorem extract_isProof (hP : x.1.1.Valid) (hL : BudgetOK x.1.1 x.2) (hε : 0 < x.1.2.2)
    {E : PseudoExpectation (Fin (reduced x).numVars) (reduced x).degree} {M : RawPoly}
    (hM : HasMoments E (M.toPoly (reduced x).numVars))
    (hE : E.ApproxSatisfies (reduced x).system ((eta x : ℝ) + eta x)) :
    (extract x M).IsProof x.1.1 (x.1.1.linearPart + C (x.1.2.2 : ℝ)) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun p hp hne => ?_,
    Extract.value_extract hP hL M⟩
  · obtain ⟨k, -, rfl⟩ := Extract.mem_extract_fst.1 ht
    exact ⟨List.nodup_range.filter _, fun i hi => List.mem_range.1 (List.mem_filter.1 hi).1⟩
  · obtain ⟨k, -, rfl⟩ := Extract.mem_extract_fst.1 ht
    exact ⟨Extract.length_gramRows M k, fun row => Extract.length_of_mem_gramRows⟩
  · obtain ⟨k, hk, rfl⟩ := Extract.mem_extract_fst.1 ht
    exact Extract.posSemidef_extract hP hL hε hM hE hk
  · obtain ⟨k, hk, rfl⟩ := Extract.mem_extract_fst.1 ht
    exact Extract.totalDegree_gram_add_le hP hL M hk
  · obtain ⟨j, rfl⟩ := Extract.exists_of_mem_zip_extract hp
    exact Extract.totalDegree_mult_add_le hP hL M hne

end SoS.Solver.Prover
