module

public import SumOfSquaresSolver.Prover.Defs
public import SumOfSquaresSolver.Algorithm.Budget

/-!
# What the reduced problem means

The real polynomials behind the lists of `SumOfSquaresSolver/Prover/Defs.lean`, shared by the
proofs that the reduced problem has a competitor (`SumOfSquaresSolver/Prover/Lift.lean`) and that
the output is a proof (`SumOfSquaresSolver/Prover/Extract.lean`).

* **The Gram value** (`SoS.Solver.Prover.gramValue`): for real Gram entries `Q k a b` and
  multiplier coefficients `r j b`, the polynomial
  `∑_k ∑_{a,b} Q k a b x^(m_a + m_b) ∏_{i ∈ S_k} A_i + ∑_j ∑_b r j b x^(m_b) H_j`.
* **The equalities** (`SoS.Solver.Prover.apply_hEq`): a linear functional `Λ` with `Λ 1 = 1` on
  the polynomials in the variables `(z, w)` maps `h_α` to the coefficient of `xᵅ` in
  `gramValue (Λ (z z)) (Λ w) - target`. So `Λ` satisfies the equalities exactly when the Gram value
  of its moments is the target, and approximately when the residual is small.
* **The residual** (`SoS.Solver.Prover.toPoly_resid`) and **the target**
  (`SoS.Solver.Prover.toPoly_tgt`) as real polynomials, and **the ball constraint**
  (`SoS.Solver.Prover.toPoly_ballR`).
* **The variables** `z_{k,a} = y_(zOff k + a)` and `w_{j,b} = y_(wOff j + b)` are distinct and
  below `nVars` (`SoS.Solver.Prover.zOff_add_lt`, `SoS.Solver.Prover.zOff_add_inj`, ...).
* **Within a budget that suffices** (`SoS.Solver.Correctness.BudgetOK`), nothing is cut: the
  capped number of variables and degree are the true ones, the blocks are `∅` and the sets of
  `SoS.Solver.Coords.setsL`, the exponent vectors are all those of the right degrees, and the
  products are the products of the inequalities (`SoS.Solver.Prover.blocks_eq`, ...).

Smaller facts used on the way, and by the files that use this one, are in the namespace
`SoS.Solver.Prover.Semantics`: the monomials of exponent vectors (`monomialOf_eq`,
`toFinsupp_addE_of_length`), the variables as monomials (`zz_eq`, `wv_eq`, `readQ_eq`,
`readR_eq`), the terms of the Gram value as real polynomials (`toPoly_zTerm`, `toPoly_wTerm`) and
their degrees (`totalDegree_zTerm_le`, `totalDegree_wTerm_le`, `totalDegree_ineqProd_le`), and the
indices of a block (`nodup_idx`, `lt_of_mem_idx`, `blk_mem`).
-/

@[expose] public section

namespace SoS.Solver.Prover

open MvPolynomial SoS.Solver.Poly SoS.Solver.Coords SoS.Solver.Core SoS.Solver.Correctness

/-! ### Real polynomials -/

/-- `∑_β x^(2β)` over the exponent vectors `β` of the block `∅`. -/
noncomputable def sqSum (x : Input × ℕ) : MvPolynomial (Fin x.1.1.numVars) ℝ :=
  ((ms x []).map fun β => monomialOf x.1.1.numVars β ^ 2).sum

/-- **The Gram value** of real Gram entries `Q k a b` and multiplier coefficients `r j b`:
`∑_k ∑_{a,b} Q k a b x^(m_a + m_b) ∏_{i ∈ S_k} A_i + ∑_j ∑_b r j b x^(m_b) H_j`. -/
noncomputable def gramValue (x : Input × ℕ) (Q : ℕ → ℕ → ℕ → ℝ) (r : ℕ → ℕ → ℝ) :
    MvPolynomial (Fin x.1.1.numVars) ℝ :=
  (∑ k ∈ Finset.range (blocks x).length, ∑ a ∈ Finset.range (gsz x k),
    ∑ b ∈ Finset.range (gsz x k), C (Q k a b) * (shift (nV x) (addE (nV x)
      ((ms x (blk x k)).getD a []) ((ms x (blk x k)).getD b [])) (prodOf x (blk x k))).toPoly
        x.1.1.numVars) +
  ∑ j ∈ Finset.range x.1.1.eqs.length, ∑ b ∈ Finset.range (mr x j).length,
    C (r j b) * (shift (nV x) ((mr x j).getD b []) (eqP x j)).toPoly x.1.1.numVars

/-- The monomial `z_{k,a} z_{k,b}` of the reduced problem. -/
noncomputable def zz (x : Input × ℕ) (k a b : ℕ) : MvPolynomial (Fin (nVars x)) ℝ :=
  monomial (Mono.toFinsupp (nVars x) (pairV (nVars x) (zOff x k + a) (zOff x k + b))) 1

/-- The variable `w_{j,b}` of the reduced problem. -/
noncomputable def wv (x : Input × ℕ) (j b : ℕ) : MvPolynomial (Fin (nVars x)) ℝ :=
  monomial (Mono.toFinsupp (nVars x) (unitV (nVars x) (wOff x j + b))) 1

variable {x : Input × ℕ}

/-! ### Lists, sums, and raw polynomials -/

namespace Semantics

theorem sum_map_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  rw [sum_range_map, Finset.sum_range]

theorem toPoly_flatMap {β : Type*} (n : ℕ) (l : List β) (f : β → RawPoly) :
    RawPoly.toPoly n (l.flatMap f) = (l.map fun b => (f b).toPoly n).sum := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.flatMap_cons, toPoly_append, ih, List.map_cons, List.sum_cons]

theorem toPoly_flatMap_range (n m : ℕ) (f : ℕ → RawPoly) :
    RawPoly.toPoly n ((List.range m).flatMap f) = ∑ i ∈ Finset.range m, (f i).toPoly n := by
  rw [toPoly_flatMap, sum_map_range]

theorem toPoly_map_range (n m : ℕ) (e : ℕ → List ℕ) (c : ℕ → ℚ) :
    RawPoly.toPoly n ((List.range m).map fun i => (e i, c i)) =
      ∑ i ∈ Finset.range m, (c i : ℝ) • monomial (Mono.toFinsupp n (e i)) (1 : ℝ) := by
  rw [toPoly_eq_sum', List.map_map, sum_map_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, termPoly, smul_monomial, smul_eq_mul, mul_one]

/-- Scaling the coefficients of the terms by `c` scales the polynomial by `c`. -/
theorem toPoly_map_mul (n : ℕ) (c : ℚ) (p : RawPoly) :
    RawPoly.toPoly n (p.map fun t => (t.1, c * t.2)) = C (c : ℝ) * p.toPoly n := by
  rw [toPoly_eq_sum', toPoly_eq_sum', List.map_map, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  rw [Function.comp_apply, termPoly, termPoly, C_mul_monomial, Rat.cast_mul]

theorem toFinsupp_nil (n : ℕ) : Mono.toFinsupp n [] = 0 := by
  ext i
  simp

/-- A constant term. -/
theorem toPoly_const (n : ℕ) (c : ℚ) : RawPoly.toPoly n [([], c)] = C (c : ℝ) := by
  rw [toPoly_eq_sum', List.map_singleton, List.sum_singleton, termPoly, toFinsupp_nil, C_apply]

/-- The monomial `xᵉ` of an exponent vector. -/
theorem monomialOf_eq (n : ℕ) (e : List ℕ) : monomialOf n e = monomial (Mono.toFinsupp n e) 1 := by
  have h := term_eq_monomial n (e, 1)
  simp only [Rat.cast_one, C_1, one_mul, toFinsupp_expo] at h
  rw [monomialOf, h]

theorem totalDegree_monomialOf_le {n : ℕ} {e : List ℕ} (he : e.length = n) :
    (monomialOf n e).totalDegree ≤ e.sum := by
  rw [monomialOf_eq, ← Mono.degree_toFinsupp he]
  exact (totalDegree_monomial_le _ _).trans_eq (Finsupp.degree_apply _).symm

theorem getD_addE (N : ℕ) (a b : List ℕ) (i : ℕ) :
    (addE N a b).getD i 0 = if i < N then a.getD i 0 + b.getD i 0 else 0 := by
  by_cases h : i < N <;> simp [addE, List.getD_eq_getElem?_getD, h]

/-- `x^(a + b) = xᵃ xᵇ` for exponent vectors of length `N`, in any number of variables. -/
theorem toFinsupp_addE_of_length {n N : ℕ} {a b : List ℕ} (ha : a.length = N)
    (hb : b.length = N) :
    Mono.toFinsupp n (addE N a b) = Mono.toFinsupp n a + Mono.toFinsupp n b := by
  ext i
  rw [Finsupp.add_apply, Mono.toFinsupp_apply, Mono.toFinsupp_apply, Mono.toFinsupp_apply,
    getD_addE]
  split_ifs with h
  · rfl
  · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]

/-- The members of `Mono.allB L n D` have length `n`. -/
theorem length_of_mem_iterate_extendB {L D : ℕ} :
    ∀ i, ∀ q ∈ (Mono.extendB L)^[i] [(min D L, [])], q.2.length = i
  | 0, q, hq => by
    rw [Function.iterate_zero, id_eq, List.mem_singleton] at hq
    rw [hq, List.length_nil]
  | i + 1, q, hq => by
    rw [Function.iterate_succ_apply'] at hq
    obtain ⟨p, hp, a, -, rfl⟩ := Mono.mem_extend.1 (List.mem_of_mem_take hq)
    rw [List.length_cons, length_of_mem_iterate_extendB i p hp]

theorem length_of_mem_allB {L n D : ℕ} {e : List ℕ} (he : e ∈ Mono.allB L n D) :
    e.length = n := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 he
  exact length_of_mem_iterate_extendB n q hq

/-! #### Degrees -/

theorem totalDegree_monomial_le_degree {n : ℕ} (s : Fin n →₀ ℕ) (c : ℝ) :
    (monomial s c).totalDegree ≤ s.degree :=
  (totalDegree_monomial_le s c).trans_eq (Finsupp.degree_apply s).symm

/-- A raw polynomial whose terms all have degree at most `D` has degree at most `D`. -/
theorem totalDegree_toPoly_le {n D : ℕ} :
    ∀ {p : RawPoly}, (∀ t ∈ p, (Mono.toFinsupp n t.1).degree ≤ D) →
      (p.toPoly n).totalDegree ≤ D
  | [], _ => by simp [RawPoly.toPoly]
  | t :: p, h => by
    rw [toPoly_eq_sum', List.map_cons, List.sum_cons, ← toPoly_eq_sum']
    refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_toPoly_le fun t' ht' =>
      h t' (List.mem_cons_of_mem _ ht')))
    exact (totalDegree_monomial_le_degree _ _).trans (h t List.mem_cons_self)

theorem totalDegree_sum_le {ι : Type*} {n D : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℝ) (h : ∀ i ∈ s, (f i).totalDegree ≤ D) :
    (∑ i ∈ s, f i).totalDegree ≤ D :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le h)

theorem totalDegree_C_mul_le {n : ℕ} (c : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    (C c * p).totalDegree ≤ p.totalDegree :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add])

/-- The degree of a product of inequalities is at most the sum of their degrees. -/
theorem totalDegree_ineqProd_le (P : Problem) (S : List ℕ) :
    (ProofData.ineqProd P S).totalDegree ≤ ProofData.ineqDegree P S := by
  rw [ProofData.ineqProd, ProofData.ineqDegree]
  refine (totalDegree_list_prod _).trans_eq ?_
  rw [List.map_map]
  rfl

/-! #### The variables -/

@[simp] theorem length_unitV (N p : ℕ) : (unitV N p).length = N := by
  simp [unitV]

@[simp] theorem length_pairV (N p q : ℕ) : (pairV N p q).length = N := by
  simp [pairV]

theorem getD_unitV (N p : ℕ) (i : Fin N) :
    (unitV N p).getD i 0 = if (i : ℕ) = p then 1 else 0 := by
  simp [unitV, List.getD_eq_getElem?_getD, i.isLt]

theorem getD_pairV (N p q : ℕ) (i : Fin N) :
    (pairV N p q).getD i 0 = (if (i : ℕ) = p then 1 else 0) + (if (i : ℕ) = q then 1 else 0) := by
  simp [pairV, List.getD_eq_getElem?_getD, i.isLt]

theorem toFinsupp_unitV {N p : ℕ} (hp : p < N) :
    Mono.toFinsupp N (unitV N p) = Finsupp.single ⟨p, hp⟩ 1 := by
  ext i
  rw [Mono.toFinsupp_apply, getD_unitV, Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Fin.ext h1.symm) h2
  · exact absurd (congrArg Fin.val h2).symm h1
  · rfl

theorem toFinsupp_pairV (N p q : ℕ) : Mono.toFinsupp N (pairV N p q) =
    Mono.toFinsupp N (unitV N p) + Mono.toFinsupp N (unitV N q) := by
  ext i
  rw [Finsupp.add_apply, Mono.toFinsupp_apply, Mono.toFinsupp_apply, Mono.toFinsupp_apply,
    getD_pairV, getD_unitV, getD_unitV]

theorem degree_toFinsupp_unitV_le (N p : ℕ) : (Mono.toFinsupp N (unitV N p)).degree ≤ 1 := by
  by_cases hp : p < N
  · rw [toFinsupp_unitV hp, Finsupp.degree_single]
  · have h0 : Mono.toFinsupp N (unitV N p) = 0 := by
      ext i
      have := i.isLt
      rw [Mono.toFinsupp_apply, getD_unitV, Finsupp.coe_zero, Pi.zero_apply]
      split_ifs
      · omega
      · rfl
    rw [h0, map_zero]
    exact zero_le_one

theorem degree_toFinsupp_pairV_le (N p q : ℕ) : (Mono.toFinsupp N (pairV N p q)).degree ≤ 2 := by
  rw [toFinsupp_pairV, map_add]
  have := degree_toFinsupp_unitV_le N p
  have := degree_toFinsupp_unitV_le N q
  omega

/-- The monomial `z_{k,a} z_{k,b}` is the product of the two variables. -/
theorem zz_eq {k a b : ℕ} (ha : zOff x k + a < nVars x)
    (hb : zOff x k + b < nVars x) :
    zz x k a b = X ⟨zOff x k + a, ha⟩ * X ⟨zOff x k + b, hb⟩ := by
  rw [zz, toFinsupp_pairV, toFinsupp_unitV ha, toFinsupp_unitV hb, X, X, monomial_mul_monomial,
    mul_one]

/-- The monomial `w_{j,b}` is the variable. -/
theorem wv_eq {j b : ℕ} (h : wOff x j + b < nVars x) :
    wv x j b = X ⟨wOff x j + b, h⟩ := by
  rw [wv, toFinsupp_unitV h, X]

/-- The entry `Q_k(a, b)` read from `M` is the coefficient of `z_{k,a} z_{k,b}`. -/
theorem readQ_eq (M : RawPoly) (k a b : ℕ) : (readQ x M k a b : ℝ) = (M.toPoly (nVars x)).coeff
    (Mono.toFinsupp (nVars x) (pairV (nVars x) (zOff x k + a) (zOff x k + b))) :=
  (coeff_toPoly M (length_pairV _ _ _)).symm

/-- The coefficient `r_{j,b}` read from `M` is the coefficient of `w_{j,b}`. -/
theorem readR_eq (M : RawPoly) (j b : ℕ) : (readR x M j b : ℝ) =
    (M.toPoly (nVars x)).coeff (Mono.toFinsupp (nVars x) (unitV (nVars x) (wOff x j + b))) :=
  (coeff_toPoly M (length_unitV _ _)).symm

theorem sum_range_succ_nat (f : ℕ → ℕ) (k : ℕ) :
    ((List.range (k + 1)).map f).sum = ((List.range k).map f).sum + f k := by
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

theorem sum_range_mono (f : ℕ → ℕ) {k k' : ℕ} (h : k ≤ k') :
    ((List.range k).map f).sum ≤ ((List.range k').map f).sum := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rw [sum_range_succ_nat]
    omega

theorem add_lt_sum_range (f : ℕ → ℕ) {k a m : ℕ} (hk : k < m) (ha : a < f k) :
    ((List.range k).map f).sum + a < ((List.range m).map f).sum := by
  have := sum_range_mono f (Nat.succ_le_of_lt hk)
  rw [sum_range_succ_nat] at this
  omega

theorem sum_range_add_inj (f : ℕ → ℕ) {k a k' a' : ℕ} (ha : a < f k) (ha' : a' < f k')
    (h : ((List.range k).map f).sum + a = ((List.range k').map f).sum + a') : k = k' ∧ a = a' := by
  rcases lt_trichotomy k k' with hlt | rfl | hlt
  · have := add_lt_sum_range f hlt ha
    have := Nat.le_add_right ((List.range k').map f).sum a'
    omega
  · omega
  · have := add_lt_sum_range f hlt ha'
    have := Nat.le_add_right ((List.range k).map f).sum a
    omega

end Semantics

open Semantics

/-! ### The reduced problem, unconditionally -/

theorem ineqList_reduced : (reduced x).ineqList = [(ballR x).toPoly (nVars x)] := rfl

theorem eqList_reduced :
    (reduced x).eqList = (alphas x).map fun α => (hEq x α).toPoly (nVars x) := by
  change ((alphas x).map (hEq x)).map (RawPoly.toPoly (nVars x)) = _
  rw [List.map_map]
  rfl

/-- **The ball constraint** of the reduced problem is `B' - ∑ᵢ yᵢ²`. -/
theorem toPoly_ballR :
    (ballR x).toPoly (nVars x) = C (bigB x : ℝ) - ∑ i : Fin (nVars x), X i ^ 2 := by
  rw [ballR, toPoly_eq_sum', List.map_cons, List.sum_cons, List.map_map, sum_range_map,
    sub_eq_add_neg, ← Finset.sum_neg_distrib, termPoly, toFinsupp_nil, ← C_apply]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [Function.comp_apply, termPoly, toFinsupp_pairV, toFinsupp_unitV i.isLt, Rat.cast_neg,
    Rat.cast_one, map_neg, X_pow_eq_monomial, Fin.eta, ← Finsupp.single_add, one_add_one_eq_two]

/-- The equalities of the reduced problem have degree at most `2`. -/
theorem totalDegree_hEq_le (α : List ℕ) : ((hEq x α).toPoly (nVars x)).totalDegree ≤ 2 := by
  refine totalDegree_toPoly_le fun t ht => ?_
  simp only [hEq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_singleton] at ht
  rcases ht with (⟨k, -, a, -, b, -, rfl⟩ | ⟨j, -, b, -, rfl⟩) | rfl
  · exact degree_toFinsupp_pairV_le _ _ _
  · exact (degree_toFinsupp_unitV_le _ _).trans (by norm_num)
  · rw [toFinsupp_nil, map_zero]
    exact zero_le_two

/-- **The target** `g + ε - μ ∑_β x^(2β)`. -/
theorem toPoly_tgt : (tgt x).toPoly x.1.1.numVars =
    x.1.1.linearPart + C (x.1.2.2 : ℝ) - C (mu x : ℝ) * sqSum x := by
  rw [tgt, toPoly_append, toPoly_append, toPoly_const, Problem.linearPart, sub_eq_add_neg, sqSum,
    ← neg_mul, ← List.sum_map_mul_left, toPoly_eq_sum' _ ((ms x []).map _), List.map_map]
  refine congrArg _ (congrArg List.sum (List.map_congr_left fun β hβ => ?_))
  have hlen := length_of_mem_allB hβ
  rw [Function.comp_apply, termPoly, toFinsupp_addE_of_length hlen hlen, monomialOf_eq,
    monomial_pow, one_pow, two_nsmul, neg_mul, C_mul_monomial, mul_one, Rat.cast_neg, map_neg]

/-- **The residual** is the target minus the Gram value of the entries read from `M`. -/
theorem toPoly_resid (M : RawPoly) : (resid x M).toPoly x.1.1.numVars =
    (tgt x).toPoly x.1.1.numVars -
      gramValue x (fun k a b => (readQ x M k a b : ℝ)) (fun j b => (readR x M j b : ℝ)) := by
  dsimp only [resid, gramValue]
  rw [toPoly_append, toPoly_append, add_assoc, sub_eq_add_neg, neg_add]
  refine congrArg _ (congrArg₂ _ ?_ ?_)
  · rw [toPoly_flatMap_range, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [toPoly_flatMap_range, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [toPoly_flatMap_range, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [toPoly_map_mul, Rat.cast_neg, map_neg, neg_mul]
  · rw [toPoly_flatMap_range, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [toPoly_flatMap_range, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [toPoly_map_mul, Rat.cast_neg, map_neg, neg_mul]

/-! ### The variables -/

theorem zOff_add_lt {k a : ℕ} (hk : k < (blocks x).length) (ha : a < gsz x k) :
    zOff x k + a < nZ x :=
  add_lt_sum_range (gsz x) hk ha

/-- The variables `z_{k,a}` are distinct. -/
theorem zOff_add_inj {k a k' a' : ℕ} (ha : a < gsz x k) (ha' : a' < gsz x k')
    (h : zOff x k + a = zOff x k' + a') : k = k' ∧ a = a' :=
  sum_range_add_inj (gsz x) ha ha' h

theorem nZ_le_wOff (j : ℕ) : nZ x ≤ wOff x j := Nat.le_add_right _ _

theorem wOff_add_lt {j b : ℕ} (hj : j < x.1.1.eqs.length) (hb : b < (mr x j).length) :
    wOff x j + b < nVars x := by
  have := add_lt_sum_range (fun j' => (mr x j').length) hj hb
  unfold nVars wOff
  omega

/-- The variables `w_{j,b}` are distinct. -/
theorem wOff_add_inj {j b j' b' : ℕ} (hb : b < (mr x j).length) (hb' : b' < (mr x j').length)
    (h : wOff x j + b = wOff x j' + b') : j = j' ∧ b = b' := by
  unfold wOff at h
  exact sum_range_add_inj (fun j' => (mr x j').length) hb hb' (by omega)

theorem nZ_le_nVars : nZ x ≤ nVars x := nZ_le_wOff _

/-! ### Within a budget that suffices -/

namespace Semantics

theorem enough_zero (hL : BudgetOK x.1.1 x.2) : Enough x.2 x.1.1.numVars 0 x.1.1.degree :=
  ⟨hL.enough.deg, hL.enough.vars,
    by simpa using (Nat.one_le_pow _ _ (Nat.succ_pos _)).trans hL.enough.vars⟩

theorem idx_nil : idx x [] = [] := by
  simp [idx]

/-- The indices of a set are distinct. -/
theorem nodup_idx (v : List ℕ) : (idx x v).Nodup := List.nodup_range.filter _

/-- The indices of a set are indices of inequalities. -/
theorem lt_of_mem_idx {v : List ℕ} {i : ℕ} (hi : i ∈ idx x v) : i < x.1.1.ineqs.length :=
  List.mem_range.1 (List.mem_filter.1 hi).1

/-- Every `blk x k` is a block: out of range, it is the block `∅`. -/
theorem blk_mem (k : ℕ) : blk x k ∈ blocks x := by
  rw [blk]
  by_cases hk : k < (blocks x).length
  · rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  · rw [List.getD_eq_default _ _ (by omega), blocks]
    exact List.mem_cons_self

/-- The equality `H_j`, as a real polynomial (`0` out of range). -/
theorem toPoly_eqP (j : ℕ) : (eqP x j).toPoly x.1.1.numVars = x.1.1.eqList.getD j 0 := by
  rw [eqP, Problem.eqList, ← List.getD_map (f := RawPoly.toPoly x.1.1.numVars)]
  rfl

theorem toFinset_idx_ind {m : ℕ} (hm : m = x.1.1.ineqs.length) (S : Finset (Fin m)) :
    (idx x (ind S)).toFinset = S.map Fin.valEmbedding := by
  subst hm
  exact toFinset_filter_ind S

/-- The product of the inequalities of the set `S` of indices. -/
theorem ineqProd_idx_ind (S : Finset (Fin x.1.1.ineqList.length)) :
    ProofData.ineqProd x.1.1 (idx x (ind S)) = ListSystem.prod x.1.1.ineqList S := by
  rw [ProofData.ineqProd, ← List.prod_toFinset _ (nodup_idx _),
    toFinset_idx_ind (m := x.1.1.ineqList.length) (List.length_map _) S, Finset.prod_map,
    ListSystem.prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.valEmbedding_apply, List.getD_eq_getElem _ _ i.isLt, List.get_eq_getElem]

/-- The sum of the degrees of the inequalities of the set `S` of indices. -/
theorem ineqDegree_idx_ind (S : Finset (Fin x.1.1.ineqList.length)) :
    ProofData.ineqDegree x.1.1 (idx x (ind S)) = ListSystem.degree x.1.1.ineqList S := by
  rw [ProofData.ineqDegree, ← List.sum_toFinset _ (nodup_idx _),
    toFinset_idx_ind (m := x.1.1.ineqList.length) (List.length_map _) S, Finset.sum_map,
    ListSystem.degree]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.valEmbedding_apply, List.getD_eq_getElem _ _ i.isLt, List.get_eq_getElem]

end Semantics

section Budget

variable (hP : x.1.1.Valid) (hL : BudgetOK x.1.1 x.2)
include hP hL

/-- Nothing is cut: the capped number of variables and degree are the true ones. -/
private theorem nV_deg_eq : nV x = x.1.1.numVars ∧ deg x = x.1.1.degree :=
  ⟨min_eq_right (hL.numVars_le hP), min_eq_right hL.enough.deg⟩

theorem nV_eq : nV x = x.1.1.numVars := (nV_deg_eq hP hL).1

theorem deg_eq : deg x = x.1.1.degree := (nV_deg_eq hP hL).2

theorem ds_eq : ds x = degs x.1.1 := by
  rw [ds, nV_eq hP hL, deg_eq hP hL]
  rfl

/-- **The blocks**: `∅`, then the sets of `SoS.Solver.Coords.setsL`. -/
theorem blocks_eq : blocks x = [] :: setsL x.1.1.degree (degs x.1.1) := by
  rw [blocks, ds_eq hP hL, deg_eq hP hL, setsB_eq hL.enough]

/-- **The exponent vectors of a block**: all those of degree at most `⌊(ℓ - deg S) / 2⌋`. -/
theorem ms_eq (v : List ℕ) :
    ms x v = Mono.all x.1.1.numVars ((x.1.1.degree - dsum (degs x.1.1) v) / 2) := by
  rw [ms, nV_eq hP hL, deg_eq hP hL, ds_eq hP hL,
    allB_eq_of_le (enough_zero hL) ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))]

/-- The exponent vectors of the block `∅`: all those of degree at most `ℓ / 2`. -/
theorem ms_nil : ms x [] = Mono.all x.1.1.numVars (x.1.1.degree / 2) := by
  rw [ms_eq hP hL []]
  simp [dsum]

/-- **The monomials `xᵅ` of the equalities**: all those of degree at most `ℓ`. -/
theorem alphas_eq : alphas x = Mono.all x.1.1.numVars x.1.1.degree := by
  rw [alphas, nV_eq hP hL, deg_eq hP hL, allB_eq_of_le (enough_zero hL) le_rfl]

/-- **The exponent vectors of a multiplier**: all those of degree at most `ℓ - deg H_j`, and none
if `deg H_j > ℓ`. -/
theorem mr_eq (j : ℕ) : mr x j =
    if ((eqP x j).toPoly x.1.1.numVars).totalDegree ≤ x.1.1.degree then
      Mono.all x.1.1.numVars (x.1.1.degree - ((eqP x j).toPoly x.1.1.numVars).totalDegree)
    else [] := by
  have he : eqDeg x j = min (x.1.1.degree + 1) ((eqP x j).toPoly x.1.1.numVars).totalDegree := by
    rw [eqDeg, degCap_eq, nV_eq hP hL, deg_eq hP hL, degree_eq_totalDegree]
  rw [mr, he, deg_eq hP hL, nV_eq hP hL]
  split_ifs with h1 h2 h2
  · rw [min_eq_right (by omega), allB_eq_of_le (enough_zero hL) (Nat.sub_le _ _)]
  · omega
  · omega
  · rfl

/-- **The product of a block** is the product of its inequalities. -/
theorem toPoly_prodOf {v : List ℕ} (hv : v ∈ blocks x) :
    (prodOf x v).toPoly x.1.1.numVars = ProofData.ineqProd x.1.1 (idx x v) := by
  rw [blocks_eq hP hL] at hv
  rcases List.mem_cons.1 hv with rfl | hv
  · have hp : pick x.1.1.ineqs [] = [] := by
      change (idx x []).map _ = []
      rw [idx_nil, List.map_nil]
    have h1 : 1 ≤ x.2 := by
      have := hL.enough.deg
      have := hP.two_le_degree
      omega
    rw [prodOf, hp, idx_nil, nV_eq hP hL,
      toPoly_prodRaw (n := x.1.1.numVars) (L := x.2) (fs := []) (by simp) (by simpa using h1)]
    rfl
  · obtain ⟨S, hS, rfl⟩ := (mem_setsL (degsSpec x.1.1)).1 hv
    rw [ineqProd_idx_ind, prodOf, nV_eq hP hL]
    exact (setDataSpec _ _ _ _ hL.prod).prod S hS

/-- The degree of a block is the sum of the degrees of its inequalities, at most `ℓ`. -/
theorem dsum_eq_ineqDegree {v : List ℕ} (hv : v ∈ blocks x) :
    dsum (degs x.1.1) v = ProofData.ineqDegree x.1.1 (idx x v) ∧
      ProofData.ineqDegree x.1.1 (idx x v) ≤ x.1.1.degree := by
  rw [blocks_eq hP hL] at hv
  rcases List.mem_cons.1 hv with rfl | hv
  · rw [idx_nil]
    simp [dsum, ProofData.ineqDegree]
  · obtain ⟨S, hS, rfl⟩ := (mem_setsL (degsSpec x.1.1)).1 hv
    rw [ineqDegree_idx_ind, dsum_ind_eq_of_mem (degsSpec x.1.1) hS]
    exact ⟨rfl, Lifted.degree_le_of_mem_sets hS⟩

/-- **The equalities** `h_α`: a linear functional `Λ` with `Λ 1 = 1` on the polynomials in the
variables `(z, w)` maps `h_α` to the coefficient of `xᵅ` in the Gram value of its moments minus the
target. -/
theorem apply_hEq (Λ : MvPolynomial (Fin (nVars x)) ℝ →ₗ[ℝ] ℝ) (hΛ : Λ 1 = 1) {α : List ℕ}
    (hα : α ∈ alphas x) :
    Λ ((hEq x α).toPoly (nVars x)) =
      (gramValue x (fun k a b => Λ (zz x k a b)) (fun j b => Λ (wv x j b)) -
        (tgt x).toPoly x.1.1.numVars).coeff (Mono.toFinsupp x.1.1.numVars α) := by
  have hlen : α.length = x.1.1.numVars := (nV_eq hP hL) ▸ length_of_mem_allB hα
  have hc : ∀ p : RawPoly, (p.toPoly x.1.1.numVars).coeff (Mono.toFinsupp x.1.1.numVars α) =
      (Poly.coeff (nV x) p α : ℝ) := by
    intro p
    rw [nV_eq hP hL]
    exact coeff_toPoly p hlen
  dsimp only [hEq, gramValue]
  rw [toPoly_append, toPoly_append, map_add, map_add, AddMonoidAlgebra.coeff_sub_apply,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hc (tgt x), sub_eq_add_neg, toPoly_const,
    ← mul_one (C _), C_mul', map_smul, hΛ, smul_eq_mul, mul_one, Rat.cast_neg]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) rfl
  · rw [toPoly_flatMap_range, map_sum, coeff_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [toPoly_flatMap_range, map_sum, coeff_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [toPoly_map_range, map_sum, coeff_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, coeff_C_mul, hc, smul_eq_mul, mul_comm]
    rfl
  · rw [toPoly_flatMap_range, map_sum, coeff_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [toPoly_map_range, map_sum, coeff_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, coeff_C_mul, hc, smul_eq_mul, mul_comm]
    rfl

/-- A term `x^(m_a + m_b) ∏_{i ∈ S_k} A_i` of the Gram value, as a real polynomial. -/
theorem Semantics.toPoly_zTerm (k a b : ℕ) :
    (shift (nV x) (addE (nV x) ((ms x (blk x k)).getD a []) ((ms x (blk x k)).getD b []))
      (prodOf x (blk x k))).toPoly x.1.1.numVars =
    monomialOf x.1.1.numVars ((ms x (blk x k)).getD a []) *
      monomialOf x.1.1.numVars ((ms x (blk x k)).getD b []) *
        ProofData.ineqProd x.1.1 (idx x (blk x k)) := by
  rw [nV_eq hP hL, toPoly_shift, toFinsupp_addE, toPoly_prodOf hP hL (blk_mem k), monomialOf_eq,
    monomialOf_eq, monomial_mul_monomial, mul_one]

/-- A term `x^(m_b) H_j` of the Gram value, as a real polynomial. -/
theorem Semantics.toPoly_wTerm (j b : ℕ) :
    (shift (nV x) ((mr x j).getD b []) (eqP x j)).toPoly x.1.1.numVars =
      monomialOf x.1.1.numVars ((mr x j).getD b []) * x.1.1.eqList.getD j 0 := by
  rw [nV_eq hP hL, toPoly_shift, toPoly_eqP, monomialOf_eq]

/-- A term `x^(m_a + m_b) ∏_{i ∈ S_k} A_i` of the Gram value has degree at most `ℓ`. -/
theorem Semantics.totalDegree_zTerm_le {k a b : ℕ} (ha : a < gsz x k) (hb : b < gsz x k) :
    ((shift (nV x) (addE (nV x) ((ms x (blk x k)).getD a []) ((ms x (blk x k)).getD b []))
      (prodOf x (blk x k))).toPoly x.1.1.numVars).totalDegree ≤ x.1.1.degree := by
  have hma : (ms x (blk x k)).getD a [] ∈ ms x (blk x k) := by
    rw [List.getD_eq_getElem _ _ ha]
    exact List.getElem_mem ha
  have hmb : (ms x (blk x k)).getD b [] ∈ ms x (blk x k) := by
    rw [List.getD_eq_getElem _ _ hb]
    exact List.getElem_mem hb
  rw [toPoly_zTerm hP hL]
  generalize (ms x (blk x k)).getD a [] = ma at hma ⊢
  generalize (ms x (blk x k)).getD b [] = mb at hmb ⊢
  rw [ms_eq hP hL (blk x k)] at hma hmb
  obtain ⟨hla, hsa⟩ := Mono.mem_all.1 hma
  obtain ⟨hlb, hsb⟩ := Mono.mem_all.1 hmb
  obtain ⟨hd, hdl⟩ := dsum_eq_ineqDegree hP hL (blk_mem k)
  have h1 := totalDegree_monomialOf_le hla
  have h2 := totalDegree_monomialOf_le hlb
  have h3 := totalDegree_ineqProd_le x.1.1 (idx x (blk x k))
  have h4 := totalDegree_mul (monomialOf x.1.1.numVars ma) (monomialOf x.1.1.numVars mb)
  refine (totalDegree_mul _ _).trans ?_
  omega

/-- A term `x^(m_b) H_j` of the Gram value has degree at most `ℓ`. -/
theorem Semantics.totalDegree_wTerm_le {j b : ℕ} (hb : b < (mr x j).length) :
    ((shift (nV x) ((mr x j).getD b []) (eqP x j)).toPoly x.1.1.numVars).totalDegree ≤
      x.1.1.degree := by
  have hm : (mr x j).getD b [] ∈ mr x j := by
    rw [List.getD_eq_getElem _ _ hb]
    exact List.getElem_mem hb
  rw [nV_eq hP hL, toPoly_shift]
  generalize (mr x j).getD b [] = m at hm ⊢
  rw [mr_eq hP hL] at hm
  split_ifs at hm with hdeg
  · obtain ⟨hl, hs⟩ := Mono.mem_all.1 hm
    have h1 := totalDegree_monomial_le_degree (Mono.toFinsupp x.1.1.numVars m) (1 : ℝ)
    rw [Mono.degree_toFinsupp hl] at h1
    refine (totalDegree_mul _ _).trans ?_
    omega
  · exact absurd hm List.not_mem_nil

/-- The Gram value and the target have degree at most `ℓ`, so they are equal when all their
coefficients of degree at most `ℓ` are. -/
theorem totalDegree_gramValue_sub_tgt_le (Q : ℕ → ℕ → ℕ → ℝ) (r : ℕ → ℕ → ℝ) :
    (gramValue x Q r - (tgt x).toPoly x.1.1.numVars).totalDegree ≤ x.1.1.degree := by
  rw [gramValue]
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · refine totalDegree_sum_le _ _ fun k _ => totalDegree_sum_le _ _ fun a ha =>
      totalDegree_sum_le _ _ fun b hb => (totalDegree_C_mul_le _ _).trans ?_
    exact totalDegree_zTerm_le hP hL (Finset.mem_range.1 ha) (Finset.mem_range.1 hb)
  · refine totalDegree_sum_le _ _ fun j _ => totalDegree_sum_le _ _ fun b hb =>
      (totalDegree_C_mul_le _ _).trans ?_
    exact totalDegree_wTerm_le hP hL (Finset.mem_range.1 hb)
  · rw [tgt, toPoly_append, toPoly_append]
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
    · exact hP.totalDegree_objective_le _ List.mem_cons_self
    · rw [toPoly_const, totalDegree_C]
      exact Nat.zero_le _
    · refine totalDegree_toPoly_le fun t ht => ?_
      obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 ht
      rw [ms_nil hP hL] at hβ
      obtain ⟨hl, hs⟩ := Mono.mem_all.1 hβ
      rw [nV_eq hP hL, toFinsupp_addE, map_add, Mono.degree_toFinsupp hl]
      have := Nat.mul_div_le x.1.1.degree 2
      omega

end Budget

end SoS.Solver.Prover
