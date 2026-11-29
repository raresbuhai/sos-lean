module

public import SumOfSquaresSolver.Prover.Semantics
public import SumOfSquaresSolver.GridMoments
public import SumOfSquaresSolver.Algorithm.Sizes

/-!
# Gram matrices of a proof

A degree-`ℓ` proof from the system of a valid problem, of size `Z'`, is a Gram value
(`SoS.Solver.Prover.gramValue`) of positive semidefinite Gram matrices `Q_k`, one for each block,
and multipliers `r_j`, whose traces and squared coefficients sum to at most
`(Z' + 1)² 2^(20 Zx⁴)` (`SoS.Solver.Prover.exists_gramData`).

**Proof.** Take a certificate of the proof. For each term `s ∏_{p ∈ T} p`
(`SoS.Solver.Prover.GramOfDerives.exists_set`, `SoS.Solver.Prover.GramOfDerives.exists_block`):
* the constant constraints `c ≥ 0` of `T` have `c ≥ 0` (`SoS.Solver.Problem.Valid.const_nonneg`),
  so they move into the sum of squares, `s' = s ∏ c`, with no larger size; a zero constraint
  makes `s' = 0`;
* the other constraints are listed once each (`SoS.Solver.Problem.Valid.nodup`), so they are the
  inequalities of a set `S` of indices, empty or nonconstant and of degree at most `ℓ`: a block
  (`SoS.Solver.Prover.blocks_eq`);
* `s' = ∑ qᵢ²` with `2 deg qᵢ ≤ ℓ - deg S` (`SoS.IsSumSq.exists_list_of_totalDegree_le`), so
  `s' = ∑_{a,b} G_ab x^(m_a + m_b)` for `G = ∑ cᵢ cᵢᵀ ⪰ 0`, `cᵢ` the coefficients of `qᵢ` on the
  exponent vectors `m_a` of the block (`SoS.Solver.Prover.GramOfDerives.sum_mul_self_eq_gram`).

The Gram matrix of a block is the sum of those of its terms
(`SoS.Solver.Prover.GramOfDerives.gramQ`). For each term `r h` with `h ≠ 0`, `h` is an equality
`H_j` (some `j`) and `deg r ≤ ℓ - deg H_j`; the multiplier of `H_j` is the sum of the `r` of the
terms with that `j` (`SoS.Solver.Prover.GramOfDerives.multR`). The terms `r h` with `h = 0` are
dropped.

**The bound.** With the grid moments `L₀` of `SoS.Solver.GridMoments` in degree `ℓ`,
`tr G = ∑ ‖qᵢ‖₂² ≤ L₀(s') / λ` (`SoS.Solver.minEigGE_gridMoment`, `λ = SoS.Solver.gridEig n (ℓ/2)`),
and `L₀(s') ≤ ‖s'‖₁ (ℓ/2)^ℓ` (`SoS.Solver.abs_gridMoment_le`), where
`‖s'‖₁ ≤ (size of the term) / ∏_{i ∈ S} ‖A_i‖₁ ≤ (size of the term) 2^Zx`
(`SoS.Solver.Correctness.one_div_two_pow_Zof_le_prod`). As `(ℓ/2)^ℓ 2^Zx / λ ≤ 2^(16 Zx⁴)`
(`SoS.Solver.Correctness.τ_bound`), the traces sum to at most `2^(16 Zx⁴)` times the size of the
products. The multipliers have `ℓ₁` norms summing to at most `2^Zx` times the size of the terms
`r h` (`‖h‖₁ ≥ ‖h‖₂ ≥ 2^-Zx`, `SoS.Solver.Correctness.one_div_two_pow_Zof_le_coeffNorm`), so
their squared coefficients sum to at most `2^(2 Zx)` times its square.
-/

@[expose] public section

namespace SoS.Solver.Prover

open MvPolynomial SoS.Solver.Poly SoS.Solver.Coords SoS.Solver.Core SoS.Solver.Correctness

variable {x : Input × ℕ}

namespace GramOfDerives

/-! ### Polynomials on the exponent vectors of `SoS.Solver.Mono.all` -/

section Generic

variable {n : ℕ}

/-- A sum over a list, as a sum over its indices. -/
theorem sum_map_eq_sum_range {β M : Type*} [AddCommMonoid M] (l : List β) (f : β → M) (d : β) :
    (l.map f).sum = ∑ a ∈ Finset.range l.length, f (l.getD a d) := by
  rw [sum_map_getElem, Finset.sum_range]
  exact Finset.sum_congr rfl fun a _ => by rw [List.getD_eq_getElem _ _ a.isLt]; rfl

/-- A sum over the monomials of degree at most `D`, as a sum over the indices of
`Mono.all n D`. -/
theorem sum_monomialsLE_eq_sum_range {M : Type*} [AddCommMonoid M] (D : ℕ)
    (F : (Fin n →₀ ℕ) → M) :
    ∑ s ∈ monomialsLE (Fin n) D, F s = ∑ a ∈ Finset.range (Mono.all n D).length,
      F (Mono.toFinsupp n ((Mono.all n D).getD a [])) := by
  rw [sum_monomialsLE, sum_map_eq_sum_range _ _ []]

/-- A polynomial of degree at most `D` is the combination of the monomials `x^(m_a)`,
`m_a ∈ Mono.all n D`, with its coefficients. -/
theorem eq_sum_range {D : ℕ} {ms : List (List ℕ)} (hms : ms = Mono.all n D)
    {p : MvPolynomial (Fin n) ℝ} (hp : p.totalDegree ≤ D) :
    p = ∑ a ∈ Finset.range ms.length, C (p.coeff (Mono.toFinsupp n (ms.getD a []))) *
      monomial (Mono.toFinsupp n (ms.getD a [])) 1 := by
  subst hms
  rw [← sum_monomialsLE_eq_sum_range D (fun s => C (p.coeff s) * monomial s 1)]
  simp_rw [C_mul_monomial, mul_one]
  conv_lhs => rw [p.as_sum]
  refine Finset.sum_subset (fun s hs => mem_monomialsLE.2 ((le_totalDegree hs).trans hp))
    fun s _ hs => ?_
  rw [notMem_support_iff.1 hs, monomial_zero]

/-- The squared coefficient norm of a polynomial of degree at most `D`, over `Mono.all n D`. -/
theorem coeffNorm_sq_eq_sum_range {D : ℕ} {ms : List (List ℕ)} (hms : ms = Mono.all n D)
    {p : MvPolynomial (Fin n) ℝ} (hp : p.totalDegree ≤ D) :
    coeffNorm p ^ 2 =
      ∑ a ∈ Finset.range ms.length, p.coeff (Mono.toFinsupp n (ms.getD a [])) ^ 2 := by
  subst hms
  rw [← sum_monomialsLE_eq_sum_range D (fun s => p.coeff s ^ 2), coeffNorm,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Finset.sum_subset (fun s hs => mem_monomialsLE.2 ((le_totalDegree hs).trans hp))
    fun s _ hs => ?_
  rw [notMem_support_iff.1 hs, sq, mul_zero]

theorem monomial_mul_monomial_one (u v : Fin n →₀ ℕ) :
    (monomial u 1 * monomial v 1 : MvPolynomial (Fin n) ℝ) = monomial (u + v) 1 := by
  rw [monomial_mul_monomial, mul_one]

/-- **A sum of squares as a Gram value**: `∑_q q² = ∑_{a,b} G_ab x^(m_a + m_b)`, for the Gram
entries `G_ab = ∑_q q_(m_a) q_(m_b)` on the exponent vectors `m_a ∈ Mono.all n D`, when every `q`
has degree at most `D`. -/
theorem sum_mul_self_eq_gram {D : ℕ} {ms : List (List ℕ)} (hms : ms = Mono.all n D)
    (L : List (MvPolynomial (Fin n) ℝ)) (hL : ∀ q ∈ L, q.totalDegree ≤ D) :
    (L.map fun q => q * q).sum = ∑ a ∈ Finset.range ms.length, ∑ b ∈ Finset.range ms.length,
      C ((L.map fun q => q.coeff (Mono.toFinsupp n (ms.getD a [])) *
        q.coeff (Mono.toFinsupp n (ms.getD b []))).sum) *
      monomial (Mono.toFinsupp n (ms.getD a []) + Mono.toFinsupp n (ms.getD b [])) 1 := by
  induction L with
  | nil => simp
  | cons q L ih =>
    rw [List.map_cons, List.sum_cons, ih fun p hp => hL p (List.mem_cons_of_mem _ hp)]
    simp only [List.map_cons, List.sum_cons, map_add, add_mul, Finset.sum_add_distrib]
    congr 1
    conv_lhs => rw [eq_sum_range hms (hL q List.mem_cons_self)]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [C_mul, ← monomial_mul_monomial_one]
    ring

/-- **Sums of squares times a product as a Gram value**: for lists `L i` of polynomials of degree
at most `D`, `∑_i (∑_{q ∈ L i} q²) f = ∑_{a,b} (∑_i G_ab(L i)) x^(m_a + m_b) f`. -/
theorem sum_gram_mul {ι : Type*} {D : ℕ} {ms : List (List ℕ)} (hms : ms = Mono.all n D)
    (I : Finset ι) (L : ι → List (MvPolynomial (Fin n) ℝ))
    (hL : ∀ i ∈ I, ∀ q ∈ L i, q.totalDegree ≤ D) (f : MvPolynomial (Fin n) ℝ) :
    ∑ a ∈ Finset.range ms.length, ∑ b ∈ Finset.range ms.length,
      C (∑ i ∈ I, ((L i).map fun q => q.coeff (Mono.toFinsupp n (ms.getD a [])) *
        q.coeff (Mono.toFinsupp n (ms.getD b []))).sum) *
      (monomial (Mono.toFinsupp n (ms.getD a []) + Mono.toFinsupp n (ms.getD b [])) 1 * f) =
    ∑ i ∈ I, ((L i).map fun q => q * q).sum * f := by
  have h : ∀ i ∈ I, ((L i).map fun q => q * q).sum * f =
      ∑ a ∈ Finset.range ms.length, ∑ b ∈ Finset.range ms.length,
        C (((L i).map fun q => q.coeff (Mono.toFinsupp n (ms.getD a [])) *
          q.coeff (Mono.toFinsupp n (ms.getD b []))).sum) *
        (monomial (Mono.toFinsupp n (ms.getD a []) + Mono.toFinsupp n (ms.getD b [])) 1 * f) := by
    intro i hi
    rw [sum_mul_self_eq_gram hms (L i) (hL i hi), Finset.sum_mul]
    simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_congr rfl h, Finset.sum_comm (s := I)]
  simp only [map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- The trace of the Gram matrix of a list of polynomials of degree at most `D` is the sum of
their squared coefficient norms. -/
theorem sum_gram_diag {D : ℕ} {ms : List (List ℕ)} (hms : ms = Mono.all n D)
    (L : List (MvPolynomial (Fin n) ℝ)) (hL : ∀ q ∈ L, q.totalDegree ≤ D) :
    ∑ a ∈ Finset.range ms.length, (L.map fun q => q.coeff (Mono.toFinsupp n (ms.getD a [])) *
        q.coeff (Mono.toFinsupp n (ms.getD a []))).sum = (L.map fun q => coeffNorm q ^ 2).sum := by
  induction L with
  | nil => simp
  | cons q L ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    rw [ih fun p hp => hL p (List.mem_cons_of_mem _ hp),
      coeffNorm_sq_eq_sum_range hms (hL q List.mem_cons_self)]
    simp only [sq]

/-- A Gram matrix `(∑_q c_q(a) c_q(b))_{a,b}` is positive semidefinite. -/
theorem posSemidef_gram_list {β : Type*} {m : ℕ} (L : List β) (c : β → ℕ → ℝ) :
    (Matrix.of fun a b : Fin m => (L.map fun q => c q a * c q b).sum).PosSemidef := by
  induction L with
  | nil =>
    have h0 :
        (Matrix.of fun a b : Fin m => (([] : List β).map fun q => c q a * c q b).sum) = 0 := by
      ext a b
      simp
    rw [h0]
    exact .zero
  | cons q L ih =>
    have h : (Matrix.of fun a b : Fin m => ((q :: L).map fun q => c q a * c q b).sum) =
        Matrix.vecMulVec (fun a : Fin m => c q a) (star fun a : Fin m => c q a) +
          Matrix.of fun a b : Fin m => (L.map fun q => c q a * c q b).sum := by
      ext a b
      simp [Matrix.vecMulVec_apply]
    rw [h]
    exact (Matrix.posSemidef_vecMulVec_self_star _).add ih

/-- A sum of Gram matrices is positive semidefinite. -/
theorem posSemidef_gram {β ι : Type*} {m : ℕ} (I : Finset ι) (Ls : ι → List β)
    (c : β → ℕ → ℝ) :
    (Matrix.of fun a b : Fin m => ∑ i ∈ I, ((Ls i).map fun q => c q a * c q b).sum).PosSemidef := by
  have h : (Matrix.of fun a b : Fin m => ∑ i ∈ I, ((Ls i).map fun q => c q a * c q b).sum) =
      ∑ i ∈ I, Matrix.of fun a b : Fin m => ((Ls i).map fun q => c q a * c q b).sum := by
    ext a b
    simp [Matrix.sum_apply]
  rw [h]
  exact Matrix.posSemidef_sum I fun i _ => posSemidef_gram_list (Ls i) c

/-- **The trace bound**: for polynomials `q` of degree at most `d ≥ 1`,
`∑ ‖q‖₂² ≤ d^(2d) / λ · ‖∑ q²‖₁`, with `λ = SoS.Solver.gridEig n d`. -/
theorem sum_coeffNorm_sq_le {d : ℕ} (hd : 1 ≤ d) (L : List (MvPolynomial (Fin n) ℝ))
    (hL : ∀ q ∈ L, 2 * q.totalDegree ≤ 2 * d) :
    (L.map fun q => coeffNorm q ^ 2).sum ≤
      (d : ℝ) ^ (2 * d) / gridEig n d * coeffNorm1 (L.map fun q => q * q).sum := by
  set Λ := riesz fun m : Fin n →₀ ℕ => (gridMoment d m : ℝ)
  have hΛ := minEigGE_gridMoment (σ := Fin n) d
  rw [Fintype.card_fin] at hΛ
  have hlam : (0 : ℝ) < gridEig n d := by exact_mod_cast gridEig_pos n d
  have h1 : (gridEig n d : ℝ) * (L.map fun q => coeffNorm q ^ 2).sum ≤
      Λ (L.map fun q => q * q).sum := by
    rw [← List.sum_map_mul_left, map_list_sum, List.map_map]
    exact List.sum_le_sum fun q hq => hΛ q (hL q hq)
  set s := (L.map fun q => q * q).sum
  have hs : s.totalDegree ≤ 2 * d := totalDegree_list_sum_le fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact (totalDegree_mul q q).trans (by have := hL q hq; omega)
  have h2 : Λ s ≤ (d : ℝ) ^ (2 * d) * coeffNorm1 s := by
    rw [riesz_apply, coeffNorm1, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    calc s.coeff m * (gridMoment d m : ℝ) ≤ |s.coeff m| * |(gridMoment d m : ℝ)| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ |s.coeff m| * (d : ℝ) ^ (2 * d) := by
          gcongr
          refine (abs_gridMoment_le d m).trans (pow_le_pow_right₀ (by exact_mod_cast hd) ?_)
          exact (le_totalDegree hm).trans hs
      _ = _ := mul_comm _ _
  rw [div_mul_eq_mul_div, le_div_iff₀ hlam, mul_comm]
  exact h1.trans h2

end Generic

/-! ### A term of a certificate -/

section Term

variable {n : ℕ} {A : ListSystem (Fin n)} {ℓ : ℕ}

/-- A product of nonnegative constant constraints is a sum of squares. -/
theorem isSumSq_prod_const (hc : ∀ f ∈ A, f.totalDegree = 0 → 0 ≤ f.coeff 0)
    {T : Finset (MvPolynomial (Fin n) ℝ)} (hT : ∀ p ∈ T, p ∈ A) :
    IsSumSq (∏ p ∈ T with p.totalDegree = 0, p) := by
  refine IsSumSq.prod fun p hp => ?_
  obtain ⟨hpT, h0⟩ := Finset.mem_filter.1 hp
  have hnn := hc p (hT p hpT) h0
  rw [totalDegree_eq_zero_iff_eq_C.1 h0, ← Real.mul_self_sqrt hnn, C_mul]
  exact IsSumSq.mul_self _

/-- **A term `s ∏_{p ∈ T} p` of a certificate**, from a list of inequalities with no repetition and
nonnegative constants: the constants `T₀` of `T` move into the sum of squares,
`s' = s ∏_{p ∈ T₀} p`, and the others are the inequalities of a set of indices `S`, empty or one
of `SoS.Solver.Lifted.sets`, with no larger degree and size. -/
theorem exists_set (hA : A.Nodup) (hc : ∀ f ∈ A, f.totalDegree = 0 → 0 ≤ f.coeff 0)
    {T : Finset (MvPolynomial (Fin n) ℝ)} {s : MvPolynomial (Fin n) ℝ} (hT : ∀ p ∈ T, p ∈ A)
    (hs : IsSumSq s) (hdeg : s.totalDegree + ∑ p ∈ T, p.totalDegree ≤ ℓ) :
    ∃ S : Finset (Fin A.length), ∃ s' : MvPolynomial (Fin n) ℝ,
      (S = ∅ ∨ S ∈ Lifted.sets A ℓ) ∧ IsSumSq s' ∧ s * ∏ p ∈ T, p = s' * ListSystem.prod A S ∧
      s'.totalDegree + ListSystem.degree A S ≤ ℓ ∧
      coeffNorm1 s' * ∏ i ∈ S, coeffNorm1 (A.get i) ≤ coeffNorm1 s * ∏ p ∈ T, coeffNorm1 p := by
  classical
  have hd0 : ∑ p ∈ T with p.totalDegree = 0, p.totalDegree = 0 :=
    Finset.sum_eq_zero fun p hp => (Finset.mem_filter.1 hp).2
  have hdT := Finset.sum_filter_add_sum_filter_not T (fun p => p.totalDegree = 0)
    fun p => p.totalDegree
  set T₁ := T.filter fun p => ¬p.totalDegree = 0
  set S := Finset.univ.filter fun i : Fin A.length => A.get i ∈ T₁
  have hinj : Function.Injective A.get := List.nodup_iff_injective_get.1 hA
  have himg : S.image A.get = T₁ := by
    ext p
    simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hp
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 (hT p (Finset.mem_filter.1 hp).1)
      exact ⟨i, hp, rfl⟩
  have hprod : ListSystem.prod A S = ∏ p ∈ T₁, p := by
    rw [ListSystem.prod, ← himg, Finset.prod_image hinj.injOn]
  have hnorm : ∏ i ∈ S, coeffNorm1 (A.get i) = ∏ p ∈ T₁, coeffNorm1 p := by
    rw [← himg, Finset.prod_image hinj.injOn]
  have hdS : ListSystem.degree A S = ∑ p ∈ T₁, p.totalDegree := by
    rw [ListSystem.degree, ← himg, Finset.sum_image hinj.injOn]
  refine ⟨S, s * ∏ p ∈ T with p.totalDegree = 0, p, ?_, hs.mul (isSumSq_prod_const hc hT), ?_,
    ?_, ?_⟩
  · by_cases hS : S = ∅
    · exact Or.inl hS
    refine Or.inr ?_
    unfold Lifted.sets
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Finset.nonempty_of_ne_empty hS, fun i hi => ?_, ?_⟩
    · exact (Finset.mem_filter.1 (Finset.mem_filter.1 hi).2).2
    · rw [hdS]
      omega
  · rw [hprod, mul_assoc, Finset.prod_filter_mul_prod_filter_not]
  · have h1 := totalDegree_mul s (∏ p ∈ T with p.totalDegree = 0, p)
    have h2 := totalDegree_finsetProd (T.filter fun p => p.totalDegree = 0) fun p => p
    rw [hdS]
    omega
  · rw [hnorm, ← Finset.prod_filter_mul_prod_filter_not T (fun p => p.totalDegree = 0), ← mul_assoc]
    gcongr
    exact (coeffNorm1_mul_le _ _).trans (by gcongr; exact coeffNorm1_prod_le _ _)

end Term

/-! ### The blocks -/

section Blocks

/-- The size `Zx` of the solver's bounds, at the input `x`. -/
theorem Zof_eq_sizeZ : Zof x.1.1 x.1.2.1 x.1.2.2 x.2 = sizeZ x.1 x.2 := rfl

/-- The product of the inequalities of the block `ind S` is that of `S`. -/
theorem ineqProd_idx_ind (S : Finset (Fin x.1.1.ineqList.length)) :
    ProofData.ineqProd x.1.1 (idx x (ind S)) = ListSystem.prod x.1.1.ineqList S := by
  refine Eq.trans ?_ (prod_pick_toPoly x.1.1.numVars x.1.1.ineqs S)
  rw [ProofData.ineqProd, pick, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  have h0 : RawPoly.toPoly x.1.1.numVars [] = 0 := by simp [RawPoly.toPoly]
  change (x.1.1.ineqs.map (RawPoly.toPoly _)).getD i 0 = (x.1.1.ineqs.getD i []).toPoly _
  rw [← h0, List.getD_map]

variable (hP : x.1.1.Valid) (hL : BudgetOK x.1.1 x.2)
include hP hL

/-- The block of a set `S` of inequalities, empty or one of `SoS.Solver.Lifted.sets`: its product
and its degree are those of `S`. -/
theorem exists_block_of_set {S : Finset (Fin x.1.1.ineqList.length)}
    (hS : S = ∅ ∨ S ∈ Lifted.sets x.1.1.ineqList x.1.1.degree) :
    ∃ k < (blocks x).length,
      ProofData.ineqProd x.1.1 (idx x (blk x k)) = ListSystem.prod x.1.1.ineqList S ∧
      dsum (degs x.1.1) (blk x k) = ListSystem.degree x.1.1.ineqList S := by
  rcases hS with rfl | hS
  · have h0 : blk x 0 = [] := by simp [blk, blocks]
    refine ⟨0, by rw [blocks_eq hP hL]; simp, ?_, ?_⟩
    · rw [h0]
      simp [ProofData.ineqProd, idx]
    · rw [h0]
      simp [dsum]
  · have hv : ind S ∈ blocks x := by
      rw [blocks_eq hP hL]
      exact List.mem_cons_of_mem _ ((mem_setsL (degsSpec x.1.1)).2 ⟨S, hS, rfl⟩)
    obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem hv
    have hblk : blk x k = ind S := by rw [blk, List.getD_eq_getElem _ _ hk, hkv]
    refine ⟨k, hk, ?_, ?_⟩
    · rw [hblk, ineqProd_idx_ind]
    · rw [hblk, dsum_ind_eq_of_mem (degsSpec x.1.1) hS]

/-- **A term `s ∏_{p ∈ T} p` of a proof is a Gram term of a block `k`**:
`s ∏_{p ∈ T} p = (∑ q²) ∏_{i ∈ S_k} A_i` with `deg q ≤ ⌊(ℓ - deg S_k) / 2⌋` and
`‖∑ q²‖₁ ≤ 2^Zx ‖s‖₁ ∏_{p ∈ T} ‖p‖₁`. -/
theorem exists_block {T : Finset (MvPolynomial (Fin x.1.1.numVars) ℝ)}
    {s : MvPolynomial (Fin x.1.1.numVars) ℝ}
    (hT : (T : Set (MvPolynomial (Fin x.1.1.numVars) ℝ)) ⊆ x.1.1.system.ineq) (hs : IsSumSq s)
    (hdeg : s.totalDegree + ∑ p ∈ T, p.totalDegree ≤ x.1.1.degree) :
    ∃ k < (blocks x).length, ∃ L : List (MvPolynomial (Fin x.1.1.numVars) ℝ),
      s * ∏ p ∈ T, p = (L.map fun q => q * q).sum * ProofData.ineqProd x.1.1 (idx x (blk x k)) ∧
      (∀ q ∈ L, q.totalDegree ≤ (x.1.1.degree - dsum (degs x.1.1) (blk x k)) / 2) ∧
      coeffNorm1 (L.map fun q => q * q).sum ≤
        2 ^ sizeZ x.1 x.2 * (coeffNorm1 s * ∏ p ∈ T, coeffNorm1 p) := by
  obtain ⟨S, s', hS, hs', hval, hdeg', hnorm⟩ :=
    exists_set hP.nodup hP.const_nonneg (fun p hp => hT hp) hs hdeg
  obtain ⟨k, hk, hprod, hdsum⟩ := exists_block_of_set hP hL hS
  obtain ⟨L, rfl, hLdeg⟩ := IsSumSq.exists_list_of_totalDegree_le hs'
    (ℓ := x.1.1.degree - ListSystem.degree x.1.1.ineqList S) (by omega)
  refine ⟨k, hk, L, by rw [hval, hprod], fun q hq => ?_, ?_⟩
  · rw [hdsum]
    have := hLdeg q hq
    omega
  have h1 : 1 ≤ 2 ^ sizeZ x.1 x.2 * ∏ i ∈ S, coeffNorm1 (x.1.1.ineqList.get i) := by
    rcases hS with rfl | hS
    · rw [Finset.prod_empty, mul_one]
      exact one_le_pow₀ (by norm_num)
    · have h2 : (1 : ℝ) / 2 ^ sizeZ x.1 x.2 ≤ ∏ i ∈ S, coeffNorm1 (x.1.1.ineqList.get i) :=
        (one_div_two_pow_Zof_le_prod (η := x.1.2.1) (γ := x.1.2.2) (L := x.2) hS).trans
          (Finset.prod_le_prod₀ (fun _ _ => coeffNorm_nonneg _)
            fun _ _ => coeffNorm_le_coeffNorm1 _)
      rwa [div_le_iff₀ (by positivity), mul_comm] at h2
  calc coeffNorm1 (L.map fun q => q * q).sum
      ≤ coeffNorm1 (L.map fun q => q * q).sum *
          (2 ^ sizeZ x.1 x.2 * ∏ i ∈ S, coeffNorm1 (x.1.1.ineqList.get i)) :=
        le_mul_of_one_le_right (coeffNorm1_nonneg _) h1
    _ = 2 ^ sizeZ x.1 x.2 *
          (coeffNorm1 (L.map fun q => q * q).sum * ∏ i ∈ S, coeffNorm1 (x.1.1.ineqList.get i)) := by
        ring
    _ ≤ _ := by gcongr

end Blocks

/-! ### The Gram matrices of the blocks -/

section Gram

variable (x) in
/-- The Gram entries of the block `k`, for terms `i` in the blocks `kOf i` with lists `L i`: the
sum, over the terms of the block, of the Gram entries `∑_q q_(m_a) q_(m_b)` of their lists. -/
noncomputable def gramQ {N : ℕ} (kOf : Fin N → ℕ)
    (L : Fin N → List (MvPolynomial (Fin x.1.1.numVars) ℝ)) (k a b : ℕ) : ℝ :=
  ∑ i with kOf i = k, ((L i).map fun q =>
    q.coeff (Mono.toFinsupp x.1.1.numVars ((ms x (blk x k)).getD a [])) *
      q.coeff (Mono.toFinsupp x.1.1.numVars ((ms x (blk x k)).getD b []))).sum

variable {N : ℕ} {kOf : Fin N → ℕ} {L : Fin N → List (MvPolynomial (Fin x.1.1.numVars) ℝ)}

/-- The Gram matrices of the blocks are positive semidefinite. -/
theorem posSemidef_gramQ (k : ℕ) :
    (Matrix.of fun a b : Fin (gsz x k) => gramQ x kOf L k a b).PosSemidef := by
  unfold gramQ
  exact posSemidef_gram _ L
    fun q a => q.coeff (Mono.toFinsupp x.1.1.numVars ((ms x (blk x k)).getD a []))

theorem blk_mem {k : ℕ} (hk : k < (blocks x).length) : blk x k ∈ blocks x := by
  rw [blk, List.getD_eq_getElem _ _ hk]
  exact List.getElem_mem hk

variable (hP : x.1.1.Valid) (hL : BudgetOK x.1.1 x.2)
include hP hL

/-- The Gram value of the block `k` is the sum of the terms of the block. -/
theorem gramQ_value_block {k : ℕ} (hk : k < (blocks x).length)
    (hLdeg : ∀ i, kOf i = k →
      ∀ q ∈ L i, q.totalDegree ≤ (x.1.1.degree - dsum (degs x.1.1) (blk x k)) / 2) :
    ∑ a ∈ Finset.range (gsz x k), ∑ b ∈ Finset.range (gsz x k), C (gramQ x kOf L k a b) *
      (shift (nV x) (addE (nV x) ((ms x (blk x k)).getD a []) ((ms x (blk x k)).getD b []))
        (prodOf x (blk x k))).toPoly x.1.1.numVars =
      ∑ i with kOf i = k,
        ((L i).map fun q => q * q).sum * ProofData.ineqProd x.1.1 (idx x (blk x k)) := by
  have hv := blk_mem hk
  have hms := ms_eq hP hL (blk x k)
  rw [nV_eq hP hL]
  simp_rw [toPoly_shift, toFinsupp_addE, toPoly_prodOf hP hL hv]
  unfold gramQ gsz
  exact sum_gram_mul hms _ L (fun i hi => hLdeg i (Finset.mem_filter.1 hi).2) _

/-- The Gram value of all the blocks is the sum of the terms. -/
theorem gramQ_value (hk : ∀ i, kOf i < (blocks x).length)
    (hLdeg : ∀ i, ∀ q ∈ L i,
      q.totalDegree ≤ (x.1.1.degree - dsum (degs x.1.1) (blk x (kOf i))) / 2) :
    ∑ k ∈ Finset.range (blocks x).length, ∑ a ∈ Finset.range (gsz x k),
      ∑ b ∈ Finset.range (gsz x k), C (gramQ x kOf L k a b) * (shift (nV x) (addE (nV x)
        ((ms x (blk x k)).getD a []) ((ms x (blk x k)).getD b [])) (prodOf x (blk x k))).toPoly
          x.1.1.numVars =
      ∑ i, ((L i).map fun q => q * q).sum * ProofData.ineqProd x.1.1 (idx x (blk x (kOf i))) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (blocks x).length)
    (g := kOf) fun i _ => Finset.mem_range.2 (hk i)]
  refine Finset.sum_congr rfl fun k hk' => ?_
  rw [gramQ_value_block hP hL (Finset.mem_range.1 hk') fun i hi => by subst hi; exact hLdeg i]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]

/-- The traces of the Gram matrices of the blocks sum to the squared coefficient norms of all the
polynomials of the lists. -/
theorem gramQ_trace (hk : ∀ i, kOf i < (blocks x).length)
    (hLdeg : ∀ i, ∀ q ∈ L i,
      q.totalDegree ≤ (x.1.1.degree - dsum (degs x.1.1) (blk x (kOf i))) / 2) :
    ∑ k ∈ Finset.range (blocks x).length, ∑ a ∈ Finset.range (gsz x k), gramQ x kOf L k a a =
      ∑ i, ((L i).map fun q => coeffNorm q ^ 2).sum := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (blocks x).length)
    (g := kOf) fun i _ => Finset.mem_range.2 (hk i)]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold gramQ
  rw [Finset.sum_comm (s := Finset.range (gsz x k))]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain rfl := (Finset.mem_filter.1 hi).2
  exact sum_gram_diag (ms_eq hP hL _) (L i) (hLdeg i)

/-- The constant of the trace bound: `(ℓ/2)^ℓ / λ · 2^Zx ≤ 2^(16 Zx⁴)`, by
`SoS.Solver.Correctness.τ_bound`. -/
theorem gram_const_le :
    ((x.1.1.degree / 2 : ℕ) : ℝ) ^ (2 * (x.1.1.degree / 2)) /
        gridEig x.1.1.numVars (x.1.1.degree / 2) * 2 ^ sizeZ x.1 x.2 ≤
      2 ^ (16 * sizeZ x.1 x.2 ^ 4) := by
  have hZ4 : 4 ≤ sizeZ x.1 x.2 := four_le_Zof (P := x.1.1) (η := x.1.2.1) (γ := x.1.2.2)
  have hn : x.1.1.numVars ≤ sizeZ x.1 x.2 :=
    (numVars_le_length hP).trans (lenP_le_Zof (η := x.1.2.1) (γ := x.1.2.2) (L := x.2))
  have hd : x.1.1.degree / 2 ≤ sizeZ x.1 x.2 := (Nat.div_le_self _ _).trans
    (hL.enough.deg.trans (by
      have := budget_le_Zof (P := x.1.1) (η := x.1.2.1) (γ := x.1.2.2) (L := x.2)
      rw [Zof_eq_sizeZ] at this
      omega))
  set Z := sizeZ x.1 x.2
  set d := x.1.1.degree / 2
  have hlam : (0 : ℝ) < gridEig x.1.1.numVars d := by exact_mod_cast gridEig_pos _ _
  have key : (2 : ℝ) ^ (8 * Z ^ 2) ≤ 2 ^ (16 * Z ^ 4) * gridEig x.1.1.numVars d := by
    have h := τ_bound hZ4 hn hd
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul] at h
    linarith
  have hd2 : (d : ℝ) ≤ 2 ^ Z := by exact_mod_cast hd.trans Nat.lt_two_pow_self.le
  rw [div_mul_eq_mul_div, div_le_iff₀ hlam]
  calc (d : ℝ) ^ (2 * d) * 2 ^ Z ≤ (2 ^ Z) ^ (2 * d) * 2 ^ Z := by gcongr
    _ = 2 ^ (Z * (2 * d) + Z) := by rw [pow_add, ← pow_mul]
    _ ≤ 2 ^ (8 * Z ^ 2) := two_pow_le (by nlinarith)
    _ ≤ _ := key

/-- **The Gram matrices of the products of a certificate**: positive semidefinite, of Gram value
the sum of the products, with traces summing to at most `2^(16 Zx⁴)` times their size. -/
theorem exists_gram (c : Certificate x.1.1.system)
    (hc : ∀ t ∈ c.pos, t.2.totalDegree + ∑ p ∈ t.1, p.totalDegree ≤ x.1.1.degree) :
    ∃ Q : ℕ → ℕ → ℕ → ℝ,
      (∀ k < (blocks x).length, (Matrix.of fun a b : Fin (gsz x k) => Q k a b).PosSemidef) ∧
      ∑ k ∈ Finset.range (blocks x).length, ∑ a ∈ Finset.range (gsz x k),
        ∑ b ∈ Finset.range (gsz x k), C (Q k a b) * (shift (nV x) (addE (nV x)
          ((ms x (blk x k)).getD a []) ((ms x (blk x k)).getD b [])) (prodOf x (blk x k))).toPoly
            x.1.1.numVars = c.posValue ∧
      ∑ k ∈ Finset.range (blocks x).length, ∑ a ∈ Finset.range (gsz x k), Q k a a ≤
        2 ^ (16 * sizeZ x.1 x.2 ^ 4) * c.posSize := by
  have hmem : ∀ i : Fin c.pos.length, c.pos[i] ∈ c.pos := fun i => List.getElem_mem i.isLt
  choose kOf hk L hval hLdeg hnorm using fun i : Fin c.pos.length =>
    exists_block hP hL (c.subset_ineq _ (hmem i)) (c.isSumSq_pos _ (hmem i)) (hc _ (hmem i))
  refine ⟨gramQ x kOf L, fun k _ => posSemidef_gramQ k, ?_, ?_⟩
  · rw [gramQ_value hP hL hk hLdeg, Certificate.posValue, sum_map_getElem]
    exact Finset.sum_congr rfl fun i _ => (hval i).symm
  rw [gramQ_trace hP hL hk hLdeg, Certificate.posSize, sum_map_getElem, Finset.mul_sum]
  have hd1 : 1 ≤ x.1.1.degree / 2 := by have := hP.two_le_degree; omega
  have hK : (0 : ℝ) ≤ ((x.1.1.degree / 2 : ℕ) : ℝ) ^ (2 * (x.1.1.degree / 2)) /
      gridEig x.1.1.numVars (x.1.1.degree / 2) :=
    div_nonneg (by positivity) (by exact_mod_cast (gridEig_pos _ _).le)
  refine Finset.sum_le_sum fun i _ => ?_
  have hsize : 0 ≤ coeffNorm1 c.pos[i].2 * ∏ p ∈ c.pos[i].1, coeffNorm1 p :=
    mul_nonneg (coeffNorm1_nonneg _) (Finset.prod_nonneg fun _ _ => coeffNorm1_nonneg _)
  calc ((L i).map fun q => coeffNorm q ^ 2).sum
      ≤ ((x.1.1.degree / 2 : ℕ) : ℝ) ^ (2 * (x.1.1.degree / 2)) /
          gridEig x.1.1.numVars (x.1.1.degree / 2) * coeffNorm1 ((L i).map fun q => q * q).sum :=
        sum_coeffNorm_sq_le hd1 (L i) fun q hq => by have := hLdeg i q hq; omega
    _ ≤ ((x.1.1.degree / 2 : ℕ) : ℝ) ^ (2 * (x.1.1.degree / 2)) /
          gridEig x.1.1.numVars (x.1.1.degree / 2) * (2 ^ sizeZ x.1 x.2 *
            (coeffNorm1 c.pos[i].2 * ∏ p ∈ c.pos[i].1, coeffNorm1 p)) :=
        mul_le_mul_of_nonneg_left (hnorm i) hK
    _ ≤ 2 ^ (16 * sizeZ x.1 x.2 ^ 4) *
          (coeffNorm1 c.pos[i].2 * ∏ p ∈ c.pos[i].1, coeffNorm1 p) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (gram_const_le hP hL) hsize

end Gram

/-! ### The multipliers of the equalities -/

section Mult

variable {n M ℓ : ℕ} {jOf : Fin M → ℕ} {h r : Fin M → MvPolynomial (Fin n) ℝ}
  {H : ℕ → MvPolynomial (Fin n) ℝ}

variable (jOf h r) in
/-- The multiplier of the `j`-th equality: the sum of the multipliers `r i` of the terms
`r i · h i` with `h i ≠ 0` assigned to `j`. -/
noncomputable def multR (j : ℕ) : MvPolynomial (Fin n) ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => h i ≠ 0) with jOf i = j, r i

/-- `∑ aᵢ² ≤ (∑ aᵢ)²` for `aᵢ ≥ 0`. -/
theorem sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  rw [sq, Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hf hi) (hf i hi)

variable (hdeg : ∀ i, (r i).totalDegree + (h i).totalDegree ≤ ℓ)
  (hjh : ∀ i, h i ≠ 0 → H (jOf i) = h i)
include hdeg hjh

/-- The multiplier of `H_j` has degree at most `ℓ - deg H_j`. -/
theorem totalDegree_multR_le (j : ℕ) : (multR jOf h r j).totalDegree ≤ ℓ - (H j).totalDegree := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  obtain ⟨hi', rfl⟩ := Finset.mem_filter.1 hi
  rw [hjh i (Finset.mem_filter.1 hi').2]
  have := hdeg i
  omega

/-- The multiplier of an equality of degree above `ℓ` is `0`. -/
theorem multR_eq_zero {j : ℕ} (hj : ℓ < (H j).totalDegree) : multR jOf h r j = 0 := by
  refine Finset.sum_eq_zero fun i hi => ?_
  obtain ⟨hi', rfl⟩ := Finset.mem_filter.1 hi
  have := hdeg i
  rw [hjh i (Finset.mem_filter.1 hi').2] at hj
  omega

omit hdeg in
/-- The multipliers recover the terms: `∑_j R_j H_j = ∑_i r i h i`. -/
theorem sum_multR_mul {J : ℕ} (hj : ∀ i, jOf i < J) :
    ∑ j ∈ Finset.range J, multR jOf h r j * H j = ∑ i, r i * h i := by
  rw [← Finset.sum_filter_of_ne (p := fun i => h i ≠ 0)
      fun i _ hne h0 => hne (by rw [h0, mul_zero]),
    ← Finset.sum_fiberwise_of_maps_to (t := Finset.range J) (g := jOf)
      fun i _ => Finset.mem_range.2 (hj i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [multR, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hi', rfl⟩ := Finset.mem_filter.1 hi
  rw [hjh i (Finset.mem_filter.1 hi').2]

end Mult

/-! ### The multipliers of the equalities of the problem -/

section MultProblem

variable {M : ℕ} {jOf : Fin M → ℕ} {h r : Fin M → MvPolynomial (Fin x.1.1.numVars) ℝ}
  (hP : x.1.1.Valid) (hL : BudgetOK x.1.1 x.2)
  (hdeg : ∀ i, (r i).totalDegree + (h i).totalDegree ≤ x.1.1.degree)
  (hjh : ∀ i, h i ≠ 0 → (eqP x (jOf i)).toPoly x.1.1.numVars = h i)
include hP hL hdeg hjh

/-- The multiplier of `H_j`, on the exponent vectors `mr x j`. -/
theorem multR_value (j : ℕ) :
    ∑ b ∈ Finset.range (mr x j).length,
      C ((multR jOf h r j).coeff (Mono.toFinsupp x.1.1.numVars ((mr x j).getD b []))) *
        (shift (nV x) ((mr x j).getD b []) (eqP x j)).toPoly x.1.1.numVars =
      multR jOf h r j * (eqP x j).toPoly x.1.1.numVars := by
  rw [nV_eq hP hL]
  simp_rw [toPoly_shift, ← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  rw [mr_eq hP hL j]
  split_ifs with hj
  · exact (eq_sum_range rfl
      (totalDegree_multR_le (H := fun j => (eqP x j).toPoly _) hdeg hjh j)).symm
  · rw [multR_eq_zero (H := fun j => (eqP x j).toPoly _) hdeg hjh (by omega)]
    simp

/-- The squared coefficients of the multiplier of `H_j` on `mr x j` sum to at most `‖R_j‖₂²`. -/
theorem sum_sq_coeff_multR_le (j : ℕ) :
    ∑ b ∈ Finset.range (mr x j).length,
      (multR jOf h r j).coeff (Mono.toFinsupp x.1.1.numVars ((mr x j).getD b [])) ^ 2 ≤
        coeffNorm (multR jOf h r j) ^ 2 := by
  rw [mr_eq hP hL j]
  split_ifs with hj
  · exact (coeffNorm_sq_eq_sum_range rfl
      (totalDegree_multR_le (H := fun j => (eqP x j).toPoly _) hdeg hjh j)).symm.le
  · simp only [List.length_nil, Finset.range_zero, Finset.sum_empty]
    positivity

/-- **The bound on the multipliers**: their squared coefficients sum to at most
`(2^Zx ∑ ‖r‖₁ ‖h‖₁)²`, as `‖h‖₁ ≥ ‖h‖₂ ≥ 2^-Zx` for the nonzero equalities. -/
theorem sum_sq_multR_le (hj : ∀ i, jOf i < x.1.1.eqs.length) (hmem : ∀ i, h i ∈ x.1.1.eqList) :
    ∑ j ∈ Finset.range x.1.1.eqs.length, ∑ b ∈ Finset.range (mr x j).length,
      (multR jOf h r j).coeff (Mono.toFinsupp x.1.1.numVars ((mr x j).getD b [])) ^ 2 ≤
        (2 ^ sizeZ x.1 x.2 * ∑ i, coeffNorm1 (r i) * coeffNorm1 (h i)) ^ 2 := by
  have h1 : ∀ i ∈ Finset.univ.filter fun i => h i ≠ 0,
      coeffNorm1 (r i) ≤ 2 ^ sizeZ x.1 x.2 * (coeffNorm1 (r i) * coeffNorm1 (h i)) := by
    intro i hi
    have h2 : (1 : ℝ) / 2 ^ sizeZ x.1 x.2 ≤ coeffNorm1 (h i) :=
      (one_div_two_pow_Zof_le_coeffNorm (η := x.1.2.1) (γ := x.1.2.2) (L := x.2) (hmem i)
        (Finset.mem_filter.1 hi).2).trans (coeffNorm_le_coeffNorm1 _)
    rw [div_le_iff₀ (by positivity)] at h2
    calc coeffNorm1 (r i) ≤ coeffNorm1 (r i) * (coeffNorm1 (h i) * 2 ^ sizeZ x.1 x.2) :=
          le_mul_of_one_le_right (coeffNorm1_nonneg _) h2
      _ = _ := by ring
  calc _ ≤ ∑ j ∈ Finset.range x.1.1.eqs.length,
        (∑ i ∈ Finset.univ.filter (fun i => h i ≠ 0) with jOf i = j, coeffNorm1 (r i)) ^ 2 :=
        Finset.sum_le_sum fun j _ => (sum_sq_coeff_multR_le hP hL hdeg hjh j).trans
          (pow_le_pow_left₀ (coeffNorm_nonneg _)
            ((coeffNorm_le_coeffNorm1 _).trans (coeffNorm1_sum_le _ _)) 2)
    _ ≤ (∑ j ∈ Finset.range x.1.1.eqs.length,
        ∑ i ∈ Finset.univ.filter (fun i => h i ≠ 0) with jOf i = j, coeffNorm1 (r i)) ^ 2 :=
        sum_sq_le_sq_sum _ _ fun j _ => Finset.sum_nonneg fun _ _ => coeffNorm1_nonneg _
    _ = (∑ i ∈ Finset.univ.filter fun i => h i ≠ 0, coeffNorm1 (r i)) ^ 2 := by
        rw [Finset.sum_fiberwise_of_maps_to fun i _ => Finset.mem_range.2 (hj i)]
    _ ≤ _ := by
        refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => coeffNorm1_nonneg _) ?_ 2
        rw [Finset.mul_sum]
        exact (Finset.sum_le_sum h1).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun i _ _ => by positivity)

end MultProblem

/-- **The multipliers of a certificate of an equality**: each term `r h` with `h ≠ 0` goes to an
index `j` with `H_j = h`; the multipliers are the sums of the `r` of the same index, of Gram value
the certificate, with squared coefficients summing to at most `(2^Zx · size)²`. -/
theorem exists_mult (hP : x.1.1.Valid) (hL : BudgetOK x.1.1 x.2) (c : IdealCertificate x.1.1.system)
    (hc : c.DegreeLE x.1.1.degree) :
    ∃ r : ℕ → ℕ → ℝ,
      ∑ j ∈ Finset.range x.1.1.eqs.length, ∑ b ∈ Finset.range (mr x j).length,
        C (r j b) * (shift (nV x) ((mr x j).getD b []) (eqP x j)).toPoly x.1.1.numVars =
          c.value ∧
      ∑ j ∈ Finset.range x.1.1.eqs.length, ∑ b ∈ Finset.range (mr x j).length, r j b ^ 2 ≤
        (2 ^ sizeZ x.1 x.2 * c.size) ^ 2 := by
  have hmem : ∀ i : Fin c.terms.length, c.terms[i].1 ∈ x.1.1.eqList :=
    fun i => c.mem_eq _ (List.getElem_mem i.isLt)
  choose jOf hjlt hjeq using fun i => List.getElem_of_mem (hmem i)
  have hj : ∀ i, jOf i < x.1.1.eqs.length := fun i => by simpa [Problem.eqList] using hjlt i
  have hdeg : ∀ i : Fin c.terms.length,
      c.terms[i].2.totalDegree + c.terms[i].1.totalDegree ≤ x.1.1.degree :=
    fun i => hc _ (List.getElem_mem i.isLt)
  have hjh : ∀ i : Fin c.terms.length, c.terms[i].1 ≠ 0 →
      (eqP x (jOf i)).toPoly x.1.1.numVars = c.terms[i].1 := by
    intro i _
    have h0 : RawPoly.toPoly x.1.1.numVars [] = 0 := by simp [RawPoly.toPoly]
    rw [← hjeq i, ← List.getD_eq_getElem _ 0 (hjlt i), eqP]
    change _ = (x.1.1.eqs.map (RawPoly.toPoly _)).getD _ 0
    rw [← h0, List.getD_map]
  refine ⟨fun j b => (multR jOf (fun i => c.terms[i].1) (fun i => c.terms[i].2) j).coeff
    (Mono.toFinsupp x.1.1.numVars ((mr x j).getD b [])), ?_, ?_⟩
  · rw [Finset.sum_congr rfl fun j _ => multR_value hP hL hdeg hjh j, sum_multR_mul hjh hj,
      IdealCertificate.value, sum_map_getElem]
  · rw [IdealCertificate.size, sum_map_getElem]
    exact sum_sq_multR_le hP hL hdeg hjh hj hmem

end GramOfDerives

/-- **Gram matrices of a proof**: a degree-`ℓ` proof of `f ≥ 0` of size `Z'` from the system of a
valid problem is the Gram value of positive semidefinite Gram matrices `Q k`, one for each block,
and multiplier coefficients `r j`, with `∑_k tr Q k + ∑_{j,b} (r j b)² ≤ (Z' + 1)² 2^(20 Zx⁴)`. -/
theorem exists_gramData (hP : x.1.1.Valid) (hL : BudgetOK x.1.1 x.2) {q : ℕ} {Z' : ℝ}
    {f : MvPolynomial (Fin x.1.1.numVars) ℝ} (h : Derives x.1.1.system x.1.1.degree q Z' f) :
    ∃ (Q : ℕ → ℕ → ℕ → ℝ) (r : ℕ → ℕ → ℝ),
      (∀ k < (blocks x).length, (Matrix.of fun a b : Fin (gsz x k) => Q k a b).PosSemidef) ∧
      gramValue x Q r = f ∧
      (∑ k ∈ Finset.range (blocks x).length, ∑ a ∈ Finset.range (gsz x k), Q k a a) +
          (∑ j ∈ Finset.range x.1.1.eqs.length, ∑ b ∈ Finset.range (mr x j).length, r j b ^ 2) ≤
        (Z' + 1) ^ 2 * 2 ^ (20 * sizeZ x.1 x.2 ^ 4) := by
  obtain ⟨c, rfl, hdeg, -, hsize⟩ := h
  obtain ⟨Q, hpsd, hQ, htr⟩ := GramOfDerives.exists_gram hP hL c hdeg.1
  obtain ⟨r, hr, hrb⟩ := GramOfDerives.exists_mult hP hL c.ideal hdeg.2
  refine ⟨Q, r, hpsd, ?_, ?_⟩
  · rw [gramValue, hQ, hr]
    rfl
  have hp0 := c.posSize_nonneg
  have hi0 := c.ideal.size_nonneg
  have hpi : c.posSize + c.ideal.size ≤ Z' := hsize
  have hZ : 4 ≤ sizeZ x.1 x.2 := four_le_Zof (P := x.1.1) (η := x.1.2.1) (γ := x.1.2.2)
  set Z := sizeZ x.1 x.2
  have hZ4 : Z ≤ Z ^ 4 := Nat.le_self_pow (by norm_num) Z
  have hA : (2 : ℝ) ^ (16 * Z ^ 4) + (2 ^ Z) ^ 2 ≤ 2 ^ (20 * Z ^ 4) := by
    have h1 : (2 : ℝ) ^ (16 * Z ^ 4) ≤ 2 ^ (20 * Z ^ 4 - 1) := two_pow_le (by omega)
    have h2 : ((2 : ℝ) ^ Z) ^ 2 ≤ 2 ^ (20 * Z ^ 4 - 1) := by
      rw [← pow_mul]
      exact two_pow_le (by omega)
    have h3 : (2 : ℝ) ^ (20 * Z ^ 4) = 2 * 2 ^ (20 * Z ^ 4 - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    linarith
  have h1 : c.posSize ≤ (Z' + 1) ^ 2 := by nlinarith
  have h2 : c.ideal.size ^ 2 ≤ (Z' + 1) ^ 2 := pow_le_pow_left₀ hi0 (by linarith) 2
  calc _ ≤ 2 ^ (16 * Z ^ 4) * c.posSize + (2 ^ Z * c.ideal.size) ^ 2 := add_le_add htr hrb
    _ = 2 ^ (16 * Z ^ 4) * c.posSize + (2 ^ Z) ^ 2 * c.ideal.size ^ 2 := by ring
    _ ≤ 2 ^ (16 * Z ^ 4) * (Z' + 1) ^ 2 + (2 ^ Z) ^ 2 * (Z' + 1) ^ 2 := by gcongr
    _ = (2 ^ (16 * Z ^ 4) + (2 ^ Z) ^ 2) * (Z' + 1) ^ 2 := by ring
    _ ≤ 2 ^ (20 * Z ^ 4) * (Z' + 1) ^ 2 := by gcongr
    _ = _ := mul_comm _ _

end SoS.Solver.Prover
