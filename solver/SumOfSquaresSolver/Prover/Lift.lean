module

public import SumOfSquaresSolver.Prover.Ball
public import SumOfSquaresSolver.Prover.Gram
public import SumOfSquaresSolver.Prover.Valid
public import SumOfSquares.Gram

/-!
# A proof of size `Z` gives a competitor of the reduced problem

If the system of a valid problem proves `g ≥ 0` in degree `ℓ` with size `Z`, then a degree-`2`
pseudo-expectation satisfies the reduced problem exactly
(`SoS.Solver.Prover.exists_satisfies_reduced`). So if the solver reports that none satisfies it up
to `η`, there is no such proof.

**Proof.** With the proof of `ε - μ ∑_β x^(2β) ≥ 0` (`SoS.Solver.Prover.derives_eps_sub_mu_sqSum`),
the system proves the target `g + ε - μ ∑_β x^(2β)` (`SoS.Solver.Prover.toPoly_tgt`) with size
`Z + 2ε`, so the target is a Gram value of positive semidefinite matrices `Q_k` and multipliers
`r_j` with `∑_k tr Q_k + ‖r‖² ≤ (Z + 2ε + 1)² 2^(20 Zx⁴) ≤ B' = 2^(64 Zx⁴)`
(`SoS.Solver.Prover.exists_gramData`). Factor `Q_k(a, b) = ∑_c B_k(c, a) B_k(c, b)`
(`SoS.exists_gram_of_nonneg`), and let `b_{k,c}` be the point with `B_k(c, a)` at `z_{k,a}` and `0`
elsewhere, and `p` the point with `r_{j,b}` at `w_{j,b}` and `0` at every `z`. The functional
`Ẽ f = f(p) + ∑_{k,c} ((f(b_{k,c}) + f(-b_{k,c})) / 2 - f(0))` has, in degree at most `2`, the
moments `Ẽ 1 = 1`, `Ẽ[z_{k,a} z_{k,b}] = Q_k(a, b)`, `Ẽ[w_{j,b}] = r_{j,b}`,
`Ẽ[w_{j,b} w_{j',b'}] = r_{j,b} r_{j',b'}`, and `0` for every other monomial: its moment matrix in
degree `2` is `diag(0, Q_0, Q_1, …, 0) + (1, 0, r)(1, 0, r)ᵀ ⪰ 0`, as
`Ẽ g² = g(p)² + ∑_{k,c} (g(b_{k,c}) - g(0))²` for `deg g ≤ 1`. It is a pseudo-expectation with
these moments (`SoS.PseudoExpectation.ofMoments`). It satisfies every equality, `Ẽ h_α = 0`, as
the Gram value of its moments is the target (`SoS.Solver.Prover.apply_hEq`), and the ball
constraint, `Ẽ ‖y‖² = ∑_k tr Q_k + ‖r‖² ≤ B'` (`SoS.Solver.Prover.toPoly_ballR`). In degree `2`
the multipliers of the ball constraint, of degree `2` (`SoS.Solver.Prover.nVars_pos`), are
nonnegative constants, and those of the equalities are constants, except for an `h_α` of degree at
most `1`. A constant `h_α` is `Ẽ h_α = 0`. Otherwise `h_α` takes the same value at `±b_{k,c}`
(`SoS.Solver.Prover.apply_hEq` at the two points), so `h_α(b_{k,c}) = h_α(0)` and
`Ẽ(u h_α) = u(p) Ẽ h_α = 0` for every `u` of degree at most `1`.
-/

@[expose] public section

namespace SoS.Solver.Prover

open MvPolynomial SoS.Solver.Poly SoS.Solver.Core SoS.Solver.Correctness

namespace Lift

open Finset

/-! ### Second differences at a point -/

section Sym

variable {σ : Type*}

/-- The second difference `f ↦ (f(v) + f(-v)) / 2 - f(0)` at a point `v`: on a polynomial of
degree at most `2`, its quadratic part at `v`. -/
noncomputable def sym (v : σ → ℝ) : MvPolynomial σ ℝ →ₗ[ℝ] ℝ :=
  (2⁻¹ : ℝ) • ((aeval v).toLinearMap + (aeval (-v)).toLinearMap) - (aeval 0).toLinearMap

theorem sym_apply (v : σ → ℝ) (f : MvPolynomial σ ℝ) :
    sym v f = (eval v f + eval (-v) f) / 2 - eval 0 f := by
  simp only [sym, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
    AlgHom.toLinearMap_apply, aeval_eq_eval, smul_eq_mul]
  ring

theorem sym_one (v : σ → ℝ) : sym v 1 = 0 := by
  rw [sym_apply]
  simp only [map_one]
  norm_num

theorem sym_X (v : σ → ℝ) (i : σ) : sym v (X i) = 0 := by
  rw [sym_apply]
  simp only [eval_X, Pi.neg_apply, Pi.zero_apply]
  ring

theorem sym_X_mul_X (v : σ → ℝ) (i i' : σ) : sym v (X i * X i') = v i * v i' := by
  rw [sym_apply]
  simp only [eval_mul, eval_X, Pi.neg_apply, Pi.zero_apply]
  ring

variable [Finite σ]

/-- A polynomial of degree at most `1` is affine: `f(v) + f(-v) = 2 f(0)`. -/
theorem eval_add_eval_neg {f : MvPolynomial σ ℝ} (hf : f.totalDegree ≤ 1) (v : σ → ℝ) :
    eval v f + eval (-v) f = 2 * eval 0 f := by
  have := Fintype.ofFinite σ
  have key : ∀ m ∈ f.support,
      ∏ i, v i ^ m i + ∏ i, (-v) i ^ m i = 2 * ∏ i, (0 : σ → ℝ) i ^ m i := by
    intro m hm
    have hd : m.degree ≤ 1 := (le_totalDegree hm).trans hf
    have hneg : ∏ i, (-v) i ^ m i = (-1) ^ m.degree * ∏ i, v i ^ m i := by
      rw [Finsupp.degree_eq_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
      exact prod_congr rfl fun i _ => neg_pow (v i) (m i)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hd with h | h
    · rw [(Finsupp.degree_eq_zero_iff m).1 h]
      simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, prod_const_one]
      norm_num
    · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
        by_contra! h0
        rw [show m = 0 from Finsupp.ext h0, map_zero] at h
        exact zero_ne_one h
      have h0 : ∏ i, (0 : σ → ℝ) i ^ m i = 0 :=
        prod_eq_zero (mem_univ i) (by rw [Pi.zero_apply, zero_pow hi])
      rw [hneg, h, h0]
      ring
  simp only [eval_eq', ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun m hm => by rw [← mul_add, key m hm]; ring

/-- On polynomials of degree at most `1`, the second difference vanishes. -/
theorem sym_eq_zero {f : MvPolynomial σ ℝ} (hf : f.totalDegree ≤ 1) (v : σ → ℝ) : sym v f = 0 := by
  rw [sym_apply, eval_add_eval_neg hf v]
  ring

/-- On products of polynomials of degree at most `1`, the second difference is the product of
the increments. -/
theorem sym_mul {f g : MvPolynomial σ ℝ} (hf : f.totalDegree ≤ 1) (hg : g.totalDegree ≤ 1)
    (v : σ → ℝ) : sym v (f * g) = (eval v f - eval 0 f) * (eval v g - eval 0 g) := by
  have h₁ : eval (-v) f = 2 * eval 0 f - eval v f := by linarith [eval_add_eval_neg hf v]
  have h₂ : eval (-v) g = 2 * eval 0 g - eval v g := by linarith [eval_add_eval_neg hg v]
  rw [sym_apply, eval_mul, eval_mul, eval_mul, h₁, h₂]
  ring

end Sym

/-! ### Vectors with prescribed entries -/

section Place

variable {ι : Type*} {N : ℕ} {T : Finset ι} {φ : ι → ℕ} {c : ι → ℝ}

variable (N T φ c) in
/-- The vector with the entry `c t` at `φ t` for `t ∈ T`, and `0` elsewhere. -/
noncomputable def place (i : Fin N) : ℝ := ∑ t ∈ T, if (i : ℕ) = φ t then c t else 0

theorem sum_fin_ite {n : ℕ} (F : Fin N → ℝ) (h : n < N) :
    ∑ i : Fin N, (if (i : ℕ) = n then F i else 0) = F ⟨n, h⟩ := by
  rw [sum_eq_single ⟨n, h⟩]
  · simp
  · intro i _ hi
    rw [ite_eq_right fun h' => hi (Fin.ext h')]
  · intro h'
    exact absurd (mem_univ _) h'

theorem place_apply_of_mem (hφ : Set.InjOn φ T) {t : ι} (ht : t ∈ T) (h : φ t < N) :
    place N T φ c ⟨φ t, h⟩ = c t := by
  rw [place, sum_eq_single t]
  · simp
  · intro t' ht' hne
    rw [ite_eq_right fun h' => hne (hφ ht' ht h'.symm)]
  · intro h'
    exact absurd ht h'

theorem place_apply_of_forall_ne {i : Fin N} (h : ∀ t ∈ T, (i : ℕ) ≠ φ t) :
    place N T φ c i = 0 :=
  sum_eq_zero fun t ht => ite_eq_right (h t ht)

theorem sum_place_sq (hφ : Set.InjOn φ T) (h : ∀ t ∈ T, φ t < N) :
    ∑ i, place N T φ c i ^ 2 = ∑ t ∈ T, c t ^ 2 := by
  calc ∑ i, place N T φ c i ^ 2
      = ∑ i : Fin N, ∑ t ∈ T, if (i : ℕ) = φ t then c t * place N T φ c i else 0 := by
        refine sum_congr rfl fun i _ => ?_
        calc place N T φ c i ^ 2
            = (∑ t ∈ T, if (i : ℕ) = φ t then c t else 0) * place N T φ c i := sq _
          _ = _ := by
            rw [sum_mul]
            simp only [ite_mul, zero_mul]
    _ = ∑ t ∈ T, ∑ i : Fin N, if (i : ℕ) = φ t then c t * place N T φ c i else 0 := sum_comm
    _ = ∑ t ∈ T, c t ^ 2 := sum_congr rfl fun t ht => by
        rw [sum_fin_ite (fun i => c t * place N T φ c i) (h t ht), place_apply_of_mem hφ ht, sq]

end Place

/-! ### The variables -/

section Variables

variable {x : Input × ℕ}

theorem lt_nVars {k a : ℕ} (hk : k < (blocks x).length) (ha : a < gsz x k) :
    zOff x k + a < nVars x :=
  (zOff_add_lt hk ha).trans_le nZ_le_nVars

theorem toFinsupp_pairV {N p q : ℕ} (hp : p < N) (hq : q < N) :
    Mono.toFinsupp N (pairV N p q) = Finsupp.single ⟨p, hp⟩ 1 + Finsupp.single ⟨q, hq⟩ 1 := by
  ext i
  rw [Mono.toFinsupp_apply, pairV, List.getD_eq_getElem _ _ (by simp), List.getElem_map,
    List.getElem_range]
  simp [Finsupp.single_apply, Fin.ext_iff, eq_comm]

theorem toFinsupp_unitV {N p : ℕ} (hp : p < N) :
    Mono.toFinsupp N (unitV N p) = Finsupp.single ⟨p, hp⟩ 1 := by
  ext i
  rw [Mono.toFinsupp_apply, unitV, List.getD_eq_getElem _ _ (by simp), List.getElem_map,
    List.getElem_range]
  simp [Finsupp.single_apply, Fin.ext_iff, eq_comm]

/-- The monomial `z_{k,a} z_{k,b}` is the product of two variables. -/
theorem zz_eq {k a b : ℕ} (hk : k < (blocks x).length) (ha : a < gsz x k) (hb : b < gsz x k) :
    zz x k a b = X ⟨zOff x k + a, lt_nVars hk ha⟩ * X ⟨zOff x k + b, lt_nVars hk hb⟩ := by
  rw [zz, toFinsupp_pairV (lt_nVars hk ha) (lt_nVars hk hb), X, X, monomial_mul_monomial, one_mul]

/-- The monomial `w_{j,b}` is a variable. -/
theorem wv_eq {j b : ℕ} (hj : j < x.1.1.eqs.length) (hb : b < (mr x j).length) :
    wv x j b = X ⟨wOff x j + b, wOff_add_lt hj hb⟩ := by
  rw [wv, toFinsupp_unitV (wOff_add_lt hj hb)]
  rfl

variable (x) in
/-- The indices `(j, b)` of the variables `w_{j,b}`. -/
def wIdx : Finset ((_ : ℕ) × ℕ) := (range x.1.1.eqs.length).sigma fun j => range (mr x j).length

theorem injOn_wOff : Set.InjOn (fun t : (_ : ℕ) × ℕ => wOff x t.1 + t.2) (wIdx x) := by
  rintro ⟨j, b⟩ ht ⟨j', b'⟩ ht' h
  simp only [wIdx, coe_sigma, Set.mem_sigma_iff, coe_range, Set.mem_Iio] at ht ht'
  obtain ⟨rfl, rfl⟩ := wOff_add_inj ht.2 ht'.2 h
  rfl

end Variables

/-! ### The functional -/

section Functional

variable (x : Input × ℕ) (r : ℕ → ℕ → ℝ) (B : ℕ → ℕ → ℕ → ℝ)

/-- The point `p`: `r_{j,b}` at `w_{j,b}`, and `0` at every `z`. -/
noncomputable def ptW : Fin (nVars x) → ℝ :=
  place (nVars x) (wIdx x) (fun t => wOff x t.1 + t.2) (fun t => r t.1 t.2)

/-- The point `b_{k,c}`: `B k c a` at `z_{k,a}`, and `0` elsewhere. -/
noncomputable def ptZ (k c : ℕ) : Fin (nVars x) → ℝ :=
  place (nVars x) (range (gsz x k)) (fun a => zOff x k + a) (B k c)

/-- The functional `f ↦ f(p) + ∑_{k,c} ((f(b_{k,c}) + f(-b_{k,c})) / 2 - f(0))`. -/
noncomputable def funcl : MvPolynomial (Fin (nVars x)) ℝ →ₗ[ℝ] ℝ :=
  (aeval (ptW x r)).toLinearMap +
    ∑ k ∈ range (blocks x).length, ∑ c ∈ range (gsz x k), sym (ptZ x B k c)

theorem funcl_apply (f : MvPolynomial (Fin (nVars x)) ℝ) :
    funcl x r B f = eval (ptW x r) f +
      ∑ k ∈ range (blocks x).length, ∑ c ∈ range (gsz x k), sym (ptZ x B k c) f := by
  simp only [funcl, LinearMap.add_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply,
    aeval_eq_eval]

theorem funcl_one : funcl x r B 1 = 1 := by
  simp [funcl_apply, sym_one]

theorem funcl_X (i : Fin (nVars x)) : funcl x r B (X i) = ptW x r i := by
  simp [funcl_apply, sym_X]

theorem funcl_X_mul_X (i i' : Fin (nVars x)) :
    funcl x r B (X i * X i') = ptW x r i * ptW x r i' +
      ∑ k ∈ range (blocks x).length, ∑ c ∈ range (gsz x k), ptZ x B k c i * ptZ x B k c i' := by
  simp only [funcl_apply, sym_X_mul_X, eval_mul, eval_X]

/-- **Positive semidefinite**: `Ẽ g² = g(p)² + ∑_{k,c} (g(b_{k,c}) - g(0))²` for `deg g ≤ 1`. -/
theorem funcl_isPosSemidef : IsPosSemidef (funcl x r B) 2 := by
  intro g hg
  have hg1 : g.totalDegree ≤ 1 := by omega
  rw [funcl_apply, eval_mul]
  exact add_nonneg (mul_self_nonneg _) (sum_nonneg fun k _ => sum_nonneg fun c _ => by
    rw [sym_mul hg1 hg1]
    exact mul_self_nonneg _)

/-- **The pseudo-expectation**, with the moments of `SoS.Solver.Prover.Lift.funcl`. -/
noncomputable def pe : PseudoExpectation (Fin (nVars x)) 2 :=
  PseudoExpectation.ofMoments (fun m => funcl x r B (monomial m 1))
    (by rw [← C_apply, C_1, funcl_one])
    (by rw [riesz_moments]; exact funcl_isPosSemidef x r B)

theorem pe_apply (f : MvPolynomial (Fin (nVars x)) ℝ) : pe x r B f = funcl x r B f := by
  rw [pe, PseudoExpectation.ofMoments_apply, riesz_moments]

end Functional

/-! ### The points -/

section Points

variable {x : Input × ℕ} {r : ℕ → ℕ → ℝ} {B : ℕ → ℕ → ℕ → ℝ}

theorem ptW_zOff {k a : ℕ} (hk : k < (blocks x).length) (ha : a < gsz x k)
    (h : zOff x k + a < nVars x) : ptW x r ⟨zOff x k + a, h⟩ = 0 :=
  place_apply_of_forall_ne fun t _ => by
    have := zOff_add_lt hk ha
    have := nZ_le_wOff (x := x) t.1
    dsimp only
    omega

theorem ptW_wOff {j b : ℕ} (hj : j < x.1.1.eqs.length) (hb : b < (mr x j).length)
    (h : wOff x j + b < nVars x) : ptW x r ⟨wOff x j + b, h⟩ = r j b :=
  place_apply_of_mem (φ := fun t : (_ : ℕ) × ℕ => wOff x t.1 + t.2) (c := fun t => r t.1 t.2)
    injOn_wOff (t := ⟨j, b⟩) (by simp [wIdx, hj, hb]) h

theorem ptZ_zOff_self {k c a : ℕ} (ha : a < gsz x k) (h : zOff x k + a < nVars x) :
    ptZ x B k c ⟨zOff x k + a, h⟩ = B k c a :=
  place_apply_of_mem (φ := fun a => zOff x k + a) (fun _ _ _ _ h => Nat.add_left_cancel h)
    (mem_range.2 ha) h

theorem ptZ_zOff_ne {k k' c a : ℕ} (ha : a < gsz x k') (hne : k ≠ k')
    (h : zOff x k' + a < nVars x) :
    ptZ x B k c ⟨zOff x k' + a, h⟩ = 0 :=
  place_apply_of_forall_ne fun _ ha' heq =>
    hne (zOff_add_inj (mem_range.1 ha') ha heq.symm).1

theorem ptZ_wOff {k c j b : ℕ} (hk : k < (blocks x).length) (h : wOff x j + b < nVars x) :
    ptZ x B k c ⟨wOff x j + b, h⟩ = 0 :=
  place_apply_of_forall_ne fun a ha => by
    have := zOff_add_lt hk (mem_range.1 ha)
    have := nZ_le_wOff (x := x) j
    dsimp only
    omega

/-! ### The moments -/

theorem funcl_zz {k a b : ℕ} (hk : k < (blocks x).length) (ha : a < gsz x k) (hb : b < gsz x k) :
    funcl x r B (zz x k a b) = ∑ c ∈ range (gsz x k), B k c a * B k c b := by
  rw [zz_eq hk ha hb, funcl_X_mul_X, ptW_zOff hk ha, zero_mul, zero_add, sum_eq_single k]
  · exact sum_congr rfl fun c _ => by rw [ptZ_zOff_self ha, ptZ_zOff_self hb]
  · intro k' _ hne
    exact sum_eq_zero fun c _ => by rw [ptZ_zOff_ne ha hne, zero_mul]
  · intro h
    exact absurd (mem_range.2 hk) h

theorem funcl_wv {j b : ℕ} (hj : j < x.1.1.eqs.length) (hb : b < (mr x j).length) :
    funcl x r B (wv x j b) = r j b := by
  rw [wv_eq hj hb, funcl_X, ptW_wOff hj hb]

/-- `Ẽ ‖y‖² = ‖r‖² + ∑_{k,c} ‖B_k(c, ·)‖²`. -/
theorem funcl_sum_sq : funcl x r B (∑ i, X i ^ 2) =
    (∑ j ∈ range x.1.1.eqs.length, ∑ b ∈ range (mr x j).length, r j b ^ 2) +
      ∑ k ∈ range (blocks x).length, ∑ c ∈ range (gsz x k), ∑ a ∈ range (gsz x k),
        B k c a ^ 2 := by
  have h₁ : ∑ i, ptW x r i ^ 2 =
      ∑ j ∈ range x.1.1.eqs.length, ∑ b ∈ range (mr x j).length, r j b ^ 2 := by
    rw [ptW, sum_place_sq injOn_wOff, wIdx, sum_sigma]
    rintro ⟨j, b⟩ ht
    simp only [wIdx, mem_sigma, mem_range] at ht
    exact wOff_add_lt ht.1 ht.2
  have h₂ : ∀ k ∈ range (blocks x).length, ∀ c,
      ∑ i, ptZ x B k c i ^ 2 = ∑ a ∈ range (gsz x k), B k c a ^ 2 := fun k hk c =>
    sum_place_sq (fun _ _ _ _ h => Nat.add_left_cancel h) fun a ha =>
      lt_nVars (mem_range.1 hk) (mem_range.1 ha)
  calc funcl x r B (∑ i, X i ^ 2)
      = ∑ i, (ptW x r i ^ 2 +
          ∑ k ∈ range (blocks x).length, ∑ c ∈ range (gsz x k), ptZ x B k c i ^ 2) := by
        rw [map_sum]
        exact sum_congr rfl fun i _ => by rw [pow_two, funcl_X_mul_X]; simp only [pow_two]
    _ = _ := by
        rw [sum_add_distrib, h₁, sum_comm]
        congr 1
        refine sum_congr rfl fun k hk => ?_
        rw [sum_comm]
        exact sum_congr rfl fun c _ => h₂ k hk c

end Points

/-! ### The constraints -/

section Constraints

variable {x : Input × ℕ} {Q : ℕ → ℕ → ℕ → ℝ} {r : ℕ → ℕ → ℝ} {B : ℕ → ℕ → ℕ → ℝ}

/-- The Gram value only reads the entries in range. -/
theorem gramValue_congr {Q' : ℕ → ℕ → ℕ → ℝ} {r' : ℕ → ℕ → ℝ}
    (hQ : ∀ k < (blocks x).length, ∀ a < gsz x k, ∀ b < gsz x k, Q k a b = Q' k a b)
    (hr : ∀ j < x.1.1.eqs.length, ∀ b < (mr x j).length, r j b = r' j b) :
    gramValue x Q r = gramValue x Q' r' := by
  unfold gramValue
  congr 1
  · refine sum_congr rfl fun k hk => sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    rw [hQ k (mem_range.1 hk) a (mem_range.1 ha) b (mem_range.1 hb)]
  · refine sum_congr rfl fun j hj => sum_congr rfl fun b hb => ?_
    rw [hr j (mem_range.1 hj) b (mem_range.1 hb)]

variable (hP : x.1.1.Valid) (hL : BudgetOK x.1.1 x.2)
include hP hL

/-- **The equalities hold**: `Ẽ h_α = 0`, as the Gram value of the moments is the target. -/
theorem funcl_hEq
    (hB : ∀ k < (blocks x).length, ∀ a < gsz x k, ∀ b < gsz x k,
      Q k a b = ∑ c ∈ range (gsz x k), B k c a * B k c b)
    (hval : gramValue x Q r = (tgt x).toPoly x.1.1.numVars) {α : List ℕ} (hα : α ∈ alphas x) :
    funcl x r B ((hEq x α).toPoly (nVars x)) = 0 := by
  have hg : gramValue x (fun k a b => funcl x r B (zz x k a b))
      (fun j b => funcl x r B (wv x j b)) = gramValue x Q r :=
    gramValue_congr (fun k hk a ha b hb => by rw [funcl_zz hk ha hb, hB k hk a ha b hb])
      fun j hj b hb => funcl_wv hj hb
  rw [apply_hEq hP hL _ (funcl_one x r B) hα, hg, hval, sub_self]
  rfl

/-- The equalities are even in `z`: `h_α(-v) = h_α(v)` for a point `v` that is `0` at every
`w`. -/
theorem eval_neg_hEq {v : Fin (nVars x) → ℝ}
    (hv : ∀ j b (h : wOff x j + b < nVars x), v ⟨wOff x j + b, h⟩ = 0) {α : List ℕ}
    (hα : α ∈ alphas x) :
    eval (-v) ((hEq x α).toPoly (nVars x)) = eval v ((hEq x α).toPoly (nVars x)) := by
  have h₁ := apply_hEq hP hL (aeval v).toLinearMap (by simp) hα
  have h₂ := apply_hEq hP hL (aeval (-v)).toLinearMap (by simp) hα
  simp only [AlgHom.toLinearMap_apply, aeval_eq_eval] at h₁ h₂
  have hg : gramValue x (fun k a b => eval (-v) (zz x k a b)) (fun j b => eval (-v) (wv x j b)) =
      gramValue x (fun k a b => eval v (zz x k a b)) (fun j b => eval v (wv x j b)) :=
    gramValue_congr
      (fun k hk a ha b hb => by
        simp only [zz_eq hk ha hb, eval_mul, eval_X, Pi.neg_apply, neg_mul_neg])
      fun j hj b hb => by simp only [wv_eq hj hb, eval_X, Pi.neg_apply, hv, neg_zero]
  rw [h₁, h₂, hg]

/-- **The degree-`1` equalities**: if `deg h_α ≤ 1`, then `Ẽ(u h_α) = u(p) Ẽ h_α` for every `u` of
degree at most `1`, as `h_α(b_{k,c}) = h_α(0)`. -/
theorem funcl_mul_hEq {α : List ℕ} (hα : α ∈ alphas x) {u : MvPolynomial (Fin (nVars x)) ℝ}
    (hu : u.totalDegree ≤ 1) (hh : ((hEq x α).toPoly (nVars x)).totalDegree ≤ 1) :
    funcl x r B (u * (hEq x α).toPoly (nVars x)) =
      eval (ptW x r) u * funcl x r B ((hEq x α).toPoly (nVars x)) := by
  have hz : ∀ k ∈ range (blocks x).length, ∀ c, eval (ptZ x B k c) ((hEq x α).toPoly (nVars x)) =
      eval 0 ((hEq x α).toPoly (nVars x)) := fun k hk c => by
    have := eval_add_eval_neg hh (ptZ x B k c)
    rw [eval_neg_hEq hP hL (fun j b h => ptZ_wOff (mem_range.1 hk) h) hα] at this
    linarith
  have h₁ : ∑ k ∈ range (blocks x).length, ∑ c ∈ range (gsz x k),
      sym (ptZ x B k c) (u * (hEq x α).toPoly (nVars x)) = 0 :=
    sum_eq_zero fun k hk => sum_eq_zero fun c _ => by
      rw [sym_mul hu hh, hz k hk c, sub_self, mul_zero]
  have h₂ : ∑ k ∈ range (blocks x).length, ∑ c ∈ range (gsz x k),
      sym (ptZ x B k c) ((hEq x α).toPoly (nVars x)) = 0 :=
    sum_eq_zero fun k _ => sum_eq_zero fun c _ => sym_eq_zero hh _
  rw [funcl_apply, funcl_apply, eval_mul, h₁, h₂, add_zero, add_zero]

end Constraints

/-! ### Satisfaction -/

/-- The ball constraint `B - ∑ yᵢ²` has degree at least `2` when there is a variable. -/
theorem two_le_totalDegree_ball {N : ℕ} (hN : 0 < N) (b : ℝ) :
    2 ≤ (C b - ∑ i : Fin N, X i ^ 2 : MvPolynomial (Fin N) ℝ).totalDegree := by
  have hm : Finsupp.single (⟨0, hN⟩ : Fin N) 2 ∈
      (C b - ∑ i : Fin N, X i ^ 2 : MvPolynomial (Fin N) ℝ).support := by
    have h0 : (0 : Fin N →₀ ℕ) ≠ Finsupp.single ⟨0, hN⟩ 2 :=
      (Finsupp.single_ne_zero.2 two_ne_zero).symm
    rw [mem_support_iff, AddMonoidAlgebra.coeff_sub_apply, coeff_sum]
    simp [X_pow_eq_monomial, coeff_monomial, coeff_C, Finsupp.single_eq_single_iff, h0]
  simpa using le_totalDegree hm

/-- **The inequality**: in degree `2`, the products with one inequality `b` of degree at least
`2` have constant multipliers, so `Ẽ b ≥ 0` suffices. -/
theorem ineq_of_ball {σ : Type*} {E : PseudoExpectation σ 2} {b : MvPolynomial σ ℝ}
    (hb : 2 ≤ b.totalDegree) (hE : 0 ≤ E b) {S : Finset (MvPolynomial σ ℝ)} (hS : ∀ p ∈ S, p = b)
    {s : MvPolynomial σ ℝ} (hs : IsSumSq s) (hd : s.totalDegree + ∑ p ∈ S, p.totalDegree ≤ 2) :
    0 ≤ E (s * ∏ p ∈ S, p) := by
  rcases subset_singleton_iff.1 (fun p hp => mem_singleton.2 (hS p hp)) with rfl | rfl
  · rw [prod_empty, mul_one]
    exact E.nonneg_of_isSumSq hs (by simpa using hd)
  · rw [sum_singleton] at hd
    rw [prod_singleton]
    have hsC := totalDegree_eq_zero_iff_eq_C.1 (show s.totalDegree = 0 by omega)
    have hc : 0 ≤ s.coeff 0 := by
      have := E.nonneg_of_isSumSq hs (by omega)
      rwa [hsC, E.map_C] at this
    rw [hsC, E.map_C_mul]
    exact mul_nonneg hc hE

section Satisfies

variable {x : Input × ℕ} {Q : ℕ → ℕ → ℕ → ℝ} {r : ℕ → ℕ → ℝ} {B : ℕ → ℕ → ℕ → ℝ}

/-- **The ball constraint holds**: `Ẽ ‖y‖² = ∑_k tr Q_k + ‖r‖² ≤ B'`. -/
theorem pe_ballR_nonneg
    (hB : ∀ k < (blocks x).length, ∀ a < gsz x k, ∀ b < gsz x k,
      Q k a b = ∑ c ∈ range (gsz x k), B k c a * B k c b)
    (hbd : (∑ k ∈ range (blocks x).length, ∑ a ∈ range (gsz x k), Q k a a) +
      (∑ j ∈ range x.1.1.eqs.length, ∑ b ∈ range (mr x j).length, r j b ^ 2) ≤ (bigB x : ℝ)) :
    0 ≤ pe x r B ((ballR x).toPoly (nVars x)) := by
  rw [toPoly_ballR, map_sub, PseudoExpectation.map_C, pe_apply, funcl_sum_sq, sub_nonneg]
  refine Eq.trans_le ?_ hbd
  rw [add_comm]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [hB k (mem_range.1 hk) a (mem_range.1 ha) a (mem_range.1 ha)]
  simp only [pow_two]

/-- **The reduced problem is satisfied** by the pseudo-expectation `SoS.Solver.Prover.Lift.pe`. -/
theorem satisfies_pe (hP : x.1.1.Valid) (hL : BudgetOK x.1.1 x.2)
    (hB : ∀ k < (blocks x).length, ∀ a < gsz x k, ∀ b < gsz x k,
      Q k a b = ∑ c ∈ range (gsz x k), B k c a * B k c b)
    (hval : gramValue x Q r = (tgt x).toPoly x.1.1.numVars)
    (hbd : (∑ k ∈ range (blocks x).length, ∑ a ∈ range (gsz x k), Q k a a) +
      (∑ j ∈ range x.1.1.eqs.length, ∑ b ∈ range (mr x j).length, r j b ^ 2) ≤ (bigB x : ℝ)) :
    (pe x r B).Satisfies (reduced x).system := by
  refine ⟨fun S hS s hs hd => ?_, fun h hh u hd => ?_⟩
  · refine ineq_of_ball ?_ (pe_ballR_nonneg hB hbd) (fun p hp => ?_) hs hd
    · rw [toPoly_ballR]
      exact two_le_totalDegree_ball (nVars_pos hP hL) _
    · have hp' : p ∈ (reduced x).ineqList := hS hp
      rw [ineqList_reduced] at hp'
      exact List.mem_singleton.1 hp'
  · have hh' : h ∈ (reduced x).eqList := hh
    rw [eqList_reduced] at hh'
    obtain ⟨α, hα, rfl⟩ := List.mem_map.1 hh'
    have h0 : pe x r B ((hEq x α).toPoly (nVars x)) = 0 := by
      rw [pe_apply]
      exact funcl_hEq hP hL hB hval hα
    rcases Nat.eq_zero_or_pos u.totalDegree with hu | hu
    · rw [totalDegree_eq_zero_iff_eq_C.1 hu, PseudoExpectation.map_C_mul, h0, mul_zero]
    rcases Nat.eq_zero_or_pos ((hEq x α).toPoly (nVars x)).totalDegree with hh0 | hh0
    · have hc := totalDegree_eq_zero_iff_eq_C.1 hh0
      rw [hc, PseudoExpectation.map_C] at h0
      rw [hc, h0, map_zero, mul_zero, map_zero]
    · rw [pe_apply, funcl_mul_hEq hP hL hα (by omega) (by omega), ← pe_apply, h0, mul_zero]

end Satisfies

/-! ### The proof of the target, and the bound -/

section Bound

variable {x : Input × ℕ}

/-- **The target has a proof**: `g + ε - μ ∑_β x^(2β) ≥ 0`, with size `Z + 2ε`. -/
theorem derives_tgt (hP : x.1.1.Valid) (hL : BudgetOK x.1.1 x.2) (hε : 0 < x.1.2.2) {q : ℕ}
    (h : Derives x.1.1.system x.1.1.degree q x.1.2.1 x.1.1.linearPart) :
    Derives x.1.1.system x.1.1.degree (max q 1) ((x.1.2.1 : ℝ) + 2 * x.1.2.2)
      ((tgt x).toPoly x.1.1.numVars) := by
  rw [toPoly_tgt, add_sub_assoc]
  exact (h.mono_width (le_max_left q 1)).add
    ((derives_eps_sub_mu_sqSum hP hL hε).mono_width (le_max_right q 1))

/-- `(Z + 2ε + 1)² 2^(20 n⁴) ≤ 2^(64 n⁴)` for `0 ≤ Z, ε ≤ 2^n`. -/
theorem bound_aux {n : ℕ} (hn : 1 ≤ n) {Z ε : ℝ} (hZ0 : 0 ≤ Z) (hε0 : 0 ≤ ε) (hZ : Z ≤ 2 ^ n)
    (hε : ε ≤ 2 ^ n) : (Z + 2 * ε + 1) ^ 2 * 2 ^ (20 * n ^ 4) ≤ 2 ^ (64 * n ^ 4) := by
  have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hsum : Z + 2 * ε + 1 ≤ 2 ^ (n + 2) := by
    rw [pow_add]
    linarith
  have hexp : 2 * (n + 2) + 20 * n ^ 4 ≤ 64 * n ^ 4 := by
    have := Nat.le_self_pow (n := 4) (by norm_num) n
    have := Nat.one_le_pow 4 n hn
    omega
  calc (Z + 2 * ε + 1) ^ 2 * 2 ^ (20 * n ^ 4)
      ≤ (2 ^ (n + 2)) ^ 2 * 2 ^ (20 * n ^ 4) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hsum 2) (by positivity)
    _ = 2 ^ (2 * (n + 2) + 20 * n ^ 4) := by ring
    _ ≤ 2 ^ (64 * n ^ 4) := pow_le_pow_right₀ (by norm_num) hexp

/-- **The bound fits in the ball**: `(Z + 2ε + 1)² 2^(20 Zx⁴) ≤ B' = 2^(64 Zx⁴)`, as
`Z, ε ≤ 2^Zx`. -/
theorem bound_le_bigB (hε : 0 < x.1.2.2) (hZ : 0 ≤ (x.1.2.1 : ℝ)) :
    ((x.1.2.1 : ℝ) + 2 * x.1.2.2 + 1) ^ 2 * 2 ^ (20 * sizeZ x.1 x.2 ^ 4) ≤ (bigB x : ℝ) := by
  have h4 : 4 ≤ sizeZ x.1 x.2 := four_le_Zof (P := x.1.1) (η := x.1.2.1) (γ := x.1.2.2) (L := x.2)
  have hεn : (x.1.2.2 : ℝ) ≤ 2 ^ sizeZ x.1 x.2 := by
    refine (le_abs_self _).trans ((abs_le_two_pow_length _).trans (two_pow_le ?_))
    have := length_encInput x.1.1 x.1.2.1 x.1.2.2
    have e : sizeZ x.1 x.2 = (encInput (x.1.1, x.1.2.1, x.1.2.2)).length + x.2 + 4 := rfl
    omega
  rw [bigB]
  push_cast
  exact bound_aux (by omega) hZ (by exact_mod_cast hε.le)
    (η_le_Zof (P := x.1.1) (η := x.1.2.1) (γ := x.1.2.2) (L := x.2)) hεn

end Bound

/-! ### Gram factorizations -/

/-- A positive semidefinite matrix has a Gram factorization `Q a b = ∑_c B c a B c b`. -/
theorem exists_factor {n : ℕ} {Q : ℕ → ℕ → ℝ}
    (hQ : (Matrix.of fun a b : Fin n => Q a b).PosSemidef) :
    ∃ B : ℕ → ℕ → ℝ, ∀ a < n, ∀ b < n, Q a b = ∑ c ∈ range n, B c a * B c b := by
  obtain ⟨B, hB⟩ := exists_gram_of_nonneg (K := fun a b : Fin n => Q a b)
    (fun a b => (hQ.1.apply a b).symm.trans (star_trivial _)) fun v => by
      have h := hQ.dotProduct_mulVec_nonneg v
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, mul_sum] at h
      exact h.trans_eq (sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring)
  refine ⟨fun c a => if hc : c < n then if ha : a < n then B ⟨c, hc⟩ ⟨a, ha⟩ else 0 else 0,
    fun a ha b hb => ?_⟩
  rw [hB ⟨a, ha⟩ ⟨b, hb⟩, ← Fin.sum_univ_eq_sum_range]
  simp [ha, hb]

/-- Gram factorizations of positive semidefinite matrices `Q k`, `k < K`. -/
theorem exists_factors {K : ℕ} {n : ℕ → ℕ} {Q : ℕ → ℕ → ℕ → ℝ}
    (hQ : ∀ k < K, (Matrix.of fun a b : Fin (n k) => Q k a b).PosSemidef) :
    ∃ B : ℕ → ℕ → ℕ → ℝ, ∀ k < K, ∀ a < n k, ∀ b < n k,
      Q k a b = ∑ c ∈ range (n k), B k c a * B k c b := by
  have h : ∀ k, ∃ Bk : ℕ → ℕ → ℝ, k < K → ∀ a < n k, ∀ b < n k,
      Q k a b = ∑ c ∈ range (n k), Bk c a * Bk c b := fun k => by
    by_cases hk : k < K
    · obtain ⟨Bk, hBk⟩ := exists_factor (hQ k hk)
      exact ⟨Bk, fun _ => hBk⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose B hB using h
  exact ⟨B, hB⟩

end Lift

variable {x : Input × ℕ}

/-- **A proof of size `Z` gives a competitor**: if the system of a valid problem proves `g ≥ 0` in
degree `ℓ` with size `Z`, a degree-`2` pseudo-expectation satisfies the reduced problem. -/
theorem exists_satisfies_reduced (hP : x.1.1.Valid) (hL : BudgetOK x.1.1 x.2)
    (hε : 0 < x.1.2.2) {q : ℕ} (h : Derives x.1.1.system x.1.1.degree q x.1.2.1 x.1.1.linearPart) :
    ∃ E : PseudoExpectation (Fin (reduced x).numVars) (reduced x).degree,
      E.Satisfies (reduced x).system := by
  obtain ⟨Q, r, hQ, hval, hbd⟩ := exists_gramData hP hL (Lift.derives_tgt hP hL hε h)
  obtain ⟨B, hB⟩ := Lift.exists_factors hQ
  exact ⟨Lift.pe x r B, Lift.satisfies_pe hP hL hB hval
    (hbd.trans (Lift.bound_le_bigB hε h.size_nonneg))⟩

end SoS.Solver.Prover
