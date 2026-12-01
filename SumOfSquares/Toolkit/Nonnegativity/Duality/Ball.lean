module

public import SumOfSquares.Toolkit.Inequalities.Ball
public import SumOfSquares.Soundness
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Duality under a ball constraint

Let `A` be a system in finitely many variables `x` that proves `‖x‖² ≤ M` in degree `2`, for some
`M`, such as a system containing `M - ‖x‖² ≥ 0`, `{xᵢ² = xᵢ}ᵢ`, `{xᵢ² = 1}ᵢ`, or `‖x‖² = 1`. Let
`t ∈ ℕ`, and let every set `S` of inequality constraints with `∑_{p ∈ S} deg p ≤ 2t` have
`|S| ≤ q`.

* **Duality under a ball constraint**
  (`SoS.Derives.add_C_of_forall_nonneg_pseudoExpectation`): if `Ẽ g ≥ 0` for every degree-`2t`
  pseudo-expectation `Ẽ` satisfying `A`, and `deg g ≤ 2t`, then `A ⊢ g + ε ≥ 0` for every
  `ε > 0`, in degree `2t`, with at most `q` hypotheses in each term of the proof, of some size.
* **Refutations** (`SoS.Derives.neg_one_of_forall_not_satisfies`): if no degree-`2t`
  pseudo-expectation satisfies `A`, then `A ⊢ -1 ≥ 0` in degree `2t`, with at most `q` hypotheses
  in each term of the proof. With soundness (`SoS.Derives.not_satisfies`), exactly one of the two
  holds.
* **No duality gap** (`SoS.Derives.exists_forall_le_pseudoExpectation`): if some degree-`2t`
  pseudo-expectation satisfies `A`, then one of them, `E₀`, minimizes `Ẽ g`, and
  `A ⊢ g - E₀ g + ε ≥ 0` for every `ε > 0`. With soundness, the supremum of the `c` with
  `A ⊢ g ≥ c` in degree `2t` is the minimum of `Ẽ g`.

The `ε` cannot be dropped, and the proof of `‖x‖² ≤ M` needs degree `2` (see the Tightness
appendix). [BS14, Theorem 2.7] states the refutation case for systems of equalities with a
combination of the equalities equal to `‖x‖² + s - M` for a sum of squares `s`.

**Proof.** The constant `1` is an interior point of the cone of the polynomials with a proof from
`A` in degree `2t`: with `K = max(1, M)^t`, `A ⊢ K ‖e‖₁ + e ≥ 0` for every `e` of degree at most
`2t`. For a monomial `c xᵐ`, the Bombieri bound for forms
(`SoS.Derives.two_mul_le_bombieriNorm_mul`) gives `2 c xᵐ ≥ -[c xᵐ] (‖x‖^{2a} + ‖x‖^{2b})` with
`a + b = |m|`, and `A ⊢ ‖x‖^{2j} ≤ M^j` in degree `2j`. In the coefficient space of the
polynomials of degree at most `2t`, if `g` is not in the closure of the cone, a separating
functional `Λ` is nonnegative on the cone and negative at `g`. Then `Λ 1 > 0`, as
`Λ (K ‖g‖₁ + g) ≥ 0`, and `Λ / Λ 1` is a pseudo-expectation satisfying `A` with `Ẽ g < 0`. So `g`
is in the closure, and `g + ε` in the cone: `g - p` is small in `‖·‖₁` for some `p` in the cone.
The moment vectors of the degree-`2t` pseudo-expectations satisfying `A` form a closed set, cut out
by the conditions of the cone, and a bounded one, as `|Ẽ xᵐ| ≤ K`; so `Ẽ g` attains its minimum.

## References

* [B. Barak and D. Steurer, *Sum-of-squares proofs and the quest toward optimal algorithms*][BS14]
* [B. Barak and D. Steurer, *Proofs, beliefs, and algorithms through the lens of
  sum-of-squares*][BS16]
* [N. Fleming, P. Kothari, and T. Pitassi, *Semialgebraic proofs and efficient algorithm
  design*][FKP19]
* [C. Josz and D. Henrion, *Strong duality in Lasserre's hierarchy for polynomial
  optimization*][JH16]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

variable {σ : Type*}

namespace Duality.Ball

variable {A : System σ} {d q : ℕ}

/-- `p` has a proof from `A` in degree `d`, with at most `q` hypotheses in each term of the
proof. -/
private def Provable (A : System σ) (d q : ℕ) (p : MvPolynomial σ ℝ) : Prop :=
  ∃ Z, Derives A d q Z p

private theorem Provable.add {p p' : MvPolynomial σ ℝ} (h : Provable A d q p)
    (h' : Provable A d q p') : Provable A d q (p + p') :=
  let ⟨_, h⟩ := h
  let ⟨_, h'⟩ := h'
  ⟨_, h.add h'⟩

private theorem Provable.C_mul {c : ℝ} (hc : 0 ≤ c) {p : MvPolynomial σ ℝ}
    (h : Provable A d q p) : Provable A d q (C c * p) :=
  let ⟨_, h⟩ := h
  ⟨_, h.C_mul hc⟩

private theorem Provable.totalDegree_le {p : MvPolynomial σ ℝ} (h : Provable A d q p) :
    p.totalDegree ≤ d :=
  let ⟨_, h⟩ := h
  h.totalDegree_le

private theorem provable_C {c : ℝ} (hc : 0 ≤ c) : Provable A d q (C c) :=
  ⟨_, Derives.of_isSumSq A (isSumSq_C hc) (by simp) le_rfl⟩

/-- Every term of a proof of degree `k ≤ d` has `∑_{p ∈ S} deg p ≤ d`, so at most `q` hypotheses
if every such `S` has `|S| ≤ q`. -/
private theorem width_le {k q' : ℕ} {Z : ℝ} {g : MvPolynomial σ ℝ}
    (hq : ∀ S : Finset (MvPolynomial σ ℝ), (S : Set (MvPolynomial σ ℝ)) ⊆ A.ineq →
      ∑ p ∈ S, p.totalDegree ≤ d → S.card ≤ q)
    (hk : k ≤ d) (h : Derives A k q' Z g) : Derives A k q Z g := by
  obtain ⟨c, hc, hdeg, -, hs⟩ := h
  exact ⟨c, hc, hdeg, fun t ht ↦ hq t.1 (c.subset_ineq t ht)
    ((Nat.le_add_right _ _).trans ((Nat.add_comm _ _).le.trans ((hdeg.1 t ht).trans hk))), hs⟩

/-- `1` is an interior point of the cone of the polynomials with a proof from `A` in degree `d`:
`A ⊢ K ‖e‖₁ + e ≥ 0` for every `e` of degree at most `d`. -/
private def IsInterior (A : System σ) (d q : ℕ) : Prop :=
  ∃ K, 0 ≤ K ∧ ∀ e : MvPolynomial σ ℝ, e.totalDegree ≤ d → Provable A d q (C (K * coeffNorm1 e) + e)

/-! ### The interior -/

section Interior

variable [Fintype σ] {t q₀ : ℕ} {M Z₀ : ℝ}
  (hq : ∀ S : Finset (MvPolynomial σ ℝ), (S : Set (MvPolynomial σ ℝ)) ⊆ A.ineq →
    ∑ p ∈ S, p.totalDegree ≤ 2 * t → S.card ≤ q)
  (hball : Derives A 2 q₀ Z₀ (C M - ∑ i, X i ^ 2))
include hq hball

/-- `A ⊢ ‖x‖^{2j} ≤ M^j` in degree `2j`, for `j ≤ t` and `M ≥ 0`. -/
private theorem pow_le (hM : 0 ≤ M) :
    ∀ j ≤ t, Provable A (2 * j) q (C (M ^ j) - (∑ i, X i ^ 2) ^ j) := by
  intro j
  induction j with
  | zero => exact fun _ ↦ ⟨0, by simpa using Derives.zero A 0 q le_rfl⟩
  | succ j ih =>
    intro hj
    obtain ⟨Z, h⟩ := ih (by omega)
    have hb := (width_le hq (by omega) hball).C_mul (pow_nonneg hM j)
    have h' := h.mul_left (IsSumSq.sum_sq univ fun i ↦ (X i : MvPolynomial σ ℝ))
    refine ⟨_, ((hb.mono_degree (by omega)).add (h'.mono_degree ?_)).congr ?_⟩
    · exact (Nat.add_le_add_right totalDegree_sum_X_sq_le _).trans (by omega)
    · simp only [map_pow]
      ring

/-- `A ⊢ M^t |c| + c xᵐ ≥ 0` in degree `2t`, for `|m| ≤ 2t` and `M ≥ 1`. -/
private theorem monomial_bound (hM : 1 ≤ M) {m : σ →₀ ℕ} (hm : m.degree ≤ 2 * t) (c : ℝ) :
    Provable A (2 * t) q (C (M ^ t * |c|) + monomial m c) := by
  set a := m.degree / 2
  set b := m.degree - a
  have ha : a ≤ t := by omega
  have hb : b ≤ t := by omega
  have hp : (-monomial m (c / 2) : MvPolynomial σ ℝ).IsHomogeneous (a + b) :=
    (isHomogeneous_monomial _ (by omega)).neg
  set β := bombieriNorm (-monomial m (c / 2) : MvPolynomial σ ℝ)
  have hβ0 : 0 ≤ β := bombieriNorm_nonneg _
  have hβ : β ≤ |c| / 2 := (bombieriNorm_le_coeffNorm1 _).trans_eq (by
    rw [coeffNorm1_neg, coeffNorm1_monomial, abs_div, abs_two])
  have h₀ := (Derives.two_mul_le_bombieriNorm_mul hp).of_subset (System.empty_subset (A := A))
  obtain ⟨_, hA⟩ := pow_le hq hball (zero_le_one.trans hM) a ha
  obtain ⟨_, hB⟩ := pow_le hq hball (zero_le_one.trans hM) b hb
  have hr : 0 ≤ M ^ t * |c| - β * (M ^ a + M ^ b) := by
    have := mul_le_mul hβ (add_le_add (pow_le_pow_right₀ hM ha) (pow_le_pow_right₀ hM hb))
      (by positivity) (by positivity)
    linarith
  have e : (C 2 : MvPolynomial σ ℝ) * monomial m (c / 2) = monomial m c := by
    rw [C_mul_monomial]
    congr 1
    ring
  refine ⟨_, ((((hA.C_mul hβ0).mono_degree (by omega)).add
    ((hB.C_mul hβ0).mono_degree (by omega))).add
    ((h₀.mono_width (Nat.zero_le q)).mono_degree (by omega))).add
    (Derives.of_isSumSq A (isSumSq_C hr) ((totalDegree_C _).le.trans (Nat.zero_le _)) le_rfl)
    |>.congr ?_⟩
  simp only [map_sub, map_mul, map_add, map_pow]
  linear_combination e

/-- **The interior**: `A ⊢ M^t ‖e‖₁ + e ≥ 0` in degree `2t`, for `deg e ≤ 2t` and `M ≥ 1`. -/
private theorem interior (hM : 1 ≤ M) {e : MvPolynomial σ ℝ} (he : e.totalDegree ≤ 2 * t) :
    Provable A (2 * t) q (C (M ^ t * coeffNorm1 e) + e) := by
  have h := Finset.sum_induction (fun m ↦ C (M ^ t * |e.coeff m|) + monomial m (e.coeff m))
    (Provable A (2 * t) q) (fun _ _ ↦ Provable.add) (by simpa using provable_C le_rfl)
    fun m hm ↦ monomial_bound hq hball hM ((le_totalDegree hm).trans he) _
  rwa [sum_add_distrib, ← map_sum, ← mul_sum, ← e.as_sum] at h

/-- Under a ball constraint, `1` is an interior point. -/
private theorem isInterior : IsInterior A (2 * t) q := by
  have hM : 0 ≤ max 1 M - M := sub_nonneg.2 (le_max_right 1 M)
  have hball' : Derives A 2 q₀ _ (C (max 1 M) - ∑ i, X i ^ 2) :=
    (hball.add (Derives.of_isSumSq A (isSumSq_C hM) ((totalDegree_C _).le.trans (by norm_num))
      le_rfl)).congr (by
      rw [map_sub]
      ring)
  exact ⟨max 1 M ^ t, by positivity, fun e he ↦ interior hq hball' (le_max_left 1 M) he⟩

end Interior

/-! ### Functionals that are nonnegative on proofs -/

/-- A linear functional that is nonnegative on the proofs from `A` in degree `d` and positive at
`1`, normalized, is a degree-`d` pseudo-expectation satisfying `A`. -/
private theorem exists_pseudoExpectation
    (hq : ∀ S : Finset (MvPolynomial σ ℝ), (S : Set (MvPolynomial σ ℝ)) ⊆ A.ineq →
      ∑ p ∈ S, p.totalDegree ≤ d → S.card ≤ q)
    {Λ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hΛ : ∀ p, Provable A d q p → 0 ≤ Λ p) (h1 : 0 < Λ 1) :
    ∃ E : PseudoExpectation σ d, E.Satisfies A ∧ ∀ p, E p = Λ p / Λ 1 := by
  have hinv := inv_nonneg.2 h1.le
  refine ⟨⟨(Λ 1)⁻¹ • Λ, by simp [h1.ne'], fun f hf ↦ mul_nonneg hinv (hΛ _ ⟨_,
      Derives.of_isSumSq A (.mul_self f) ((totalDegree_mul f f).trans (by omega)) le_rfl⟩)⟩,
    ⟨fun S hS s hs hd ↦ mul_nonneg hinv (hΛ _ ⟨_, Derives.mul_prod hS hs hd (hq S hS (by omega))⟩),
      fun h hh r hd ↦ ?_⟩, fun p ↦ ?_⟩
  · have h₁ := hΛ _ ⟨_, Derives.ideal (q := q) hh r hd⟩
    have h₂ := hΛ _ ⟨_, Derives.ideal (q := q) hh (-r) (by rwa [totalDegree_neg])⟩
    rw [neg_mul, map_neg] at h₂
    change (Λ 1)⁻¹ * Λ (r * h) = 0
    rw [le_antisymm (neg_nonneg.1 h₂) h₁, mul_zero]
  · change (Λ 1)⁻¹ * Λ p = Λ p / Λ 1
    rw [inv_mul_eq_div]

variable [Finite σ]

/-! ### The closure of the cone -/

/-- The coefficient vectors of the polynomials with a proof from `A` in degree `d`. -/
private noncomputable def cone (A : System σ) (d q : ℕ) : Set (monomialsLE σ d → ℝ) :=
  coeffsLE d '' {p | Provable A d q p}

private theorem convex_cone : Convex ℝ (cone A d q) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ a b ha hb -
  exact ⟨C a * p + C b * p', (hp.C_mul ha).add (hp'.C_mul hb), by
    rw [map_add, C_mul', C_mul', map_smul, map_smul]⟩

/-- If every degree-`d` pseudo-expectation satisfying `A` is nonnegative at `g`, then `g` is in
the closure of the cone. -/
private theorem mem_closure
    (hq : ∀ S : Finset (MvPolynomial σ ℝ), (S : Set (MvPolynomial σ ℝ)) ⊆ A.ineq →
      ∑ p ∈ S, p.totalDegree ≤ d → S.card ≤ q)
    (hint : IsInterior A d q) {g : MvPolynomial σ ℝ} (hg : g.totalDegree ≤ d)
    (h : ∀ E : PseudoExpectation σ d, E.Satisfies A → 0 ≤ E g) :
    coeffsLE d g ∈ closure (cone A d q) := by
  by_contra hgC
  obtain ⟨f, u, hfg, hf⟩ :=
    geometric_hahn_banach_point_closed convex_cone.closure isClosed_closure hgC
  set Λ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ := f.toLinearMap ∘ₗ coeffsLE d
  have hΛc : ∀ (c : ℝ) (p : MvPolynomial σ ℝ), f (coeffsLE d (C c * p)) = c * Λ p := fun c p ↦ by
    simp [Λ, C_mul']
  have hu : u < 0 := by
    have := hf _ (subset_closure ⟨0, by simpa using provable_C (A := A) (d := d) (q := q) le_rfl,
      map_zero _⟩)
    simpa using this
  have hΛ : ∀ p, Provable A d q p → 0 ≤ Λ p := fun p hp ↦ by
    by_contra! hneg
    have := hf _ (subset_closure ⟨_, hp.C_mul (div_nonneg_of_nonpos hu.le hneg.le), rfl⟩)
    rw [hΛc, div_mul_cancel₀ _ hneg.ne] at this
    exact lt_irrefl _ this
  have hΛg : Λ g < 0 := hfg.trans hu
  have hΛC : ∀ c : ℝ, Λ (C c) = c * Λ 1 := fun c ↦ by
    rw [← mul_one (C c), C_mul', map_smul, smul_eq_mul]
  obtain ⟨K, -, hK⟩ := hint
  have h1 : 0 < Λ 1 := by
    refine (hΛ 1 (by simpa using provable_C (A := A) (d := d) (q := q) zero_le_one)).lt_of_ne
      fun h1 ↦ ?_
    have := hΛ _ (hK g hg)
    rw [map_add, hΛC, ← h1, mul_zero, zero_add] at this
    exact hΛg.not_ge this
  obtain ⟨E, hE, hEp⟩ := exists_pseudoExpectation hq hΛ h1
  have := h E hE
  rw [hEp] at this
  exact (div_neg_of_neg_of_pos hΛg h1).not_ge this

/-- A polynomial `g` of degree at most `d` in the closure of the cone has `g + ε` in the cone. -/
private theorem provable_add_C (hint : IsInterior A d q) {g : MvPolynomial σ ℝ}
    (hg : g.totalDegree ≤ d) (hgC : coeffsLE d g ∈ closure (cone A d q)) {ε : ℝ} (hε : 0 < ε) :
    Provable A d q (g + C ε) := by
  obtain ⟨K, hK0, hK⟩ := hint
  set N : ℝ := ((monomialsLE σ d).card : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  set δ := ε / ((K + 1) * (N + 1))
  obtain ⟨_, ⟨p, hp, rfl⟩, hdist⟩ := Metric.mem_closure_iff.1 hgC δ (by positivity)
  have he : (g - p).totalDegree ≤ d := (totalDegree_sub _ _).trans (max_le hg hp.totalDegree_le)
  have hnorm : coeffNorm1 (g - p) ≤ N * δ := by
    rw [coeffNorm1_eq_of_support_subset (support_subset_monomialsLE he)]
    refine (sum_le_card_nsmul _ _ δ fun m hm ↦ ?_).trans_eq (nsmul_eq_mul _ _)
    have := norm_le_pi_norm (coeffsLE d g - coeffsLE d p) ⟨m, hm⟩
    rw [← dist_eq_norm] at this
    simpa using this.trans hdist.le
  have hsmall : K * coeffNorm1 (g - p) ≤ ε := by
    have hKN : K * N ≤ (K + 1) * (N + 1) := by nlinarith
    calc K * coeffNorm1 (g - p) ≤ K * (N * δ) := mul_le_mul_of_nonneg_left hnorm hK0
      _ = ε * (K * N / ((K + 1) * (N + 1))) := by
          simp only [δ]
          field_simp
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 hKN) hε.le
      _ = ε := mul_one ε
  have := (hp.add (hK _ he)).add (provable_C (A := A) (d := d) (q := q) (sub_nonneg.2 hsmall))
  convert this using 1
  rw [map_sub]
  ring

/-! ### Moment vectors -/

/-- The moments `Λ (xᵐ)`, `|m| ≤ d`, of a linear functional. -/
private noncomputable def moments (d : ℕ) (Λ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) : monomialsLE σ d → ℝ :=
  fun m ↦ Λ (monomial (m : σ →₀ ℕ) 1)

/-- The linear functional with the moments `y` of degree at most `d`, and `0` above. -/
private noncomputable def ofMoments (y : monomialsLE σ d → ℝ) : MvPolynomial σ ℝ →ₗ[ℝ] ℝ where
  toFun p := ∑ m, y m * coeffsLE d p m
  map_add' p p' := by simp [mul_add, sum_add_distrib]
  map_smul' c p := by simp [mul_sum, mul_left_comm]

private theorem ofMoments_apply (y : monomialsLE σ d → ℝ) (p : MvPolynomial σ ℝ) :
    ofMoments y p = ∑ m, y m * coeffsLE d p m :=
  rfl

private theorem ofMoments_moments (Λ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) {p : MvPolynomial σ ℝ}
    (hp : p.totalDegree ≤ d) : ofMoments (moments d Λ) p = Λ p :=
  sum_apply_monomial_mul_coeffsLE Λ hp

private theorem ofMoments_monomial (y : monomialsLE σ d → ℝ) (m : monomialsLE σ d) :
    ofMoments y (monomial (m : σ →₀ ℕ) 1) = y m := by
  classical
  rw [ofMoments_apply, Fintype.sum_eq_single m fun m' hm' ↦ ?_]
  · simp
  · have : (m : σ →₀ ℕ) ≠ m' := fun h ↦ hm' (Subtype.ext h.symm)
    simp [coeff_monomial, this]

private theorem continuous_ofMoments (p : MvPolynomial σ ℝ) :
    Continuous fun y : monomialsLE σ d → ℝ ↦ ofMoments y p := by
  simp only [ofMoments_apply]
  fun_prop

/-- The moment vectors of the degree-`d` pseudo-expectations satisfying `A`: by soundness and
`SoS.Duality.Ball.exists_pseudoExpectation`, the `y` with `Λ_y 1 = 1` that are nonnegative on the
proofs from `A` in degree `d`. -/
private def momentSet (A : System σ) (d q : ℕ) : Set (monomialsLE σ d → ℝ) :=
  {y | ofMoments y 1 = 1} ∩ ⋂ p ∈ {p | Provable A d q p}, {y | 0 ≤ ofMoments y p}

private theorem moments_mem {E : PseudoExpectation σ d} (hE : E.Satisfies A) :
    moments d E.toLinearMap ∈ momentSet A d q := by
  refine ⟨?_, Set.mem_iInter₂.2 fun p hp ↦ ?_⟩
  · simp [ofMoments_moments _ (show (1 : MvPolynomial σ ℝ).totalDegree ≤ d by simp)]
  · obtain ⟨Z, h⟩ := hp
    rw [Set.mem_ofPred_eq, ofMoments_moments _ h.totalDegree_le]
    exact h.apply_nonneg hE le_rfl

private theorem isCompact_momentSet (hint : IsInterior A d q) :
    IsCompact (momentSet A d q) := by
  refine Metric.isCompact_of_isClosed_isBounded
    ((isClosed_eq (continuous_ofMoments 1) continuous_const).inter
      (isClosed_biInter fun p _ ↦ isClosed_le continuous_const (continuous_ofMoments p))) ?_
  obtain ⟨K, hK0, hK⟩ := hint
  refine isBounded_iff_forall_norm_le.2 ⟨K, fun y hy ↦ (pi_norm_le_iff_of_nonneg hK0).2 fun m ↦ ?_⟩
  have hdeg : (monomial (m : σ →₀ ℕ) (1 : ℝ)).totalDegree ≤ d := by
    rw [totalDegree_monomial _ one_ne_zero]
    exact mem_monomialsLE.1 m.property
  have h1 : ofMoments y 1 = 1 := hy.1
  have hnn := Set.mem_iInter₂.1 hy.2
  have hC : ∀ c : ℝ, ofMoments y (C c) = c := fun c ↦ by
    rw [← mul_one (C c), C_mul', map_smul, h1, smul_eq_mul, mul_one]
  have h₁ := hnn _ (hK _ hdeg)
  have h₂ := hnn _ (hK (-monomial (m : σ →₀ ℕ) 1) (by rwa [totalDegree_neg]))
  simp only [Set.mem_ofPred_eq, map_add, map_neg, hC, ofMoments_monomial, coeffNorm1_neg,
    coeffNorm1_monomial, abs_one, mul_one] at h₁ h₂
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- If some degree-`d` pseudo-expectation satisfies `A`, one of them minimizes `Ẽ g`. -/
private theorem exists_min
    (hq : ∀ S : Finset (MvPolynomial σ ℝ), (S : Set (MvPolynomial σ ℝ)) ⊆ A.ineq →
      ∑ p ∈ S, p.totalDegree ≤ d → S.card ≤ q)
    (hint : IsInterior A d q) {g : MvPolynomial σ ℝ} (hg : g.totalDegree ≤ d)
    (hE : ∃ E : PseudoExpectation σ d, E.Satisfies A) :
    ∃ E₀ : PseudoExpectation σ d, E₀.Satisfies A ∧
      ∀ E : PseudoExpectation σ d, E.Satisfies A → E₀ g ≤ E g := by
  obtain ⟨E₁, hE₁⟩ := hE
  obtain ⟨y, hy, hmin⟩ := (isCompact_momentSet hint).exists_isMinOn
    ⟨_, moments_mem (q := q) hE₁⟩ (continuous_ofMoments g).continuousOn
  have h1 : ofMoments y 1 = 1 := hy.1
  obtain ⟨E₀, hE₀, hE₀p⟩ := exists_pseudoExpectation hq (Λ := ofMoments y)
    (fun p hp ↦ Set.mem_iInter₂.1 hy.2 p hp) (by rw [h1]; exact one_pos)
  refine ⟨E₀, hE₀, fun E hE ↦ ?_⟩
  have : ofMoments y g ≤ ofMoments (moments d E.toLinearMap) g := hmin (moments_mem (q := q) hE)
  rw [ofMoments_moments _ hg, PseudoExpectation.coe_toLinearMap] at this
  rwa [hE₀p, h1, div_one]

end Duality.Ball

namespace Derives

open Duality.Ball

variable [Fintype σ] {A : System σ} {t q q₀ : ℕ} {M Z₀ : ℝ} {g : MvPolynomial σ ℝ}

/-- **Duality under a ball constraint**: let `A` prove `‖x‖² ≤ M` in degree `2`, and let every set
`S` of inequality constraints with `∑_{p ∈ S} deg p ≤ 2t` have `|S| ≤ q`. If `deg g ≤ 2t` and
`Ẽ g ≥ 0` for every degree-`2t` pseudo-expectation `Ẽ` satisfying `A`, then `g ≥ -ε` from `A`
for every `ε > 0`, in degree `2t`, with at most `q` hypotheses in each term of the proof.

Extends [BS16, Lecture 5.2, Theorem 8 and after it] (systems that contain a constraint
`M - ‖x‖² ≥ 0`, in even degree): systems that prove `‖x‖² ≤ M` in degree `2`, such as the
hypercube and the sphere. [JH16, Theorem 1] (no duality gap, for systems with a real solution and a
constraint `M - ‖x‖² ≥ 0`) and [FKP19, Theorems 3.61, 3.62, and 3.70] (refutations and duality on
the hypercube, and duality under such a constraint) are the versions with at most one constraint in
each term, of the proofs and of the conditions on the pseudo-expectations; the supremum is a
maximum in [FKP19, Theorems 3.62 and 3.70], which it need not be (see the Tightness appendix). -/
theorem add_C_of_forall_nonneg_pseudoExpectation (hball : Derives A 2 q₀ Z₀ (C M - ∑ i, X i ^ 2))
    (hq : ∀ S : Finset (MvPolynomial σ ℝ), (S : Set (MvPolynomial σ ℝ)) ⊆ A.ineq →
      ∑ p ∈ S, p.totalDegree ≤ 2 * t → S.card ≤ q)
    (hg : g.totalDegree ≤ 2 * t)
    (h : ∀ E : PseudoExpectation σ (2 * t), E.Satisfies A → 0 ≤ E g) {ε : ℝ} (hε : 0 < ε) :
    ∃ Z, Derives A (2 * t) q Z (g + C ε) :=
  provable_add_C (isInterior hq hball) hg (mem_closure hq (isInterior hq hball) hg h) hε

/-- **Refutations under a ball constraint**: let `A` prove `‖x‖² ≤ M` in degree `2`, and let every
set `S` of inequality constraints with `∑_{p ∈ S} deg p ≤ 2t` have `|S| ≤ q`. If no degree-`2t`
pseudo-expectation satisfies `A`, then `-1 ≥ 0` from `A`, in degree `2t`, with at most `q`
hypotheses in each term of the proof.

Extends [BS16, Lecture 5.2, Theorem 8 and after it] (systems that contain a constraint
`M - ‖x‖² ≥ 0`, in even degree): systems that prove `‖x‖² ≤ M` in degree `2`, such as the
hypercube and the sphere. [JH16, Theorem 1] (no duality gap, for systems with a real solution and a
constraint `M - ‖x‖² ≥ 0`) and [FKP19, Theorems 3.61, 3.62, and 3.70] (refutations and duality on
the hypercube, and duality under such a constraint) are the versions with at most one constraint in
each term, of the proofs and of the conditions on the pseudo-expectations; the supremum is a
maximum in [FKP19, Theorems 3.62 and 3.70], which it need not be (see the Tightness appendix). -/
theorem neg_one_of_forall_not_satisfies (hball : Derives A 2 q₀ Z₀ (C M - ∑ i, X i ^ 2))
    (hq : ∀ S : Finset (MvPolynomial σ ℝ), (S : Set (MvPolynomial σ ℝ)) ⊆ A.ineq →
      ∑ p ∈ S, p.totalDegree ≤ 2 * t → S.card ≤ q)
    (h : ∀ E : PseudoExpectation σ (2 * t), ¬ E.Satisfies A) :
    ∃ Z, Derives A (2 * t) q Z (-1) := by
  obtain ⟨Z, hZ⟩ := add_C_of_forall_nonneg_pseudoExpectation hball hq (g := -1) (by simp)
    (fun E hE ↦ absurd hE (h E)) (ε := 1 / 2) (by norm_num)
  refine ⟨_, (hZ.C_mul (show (0 : ℝ) ≤ 2 by norm_num)).congr ?_⟩
  rw [show (-1 : MvPolynomial σ ℝ) = C (-1) by simp, ← map_add, ← map_mul]
  norm_num

/-- **No duality gap under a ball constraint**: let `A` prove `‖x‖² ≤ M` in degree `2`, and let
every set `S` of inequality constraints with `∑_{p ∈ S} deg p ≤ 2t` have `|S| ≤ q`. If some
degree-`2t` pseudo-expectation satisfies `A` and `deg g ≤ 2t`, then one of them, `E₀`, minimizes
`Ẽ g`, and `g ≥ E₀ g - ε` from `A` for every `ε > 0`, in degree `2t`, with at most `q`
hypotheses in each term of the proof. With soundness, the supremum of the `c` with `A ⊢ g ≥ c` in
degree `2t` is the minimum of `Ẽ g`.

Extends [BS16, Lecture 5.2, Theorem 8 and after it] (systems that contain a constraint
`M - ‖x‖² ≥ 0`, in even degree): systems that prove `‖x‖² ≤ M` in degree `2`, such as the
hypercube and the sphere. [JH16, Theorem 1] (no duality gap, for systems with a real solution and a
constraint `M - ‖x‖² ≥ 0`) and [FKP19, Theorems 3.61, 3.62, and 3.70] (refutations and duality on
the hypercube, and duality under such a constraint) are the versions with at most one constraint in
each term, of the proofs and of the conditions on the pseudo-expectations; the supremum is a
maximum in [FKP19, Theorems 3.62 and 3.70], which it need not be (see the Tightness appendix). -/
theorem exists_forall_le_pseudoExpectation (hball : Derives A 2 q₀ Z₀ (C M - ∑ i, X i ^ 2))
    (hq : ∀ S : Finset (MvPolynomial σ ℝ), (S : Set (MvPolynomial σ ℝ)) ⊆ A.ineq →
      ∑ p ∈ S, p.totalDegree ≤ 2 * t → S.card ≤ q)
    (hg : g.totalDegree ≤ 2 * t) (hE : ∃ E : PseudoExpectation σ (2 * t), E.Satisfies A) :
    ∃ E₀ : PseudoExpectation σ (2 * t), E₀.Satisfies A ∧
      (∀ E : PseudoExpectation σ (2 * t), E.Satisfies A → E₀ g ≤ E g) ∧
      ∀ ε > 0, ∃ Z, Derives A (2 * t) q Z (g - C (E₀ g) + C ε) := by
  obtain ⟨E₀, hE₀, hmin⟩ := exists_min hq (isInterior hq hball) hg hE
  refine ⟨E₀, hE₀, hmin, fun ε hε ↦ add_C_of_forall_nonneg_pseudoExpectation hball hq
    ((totalDegree_sub _ _).trans (max_le hg (by simp))) (fun E hE ↦ ?_) hε⟩
  rw [map_sub, PseudoExpectation.map_C, sub_nonneg]
  exact hmin E hE

end Derives

end SoS
