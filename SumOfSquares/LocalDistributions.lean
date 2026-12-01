module

public import SumOfSquares.CubeReduction
public import SumOfSquares.Soundness
public import SumOfSquares.Facts

/-!
# Local distributions and conditioning on the hypercube

A pseudo-expectation `Ẽ` of degree `ℓ` that satisfies the hypercube equalities `xᵢ² = 1`
(`SoS.cubeSystem ι`) agrees, on the polynomials of degree at most `ℓ` in the variables of a finite
set `S` with `2 |S| ≤ ℓ`, with an actual probability distribution on `{±1}^S`: its *local
distribution* on `S`. Local distributions on different sets agree on their common coordinates.
And `Ẽ` is the mixture of its conditionings on the sign vectors of `{±1}^S`, with the weights of
its local distribution.

A sign vector `σ ∈ {±1}^S` is given by the set `T = {i ∈ S : σᵢ = -1}`, and its point is
`σ_T = (if i ∈ T then -1 else 1)ᵢ`, a point of `{±1}^ι`.

* `SoS.cubeIndicator S T`: the indicator `1_T(x) = ∏_{i ∈ S} (1 + σᵢ xᵢ)/2` of `σ = σ_T`, a
  polynomial of degree at most `|S|` in the variables of `S` (`SoS.totalDegree_cubeIndicator_le`,
  `SoS.vars_cubeIndicator_subset`); on `{±1}^S` it is `1` at `σ_T` and `0` elsewhere
  (`SoS.eval_cubeIndicator`), and `∑_{T ⊆ S} 1_T = 1` (`SoS.sum_cubeIndicator`).
* `SoS.cubeReduce_eq_sum_C_eval_mul_cubeIndicator`: for a polynomial `f` in the variables of `S`,
  the reduction of `f` modulo `xᵢ² = 1` (`SoS.cubeReduce`, every exponent taken mod `2`) is
  `∑_{T ⊆ S} f(σ_T) 1_T`.
* `SoS.PseudoExpectation.apply_eq_sum_apply_cubeIndicator_mul_eval`:
  `Ẽ f = ∑_{T ⊆ S} Ẽ (1_T) f(σ_T)` for every polynomial `f` in the variables of `S` with
  `deg f ≤ ℓ`, for every finite `S`.
* The weights `Ẽ (1_T)` add up to `1` (`SoS.PseudoExpectation.sum_apply_cubeIndicator`), and they
  are nonnegative when `2 |S| ≤ ℓ` (`SoS.PseudoExpectation.apply_cubeIndicator_nonneg`).
* **Local distributions** (`SoS.PseudoExpectation.exists_local_distribution`): for `2 |S| ≤ ℓ`,
  a probability distribution `w` on `{±1}^S` with `Ẽ f = ∑_{T ⊆ S} w(T) f(σ_T)` for every
  polynomial `f` in the variables of `S` with `deg f ≤ ℓ`. The weights are unique,
  `w(T) = Ẽ (1_T)`, since `deg 1_T ≤ |S| ≤ ℓ`. For finitely many variables and `S` all of them,
  with `2 |S| ≤ ℓ`, `Ẽ` is the expectation of a distribution on `{±1}^S` on every polynomial of
  degree at most `ℓ`.
* **Consistency** (`SoS.PseudoExpectation.sum_filter_apply_cubeIndicator`): for `S' ⊆ S`, the
  weights on `S'` are the marginals of those on `S`, `∑_{T ⊆ S, S' ∩ T = T'} Ẽ (1_T) = Ẽ (1_{T'})`,
  for every pseudo-expectation, by the identity of polynomials
  `∑_{T ⊆ S, S' ∩ T = T'} 1_T = 1_{T'}` (`SoS.sum_filter_cubeIndicator`).
* **Zero factors on the hypercube**
  (`SoS.PseudoExpectation.apply_mul_eq_zero_of_apply_mul_self_eq_zero_of_cube`): `Ẽ (g²) = 0`
  with `2 deg g ≤ ℓ` gives `Ẽ (g q) = 0` for `deg q + deg g ≤ 2 ⌊ℓ/2⌋`, as
  `Ẽ ((g xᵢ)²) = Ẽ (g²)` below the top degree.
* **Conditioning** (`SoS.PseudoExpectation.condition S T`): the reweighting of `Ẽ` by `1_T²`, a
  pseudo-expectation of degree `ℓ - 2 |S|`, which is `f ↦ Ẽ (1_T f) / Ẽ (1_T)` when
  `Ẽ (1_T) ≠ 0` (`SoS.PseudoExpectation.condition_apply`), as `1_T² = 1_T` modulo `xᵢ² = 1`
  (`SoS.PseudoExpectation.apply_cubeIndicator_sq_mul`). If `Ẽ` satisfies a system `A` that
  contains `xᵢ² = 1`, the conditioning satisfies `A` and `xᵢ = σᵢ` for `i ∈ S`
  (`SoS.PseudoExpectation.Satisfies.condition`), as `1_T (xᵢ - σᵢ)` is a multiple of `xᵢ² - 1`
  for `i ∈ S`; and `∑_{T ⊆ S} Ẽ (1_T) Ẽ_T f = Ẽ f` for `deg f + 2 |S| ≤ ℓ`
  (`SoS.PseudoExpectation.sum_mul_condition`), as the zero weights drop out by the zero factors and
  `∑_{T ⊆ S} 1_T = 1`.

**Proof.** Modulo the equalities, `f` equals its reduction, every exponent taken mod `2`, up to a
derived equality of degree `deg f` (`SoS.DerivesEq.sub_cubeReduce`), so `Ẽ f = Ẽ (cubeReduce f)`
when `deg f ≤ ℓ`, by soundness. For `f` in the variables of `S`, the reduction is
`∑_{T ⊆ S} f(σ_T) 1_T`, by linearity from the identity of polynomials
`∑_{T ⊆ S} σ_T^m 1_T = ∏_{i ∈ S} ((1 + xᵢ)/2 + (-1)^{mᵢ} (1 - xᵢ)/2) = x^{m mod 2}` for `m`
supported in `S`. For `f = 1_T²`, of degree at most `2 |S| ≤ ℓ`, this gives
`Ẽ (1_T) = Ẽ (1_T²) ≥ 0`, as `1_T² = 1_T` on `{±1}^S`.

**The degree conditions are optimal** (not formalized).
* `deg f ≤ ℓ`: the values of `Ẽ` in degree `ℓ + 1` are free. For `i ∈ S`, `c ≠ 0`, and
  `2 |S| ≤ ℓ`, `Ẽ p = p(1, …, 1) + c · (the coefficient of xᵢ^{ℓ+1} in p)` is a pseudo-expectation
  of degree `ℓ` satisfying `xᵢ² = 1`, whose local distribution on `S` is the point mass at
  `(1, …, 1)`, but `Ẽ (xᵢ^{ℓ+1}) = 1 + c`.
* `2 |S| ≤ ℓ`: for `ℓ = 2 |S| - 1`, some weight `Ẽ (1_T)` can be negative, and then no
  distribution `w` works, since `deg 1_T = |S| ≤ ℓ` forces `w(T) = Ẽ (1_T)`. For `|S| = 1` and
  `ℓ = 1`, take `Ẽ xᵢ = 3`. For `S = {1, 2}` and `ℓ = 3`, take `Ẽ x₁ = Ẽ x₂ = Ẽ (x₁ x₂) = -1/2`,
  extended to all polynomials through the reduction modulo `xᵢ² = 1`: its moment matrix in degree
  `1`, the Gram matrix of three unit vectors at angles `2π/3`, is positive semidefinite, and
  `Ẽ (1_∅) = (1 - 3/2)/4 < 0`. In general, for `ι = S`, by duality on the cube (with no duality
  gap) some `Ẽ` of degree `2 |S| - 1` has `Ẽ (1_T) < 0` unless `1_T` is a sum of squares of
  polynomials `g` of degree at most `|S| - 1` modulo `xᵢ² = 1`; but every such `g` vanishes on
  `{±1}^S` off `σ_T`, so its multilinear reduction, of degree at most `|S| - 1`, is a multiple of
  `1_T`, of degree `|S|`, hence `0`, and then `1_T = 0` on `{±1}^S`, a contradiction.

## References

* [N. Fleming, P. Kothari, and T. Pitassi, *Semialgebraic proofs and efficient algorithm
  design*][FKP19]
* [M. Laurent, *A comparison of the Sherali–Adams, Lovász–Schrijver, and Lasserre relaxations for
  0–1 programming*][Lau03]
* [T. Rothvoss, *The Lasserre hierarchy in approximation algorithms*][Rot13]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

variable {ι : Type*}

/-- `2⁻¹ · 2 = 1` among the polynomials. -/
private theorem C_two_inv_mul_two : (C 2⁻¹ : MvPolynomial ι ℝ) * 2 = 1 := by
  rw [show (2 : MvPolynomial ι ℝ) = C 2 from (map_ofNat C 2).symm, ← C_mul,
    inv_mul_cancel₀ two_ne_zero, C_1]

section Indicator

variable [DecidableEq ι]

/-- The indicator `1_T(x) = ∏_{i ∈ S} (1 + σᵢ xᵢ)/2` of the sign vector `σ ∈ {±1}^S` with
`σᵢ = -1` for `i ∈ T` and `σᵢ = 1` for `i ∉ T`: on `{±1}^S` it is `1` at `σ` and `0` elsewhere
(`SoS.eval_cubeIndicator`). -/
noncomputable def cubeIndicator (S T : Finset ι) : MvPolynomial ι ℝ :=
  ∏ i ∈ S, C 2⁻¹ * (1 + C (if i ∈ T then -1 else 1) * X i)

/-- `1_T` has degree at most `|S|`. -/
theorem totalDegree_cubeIndicator_le (S T : Finset ι) :
    (cubeIndicator S T).totalDegree ≤ S.card := by
  have h : ∀ i ∈ S, (C 2⁻¹ * (1 + C (if i ∈ T then -1 else 1) * X i) :
      MvPolynomial ι ℝ).totalDegree ≤ 1 := fun i _ ↦
    (totalDegree_C_mul_le _ _).trans <| (totalDegree_add_le_of_le (m := 0) (by simp)
      ((totalDegree_C_mul_le _ _).trans (totalDegree_X i).le)).trans (by simp)
  simpa [cubeIndicator] using totalDegree_prod_le_of_le S h

/-- `1_T` is a polynomial in the variables of `S`. -/
theorem vars_cubeIndicator_subset (S T : Finset ι) : (cubeIndicator S T).vars ⊆ S := by
  refine (vars_prod _).trans fun j hj ↦ ?_
  obtain ⟨i, hi, hj⟩ := mem_biUnion.1 hj
  have h : (C 2⁻¹ * (1 + C (if i ∈ T then -1 else 1) * X i) : MvPolynomial ι ℝ).vars ⊆ {i} := by
    refine (vars_mul _ _).trans ?_
    rw [vars_C, empty_union]
    refine (vars_add_subset _ _).trans ?_
    rw [vars_one, empty_union]
    refine (vars_mul _ _).trans ?_
    rw [vars_C, empty_union, vars_X]
  rwa [mem_singleton.1 (h hj)]

/-- On `{±1}^S`, `1_T` is the indicator of the sign vector of `T`: at the point with
coordinates `-1` on `U` and `1` elsewhere, it is `1` if `S ∩ U = T` and `0` otherwise. -/
theorem eval_cubeIndicator {S T : Finset ι} (hT : T ⊆ S) (U : Finset ι) :
    eval (fun i ↦ if i ∈ U then -1 else 1) (cubeIndicator S T) = if S ∩ U = T then 1 else 0 := by
  simp only [cubeIndicator, map_prod, eval_mul, eval_C, eval_add, map_one, eval_X]
  split_ifs with h
  · refine prod_eq_one fun i hi ↦ ?_
    have hiff : i ∈ T ↔ i ∈ U := by rw [← h]; simp [hi]
    by_cases hU : i ∈ U <;> simp [hU, hiff] <;> norm_num
  · obtain ⟨i, hi⟩ := not_forall.1 (mt Finset.ext h)
    have hiS : i ∈ S := by
      by_cases hiT : i ∈ T
      · exact hT hiT
      · simp only [hiT, iff_false, not_not, mem_inter] at hi
        exact hi.1
    refine prod_eq_zero hiS ?_
    by_cases hU : i ∈ U <;> by_cases hiT : i ∈ T <;> simp_all

/-- Summing a product over `S` of a choice between `f i` and `g i` over the subsets `T ⊆ S` of the
indices where `f i` is chosen. -/
private theorem sum_powerset_prod_ite {R : Type*} [CommSemiring R] (S : Finset ι) (f g : ι → R) :
    ∑ T ∈ S.powerset, ∏ i ∈ S, (if i ∈ T then f i else g i) = ∏ i ∈ S, (f i + g i) := by
  rw [prod_add]
  refine sum_congr rfl fun T hT ↦ ?_
  rw [prod_ite, filter_mem_eq_inter, inter_eq_right.2 (mem_powerset.1 hT), filter_notMem_eq_sdiff]

/-- `∑_{T ⊆ S} σ_T^a 1_T = ∏_{i ∈ S} xᵢ^{aᵢ mod 2}` for the sign vectors `σ_T`. -/
private theorem sum_C_prod_pow_mul_cubeIndicator (S : Finset ι) (a : ι → ℕ) :
    ∑ T ∈ S.powerset, C (∏ i ∈ S, (if i ∈ T then (-1 : ℝ) else 1) ^ a i) * cubeIndicator S T =
      ∏ i ∈ S, X i ^ (a i % 2) := by
  have h : ∀ T : Finset ι,
      C (∏ i ∈ S, (if i ∈ T then (-1 : ℝ) else 1) ^ a i) * cubeIndicator S T =
        ∏ i ∈ S, (if i ∈ T then C ((-1) ^ a i) * (C 2⁻¹ * (1 - X i)) else C 2⁻¹ * (1 + X i)) := by
    intro T
    rw [cubeIndicator, map_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp [sub_eq_add_neg]
  rw [sum_congr rfl fun T _ ↦ h T, sum_powerset_prod_ite]
  refine prod_congr rfl fun i _ ↦ ?_
  rcases Nat.even_or_odd (a i) with he | ho
  · rw [he.neg_one_pow, Nat.even_iff.1 he, pow_zero, map_one]
    linear_combination (C_two_inv_mul_two : (C 2⁻¹ : MvPolynomial ι ℝ) * 2 = 1)
  · rw [ho.neg_one_pow, Nat.odd_iff.1 ho, pow_one, map_neg, map_one]
    linear_combination X i * (C_two_inv_mul_two : (C 2⁻¹ : MvPolynomial ι ℝ) * 2 = 1)

/-- `∑_{T ⊆ S} 1_T = 1`. -/
theorem sum_cubeIndicator (S : Finset ι) : ∑ T ∈ S.powerset, cubeIndicator S T = 1 := by
  simpa using sum_C_prod_pow_mul_cubeIndicator S 0

/-- The identity on a monomial `c x^m` in the variables of `S`:
`c x^{m mod 2} = ∑_{T ⊆ S} c σ_T^m 1_T`. -/
private theorem monomial_parityExp_eq_sum {S : Finset ι} {m : ι →₀ ℕ} (hm : m.support ⊆ S)
    (c : ℝ) : monomial (parityExp m) c = ∑ T ∈ S.powerset,
      C (eval (fun i ↦ if i ∈ T then -1 else 1) (monomial m c)) * cubeIndicator S T := by
  have hsub : (parityExp m).support ⊆ S := Finsupp.support_mapRange.trans hm
  have hprod : (monomial (parityExp m) c : MvPolynomial ι ℝ) = C c * ∏ i ∈ S, X i ^ (m i % 2) := by
    rw [monomial_eq, Finsupp.prod_of_support_subset _ hsub _ fun i _ ↦ pow_zero _]
    simp only [parityExp_apply]
  rw [hprod, ← sum_C_prod_pow_mul_cubeIndicator S m, mul_sum]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [eval_monomial, Finsupp.prod_of_support_subset m hm _ fun i _ ↦ pow_zero _, C_mul, mul_assoc]

/-- **The reduction on the variables of `S`**: for a polynomial `f` in the variables of `S`, the
reduction of `f` modulo `xᵢ² = 1` (every exponent taken mod `2`) is `∑_{T ⊆ S} f(σ_T) 1_T`. -/
theorem cubeReduce_eq_sum_C_eval_mul_cubeIndicator {S : Finset ι} {f : MvPolynomial ι ℝ}
    (hfS : f.vars ⊆ S) :
    cubeReduce f = ∑ T ∈ S.powerset,
      C (eval (fun i ↦ if i ∈ T then -1 else 1) f) * cubeIndicator S T := by
  calc cubeReduce f = ∑ m ∈ f.support, ∑ T ∈ S.powerset,
        C (eval (fun i ↦ if i ∈ T then -1 else 1) (monomial m (f.coeff m))) * cubeIndicator S T :=
        sum_congr rfl fun m hm ↦ monomial_parityExp_eq_sum
          (fun i hi ↦ hfS ((mem_vars_iff_mem_support i).2 ⟨m, hm, hi⟩)) _
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun T _ ↦ ?_
        rw [← sum_mul, ← map_sum, ← map_sum, ← f.as_sum]

/-- **Consistency of the indicators**: for `T' ⊆ S' ⊆ S`, the indicators on `S` of the sign
vectors that agree with `σ_{T'}` on `S'` add up to the indicator on `S'`,
`∑_{T ⊆ S, S' ∩ T = T'} 1_T = 1_{T'}`. -/
theorem sum_filter_cubeIndicator {S S' T' : Finset ι} (hS' : S' ⊆ S) (hT' : T' ⊆ S') :
    ∑ T ∈ S.powerset with S' ∩ T = T', cubeIndicator S T = cubeIndicator S' T' := by
  have key : ∀ {R : Finset ι}, S' ⊆ R → cubeReduce (cubeIndicator S' T') =
      ∑ T ∈ R.powerset with S' ∩ T = T', cubeIndicator R T := fun hR ↦ by
    rw [cubeReduce_eq_sum_C_eval_mul_cubeIndicator ((vars_cubeIndicator_subset S' T').trans hR),
      sum_filter]
    refine sum_congr rfl fun T _ ↦ ?_
    rw [eval_cubeIndicator hT']
    split_ifs <;> simp
  have h : S'.powerset.filter (fun T ↦ S' ∩ T = T') = {T'} := by
    ext T
    simp only [mem_filter, mem_powerset, mem_singleton]
    constructor
    · rintro ⟨hT, h⟩
      rwa [inter_eq_right.2 hT] at h
    · rintro rfl
      exact ⟨hT', inter_eq_right.2 hT'⟩
  rw [← key hS', key subset_rfl, h, sum_singleton]

end Indicator

namespace PseudoExpectation

variable {ℓ : ℕ} {E : PseudoExpectation ι ℓ} [DecidableEq ι]

/-- **The local distribution on `S`**: for every polynomial `f` in the variables of `S` with
`deg f ≤ ℓ`, `Ẽ f = ∑_{T ⊆ S} Ẽ (1_T) f(σ_T)`, for the sign vectors `σ_T` of `{±1}^S`.

Known; on `{0,1}ⁿ`, [Lau03, Lemma 2(ii) and the proof of Proposition 10] (a moment vector `y`
with `M_s(y) ⪰ 0`, restricted to the subsets of a set `W` with `|W| ≤ s`, is a nonnegative
combination of the moment vectors of the points of `{0,1}^W`) and [FKP19, Lemma 3.47] (for
pseudo-expectations of degree `2d` and sets of size at most `d`); here on `{±1}ⁿ`, for every
polynomial in the variables of `S` of degree at most `ℓ`, and for odd `ℓ`. -/
theorem apply_eq_sum_apply_cubeIndicator_mul_eval (hE : E.Satisfies (cubeSystem ι))
    {S : Finset ι} {f : MvPolynomial ι ℝ} (hfS : f.vars ⊆ S) (hf : f.totalDegree ≤ ℓ) :
    E f = ∑ T ∈ S.powerset,
      E (cubeIndicator S T) * eval (fun i ↦ if i ∈ T then -1 else 1) f := by
  have h := (DerivesEq.sub_cubeReduce f).apply_eq_zero hE hf
  rw [map_sub, sub_eq_zero, cubeReduce_eq_sum_C_eval_mul_cubeIndicator hfS, map_sum] at h
  rw [h]
  exact sum_congr rfl fun T _ ↦ by rw [map_C_mul, mul_comm]

/-- The weights `Ẽ (1_T)` of the local distribution on `S` add up to `1`.

Known; on `{0,1}ⁿ`, [Lau03, Lemma 2(ii) and the proof of Proposition 10] (a moment vector `y`
with `M_s(y) ⪰ 0`, restricted to the subsets of a set `W` with `|W| ≤ s`, is a nonnegative
combination of the moment vectors of the points of `{0,1}^W`) and [FKP19, Lemma 3.47] (for
pseudo-expectations of degree `2d` and sets of size at most `d`); here on `{±1}ⁿ`, for every
polynomial in the variables of `S` of degree at most `ℓ`, and for odd `ℓ`. -/
theorem sum_apply_cubeIndicator (E : PseudoExpectation ι ℓ) (S : Finset ι) :
    ∑ T ∈ S.powerset, E (cubeIndicator S T) = 1 := by
  rw [← map_sum, sum_cubeIndicator, map_one]

/-- The weights `Ẽ (1_T)` of the local distribution on `S` are nonnegative when `2 |S| ≤ ℓ`.

Known; on `{0,1}ⁿ`, [Lau03, Lemma 2(ii) and the proof of Proposition 10] (a moment vector `y`
with `M_s(y) ⪰ 0`, restricted to the subsets of a set `W` with `|W| ≤ s`, is a nonnegative
combination of the moment vectors of the points of `{0,1}^W`) and [FKP19, Lemma 3.47] (for
pseudo-expectations of degree `2d` and sets of size at most `d`); here on `{±1}ⁿ`, for every
polynomial in the variables of `S` of degree at most `ℓ`, and for odd `ℓ`. -/
theorem apply_cubeIndicator_nonneg (hE : E.Satisfies (cubeSystem ι)) {S T : Finset ι}
    (hS : 2 * S.card ≤ ℓ) (hT : T ⊆ S) : 0 ≤ E (cubeIndicator S T) := by
  have hdeg := totalDegree_cubeIndicator_le S T
  have key := apply_eq_sum_apply_cubeIndicator_mul_eval hE
    (f := cubeIndicator S T * cubeIndicator S T)
    ((vars_mul _ _).trans (union_subset (vars_cubeIndicator_subset S T)
      (vars_cubeIndicator_subset S T)))
    ((totalDegree_mul _ _).trans (by omega))
  have heval : ∀ U ∈ S.powerset, E (cubeIndicator S U) *
      eval (fun i ↦ if i ∈ U then -1 else 1) (cubeIndicator S T * cubeIndicator S T) =
        if U = T then E (cubeIndicator S T) else 0 := by
    intro U hU
    rw [eval_mul, eval_cubeIndicator hT, inter_eq_right.2 (mem_powerset.1 hU)]
    split_ifs with h <;> simp [h]
  rw [sum_congr rfl heval, sum_ite_eq', ite_eq_left (mem_powerset.2 hT)] at key
  rw [← key]
  exact E.map_mul_self_nonneg (by omega)

/-- **Consistency**: for `S' ⊆ S`, the weights on `S'` are the marginals of those on `S`, for every
pseudo-expectation.

Known; for consistency, [FKP19, Lemma 3.47] (the distributions on sets of size at most `d` form a
family consistent under restriction, its Definition 2.20); here for every `S' ⊆ S` and every
pseudo-expectation, with signed weights when `2 |S| > ℓ`, as `∑_{T ⊆ S, S' ∩ T = T'} 1_T = 1_{T'}`
is an identity of polynomials. -/
theorem sum_filter_apply_cubeIndicator (E : PseudoExpectation ι ℓ) {S S' T' : Finset ι}
    (hS' : S' ⊆ S) (hT' : T' ⊆ S') :
    ∑ T ∈ S.powerset with S' ∩ T = T', E (cubeIndicator S T) = E (cubeIndicator S' T') := by
  rw [← map_sum, sum_filter_cubeIndicator hS' hT']

/-- **Local distributions on the hypercube**: if `Ẽ` satisfies `xᵢ² = 1` and `2 |S| ≤ ℓ`, then
there is a probability distribution `w` on `{±1}^S`, the sign vector `σ_T` of `T ⊆ S` having
weight `w T`, with `Ẽ f = ∑_{T ⊆ S} w T f(σ_T)` for every polynomial `f` in the variables of `S`
with `deg f ≤ ℓ`.

Known; on `{0,1}ⁿ`, [Lau03, Lemma 2(ii) and the proof of Proposition 10] (a moment vector `y`
with `M_s(y) ⪰ 0`, restricted to the subsets of a set `W` with `|W| ≤ s`, is a nonnegative
combination of the moment vectors of the points of `{0,1}^W`) and [FKP19, Lemma 3.47] (for
pseudo-expectations of degree `2d` and sets of size at most `d`); here on `{±1}ⁿ`, for every
polynomial in the variables of `S` of degree at most `ℓ`, and for odd `ℓ`. -/
theorem exists_local_distribution (hE : E.Satisfies (cubeSystem ι)) {S : Finset ι}
    (hS : 2 * S.card ≤ ℓ) :
    ∃ w : Finset ι → ℝ, (∀ T ⊆ S, 0 ≤ w T) ∧ ∑ T ∈ S.powerset, w T = 1 ∧
      ∀ f : MvPolynomial ι ℝ, f.vars ⊆ S → f.totalDegree ≤ ℓ →
        E f = ∑ T ∈ S.powerset, w T * eval (fun i ↦ if i ∈ T then -1 else 1) f :=
  ⟨fun T ↦ E (cubeIndicator S T), fun _ hT ↦ apply_cubeIndicator_nonneg hE hS hT,
    sum_apply_cubeIndicator E S, fun _ hfS hf ↦ apply_eq_sum_apply_cubeIndicator_mul_eval hE hfS hf⟩

/-! ### Zero factors and conditioning on the hypercube -/

omit [DecidableEq ι] in
/-- `Ẽ (xᵢ² f) = Ẽ f` for `deg f + 2 ≤ ℓ`. -/
theorem apply_X_sq_mul (hE : E.Satisfies (cubeSystem ι)) (i : ι) {f : MvPolynomial ι ℝ}
    (hf : f.totalDegree + 2 ≤ ℓ) : E (X i ^ 2 * f) = E f := by
  have hd : (X i ^ 2 - 1 : MvPolynomial ι ℝ).totalDegree ≤ 2 :=
    (totalDegree_sub_le_of_le (totalDegree_pow_le_of_le 2 (totalDegree_X (R := ℝ) i).le)
      totalDegree_one.le).trans (by simp)
  have h := hE.2 _ (X_sq_sub_one_mem_cubeSystem i) f (by omega)
  rw [show X i ^ 2 * f = f + f * (X i ^ 2 - 1) by ring, map_add, h, add_zero]

omit [DecidableEq ι] in
/-- **Zero factors on the hypercube**: `Ẽ (g²) = 0` with `2 deg g ≤ ℓ` gives `Ẽ (g q) = 0` for
`deg q + deg g ≤ 2 ⌊ℓ/2⌋`.

No SoS source found; on the hypercube and the sphere, the degree `2 ⌊ℓ/2⌋`: there `Ẽ ((g xᵢ)²) = 0`
follows from `Ẽ (g²) = 0` in every degree, as `xᵢ² = 1`, respectively
`∑ᵢ (g xᵢ)² = g² ‖x‖²`. -/
theorem apply_mul_eq_zero_of_apply_mul_self_eq_zero_of_cube (hE : E.Satisfies (cubeSystem ι))
    {g : MvPolynomial ι ℝ} (hg : 2 * g.totalDegree ≤ ℓ) (h0 : E (g * g) = 0)
    {q : MvPolynomial ι ℝ} (hq : q.totalDegree + g.totalDegree ≤ 2 * (ℓ / 2)) :
    E (g * q) = 0 :=
  apply_mul_eq_zero_of_apply_mul_self_eq_zero_of_mul_X (fun g' hg' h0' i ↦ by
    rw [show g' * X i * (g' * X i) = X i ^ 2 * (g' * g') by ring,
      apply_X_sq_mul hE i (by have := totalDegree_mul g' g'; omega), h0']) hg h0 hq

/-- `1_T² = 1_T` on the hypercube: `Ẽ (1_T² f) = Ẽ (1_T f)` for `T ⊆ S` and
`deg f + 2 |S| ≤ ℓ`. -/
theorem apply_cubeIndicator_sq_mul (hE : E.Satisfies (cubeSystem ι)) {S T : Finset ι}
    (hT : T ⊆ S) {f : MvPolynomial ι ℝ} (hf : f.totalDegree + 2 * S.card ≤ ℓ) :
    E (cubeIndicator S T ^ 2 * f) = E (cubeIndicator S T * f) := by
  have hdeg : (cubeIndicator S T ^ 2).totalDegree ≤ 2 * S.card :=
    totalDegree_pow_le_of_le 2 (totalDegree_cubeIndicator_le S T)
  have hred : cubeReduce (cubeIndicator S T ^ 2) = cubeIndicator S T := by
    rw [cubeReduce_eq_sum_C_eval_mul_cubeIndicator
      ((vars_pow _ _).trans (vars_cubeIndicator_subset S T)),
      sum_eq_single T (fun U hU hUT ↦ ?_) (fun h ↦ absurd (mem_powerset.2 hT) h)]
    · simp [eval_cubeIndicator hT, inter_eq_right.2 hT]
    · simp [eval_cubeIndicator hT, inter_eq_right.2 (mem_powerset.1 hU), hUT]
  have h := ((DerivesEq.sub_cubeReduce (cubeIndicator S T ^ 2)).mul_left f).apply_eq_zero hE
    (by omega)
  rwa [hred, mul_sub, map_sub, sub_eq_zero, mul_comm f, mul_comm f] at h

variable (E) in
/-- **Conditioning** on the sign vector `σ_T` of `{±1}^S`: the reweighting of `Ẽ` by `1_T²`,
`f ↦ Ẽ (1_T² f) / Ẽ (1_T²)`, a pseudo-expectation of degree `ℓ - 2 |S|`; on the hypercube, it is
`f ↦ Ẽ (1_T f) / Ẽ (1_T)` (`SoS.PseudoExpectation.condition_apply`). When `Ẽ (1_T²) = 0`, it is
`Ẽ` itself, as a pseudo-expectation of lower degree. -/
noncomputable def condition (S T : Finset ι) (hS : 2 * S.card ≤ ℓ) :
    PseudoExpectation ι (ℓ - 2 * S.card) :=
  if h : E (cubeIndicator S T ^ 2) = 0 then E.mono (Nat.sub_le ℓ _) else
    E.reweight (2 * S.card) (cubeIndicator S T ^ 2) (IsSumSq.sq _)
      (totalDegree_pow_le_of_le 2 (totalDegree_cubeIndicator_le S T)) hS h

/-- On the hypercube, `Ẽ (1_T²) = Ẽ (1_T)` when `2 |S| ≤ ℓ`. -/
private theorem apply_cubeIndicator_sq (hE : E.Satisfies (cubeSystem ι)) {S T : Finset ι}
    (hT : T ⊆ S) (hS : 2 * S.card ≤ ℓ) :
    E (cubeIndicator S T ^ 2) = E (cubeIndicator S T) := by
  simpa using apply_cubeIndicator_sq_mul hE hT (f := 1) (by simpa using hS)

/-- On the hypercube, the conditioning on `σ_T` is `f ↦ Ẽ (1_T f) / Ẽ (1_T)` for
`deg f + 2 |S| ≤ ℓ`, when `Ẽ (1_T) ≠ 0`. -/
theorem condition_apply (hE : E.Satisfies (cubeSystem ι)) {S T : Finset ι} (hT : T ⊆ S)
    (hS : 2 * S.card ≤ ℓ) (h0 : E (cubeIndicator S T) ≠ 0) {f : MvPolynomial ι ℝ}
    (hf : f.totalDegree + 2 * S.card ≤ ℓ) :
    E.condition S T hS f = E (cubeIndicator S T * f) / E (cubeIndicator S T) := by
  have h1 := apply_cubeIndicator_sq hE hT hS
  rw [condition, dite_eq_right (by rwa [h1]), reweight_apply, apply_cubeIndicator_sq_mul hE hT hf,
    h1]

/-- For `i ∈ S`, `1_T (xᵢ - σᵢ) = c (xᵢ² - 1)` for a polynomial `c` of degree at most `|S| - 1`,
where `σᵢ = -1` for `i ∈ T` and `σᵢ = 1` otherwise. -/
private theorem cubeIndicator_mul_X_sub_C {S T : Finset ι} {i : ι} (hi : i ∈ S) :
    ∃ c : MvPolynomial ι ℝ, c.totalDegree + 1 ≤ S.card ∧
      cubeIndicator S T * (X i - C (if i ∈ T then -1 else 1)) = c * (X i ^ 2 - 1) := by
  set s : ℝ := if i ∈ T then -1 else 1
  have hs : C s * C s = (1 : MvPolynomial ι ℝ) := by
    rw [← C_mul, show s * s = 1 by simp only [s]; split_ifs <;> norm_num, C_1]
  set R := ∏ j ∈ S.erase i, (C 2⁻¹ * (1 + C (if j ∈ T then -1 else 1) * X j) : MvPolynomial ι ℝ)
  have hR : R.totalDegree ≤ (S.erase i).card := by
    have h : ∀ j ∈ S.erase i, (C 2⁻¹ * (1 + C (if j ∈ T then -1 else 1) * X j) :
        MvPolynomial ι ℝ).totalDegree ≤ 1 := fun j _ ↦
      (totalDegree_C_mul_le _ _).trans <| (totalDegree_add_le_of_le (m := 0) (by simp)
        ((totalDegree_C_mul_le _ _).trans (totalDegree_X j).le)).trans (by simp)
    simpa using totalDegree_prod_le_of_le (S.erase i) h
  have hsplit : cubeIndicator S T = C 2⁻¹ * (1 + C s * X i) * R := by
    rw [cubeIndicator]
    exact (mul_prod_erase S (fun j ↦ (C 2⁻¹ * (1 + C (if j ∈ T then -1 else 1) * X j) :
      MvPolynomial ι ℝ)) hi).symm
  refine ⟨C (s * 2⁻¹) * R, ?_, ?_⟩
  · have := (totalDegree_C_mul_le (s * 2⁻¹) R).trans hR
    have := card_erase_of_mem hi
    have := card_pos.2 ⟨i, hi⟩
    omega
  · rw [hsplit, C_mul]
    linear_combination (-(C 2⁻¹ * X i) * R) * hs

/-- **Conditioning on the hypercube**: if `Ẽ` satisfies a system `A` that contains `xᵢ² = 1`,
`T ⊆ S`, `2 |S| ≤ ℓ`, and `Ẽ (1_T) ≠ 0`, then the conditioning on `σ_T`, a pseudo-expectation of
degree `ℓ - 2 |S|`, satisfies `A` and `xᵢ = σᵢ` for `i ∈ S`, where `σᵢ = -1` for `i ∈ T` and
`σᵢ = 1` otherwise.

Known; on `{0,1}ⁿ`, for Lasserre solutions over a polytope, [Rot13, Lemma 2] (one variable: the
two conditionings are solutions of one level less and average to the solution) and [Rot13,
Corollary 3 and Lemma 4] (a set `S` of variables, `|S|` levels less), and, for one variable without
the normalization, [Lau03, Lemma 5 and the proof of Theorem 14]; here on `{±1}ⁿ`, for every system
that contains `xᵢ² = 1`. -/
theorem Satisfies.condition {A : System ι} (hE : E.Satisfies A) (hA : cubeSystem ι ⊆ A)
    {S T : Finset ι} (hT : T ⊆ S) (hS : 2 * S.card ≤ ℓ) (h0 : E (cubeIndicator S T) ≠ 0) :
    (E.condition S T hS).Satisfies
      (A ∪ System.eqs ((fun i ↦ X i - C (if i ∈ T then -1 else 1)) '' (S : Set ι))) := by
  have h2 : E (cubeIndicator S T ^ 2) ≠ 0 := by
    rwa [apply_cubeIndicator_sq (hE.of_subset hA) hT hS]
  have hR := hE.reweight (t := 2 * S.card) (p := cubeIndicator S T ^ 2) (hp := IsSumSq.sq _)
    (hdeg := totalDegree_pow_le_of_le 2 (totalDegree_cubeIndicator_le S T)) (htℓ := hS)
    (hE := h2)
  rw [PseudoExpectation.condition, dite_eq_right h2]
  refine ⟨fun S' hS' s hs hd ↦ hR.1 S' (by simpa using hS') s hs hd, fun h hh r hd ↦ ?_⟩
  rcases hh with hh | ⟨i, hi, rfl⟩
  · exact hR.2 h hh r hd
  obtain ⟨c, hc, he⟩ := cubeIndicator_mul_X_sub_C (T := T) hi
  beta_reduce at hd
  have hX : 1 ≤ (X i - C (if i ∈ T then -1 else 1) : MvPolynomial ι ℝ).totalDegree := by
    refine (le_of_eq ?_).trans (le_totalDegree (s := Finsupp.single i 1) ?_)
    · simp
    · have h0i : (0 : ι →₀ ℕ) ≠ Finsupp.single i 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
      simp [mem_support_iff, coeff_X, coeff_C, h0i]
  have hX2 : (X i ^ 2 - 1 : MvPolynomial ι ℝ).totalDegree ≤ 2 :=
    (totalDegree_sub_le_of_le (totalDegree_pow_le_of_le 2 (totalDegree_X (R := ℝ) i).le)
      totalDegree_one.le).trans (by simp)
  have h1 := totalDegree_cubeIndicator_le S T
  have h3 := totalDegree_mul (cubeIndicator S T * r) c
  have h4 := totalDegree_mul (cubeIndicator S T) r
  rw [reweight_apply, show cubeIndicator S T ^ 2 * (r * (X i - C (if i ∈ T then -1 else 1))) =
      cubeIndicator S T * r * c * (X i ^ 2 - 1) by linear_combination (cubeIndicator S T * r) * he,
    hE.2 _ (hA.2 (X_sq_sub_one_mem_cubeSystem i)) _ (by omega), zero_div]

/-- **Mixture of the conditionings**: on the hypercube, for `2 |S| ≤ ℓ`, `Ẽ` is the mixture of its
conditionings on the sign vectors of `{±1}^S`, with the weights `Ẽ (1_T)` of its local
distribution on `S`: `∑_{T ⊆ S} Ẽ (1_T) Ẽ_T f = Ẽ f` for `deg f + 2 |S| ≤ ℓ`.

Known; on `{0,1}ⁿ`, for Lasserre solutions over a polytope, [Rot13, Lemma 2] (one variable: the
two conditionings are solutions of one level less and average to the solution) and [Rot13,
Corollary 3 and Lemma 4] (a set `S` of variables, `|S|` levels less), and, for one variable without
the normalization, [Lau03, Lemma 5 and the proof of Theorem 14]; here on `{±1}ⁿ`, for every system
that contains `xᵢ² = 1`. -/
theorem sum_mul_condition (hE : E.Satisfies (cubeSystem ι)) {S : Finset ι} (hS : 2 * S.card ≤ ℓ)
    {f : MvPolynomial ι ℝ} (hf : f.totalDegree + 2 * S.card ≤ ℓ) :
    ∑ T ∈ S.powerset, E (cubeIndicator S T) * E.condition S T hS f = E f := by
  have key : ∀ T ∈ S.powerset, E (cubeIndicator S T) * E.condition S T hS f =
      E (cubeIndicator S T * f) := fun T hT ↦ by
    have hTS := mem_powerset.1 hT
    by_cases h0 : E (cubeIndicator S T) = 0
    · have hS0 : 1 ≤ S.card := by
        refine Nat.one_le_iff_ne_zero.2 fun hc ↦ ?_
        rw [card_eq_zero.1 hc, cubeIndicator, prod_empty, map_one] at h0
        exact one_ne_zero h0
      have hsq : E (cubeIndicator S T * cubeIndicator S T) = 0 := by
        rw [← sq, apply_cubeIndicator_sq hE hTS hS, h0]
      have := totalDegree_cubeIndicator_le S T
      rw [h0, zero_mul, apply_mul_eq_zero_of_apply_mul_self_eq_zero_of_cube hE (by omega) hsq
        (by omega)]
    · rw [condition_apply hE hTS hS h0 hf, mul_div_cancel₀ _ h0]
  rw [sum_congr rfl key, ← map_sum, ← sum_mul, sum_cubeIndicator, one_mul]

end PseudoExpectation

end SoS
