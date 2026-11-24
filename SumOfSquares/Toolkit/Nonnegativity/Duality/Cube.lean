module

public import SumOfSquares.Toolkit.Nonnegativity.Duality
public import SumOfSquares.Toolkit.Nonnegativity.Duality.Boolean
public import SumOfSquares.Toolkit.Hypercube.Cube

/-!
# Duality on the `±1` cube

For variables `xᵢ = X i`, `i : τ`, `n = |τ|`:

* **Duality on the `±1` cube** (`SoS.Derives.cube_of_forall_nonneg_pseudoExpectation`): if
  `Ẽ g ≥ 0` for every degree-`d` pseudo-expectation `Ẽ` satisfying `xᵢ² = 1`
  (`SoS.cubeSystem τ`) and `deg g ≤ d`, then `g ≥ 0` from these equalities in degree `d`, with no
  hypotheses in any term of the proof and size `(d + (1 + d) N) ‖g‖₁`,
  `N = ∑_{j ≤ ⌊d/2⌋} binom(n, j)`.
* The reduction modulo `xᵢ² = 1`: `p` equals its reduction (every exponent taken mod `2`,
  `SoS.Duality.CubePM.reduce`), a derived equality in degree `deg p` and size `deg p ‖p‖₁`
  (`SoS.Duality.CubePM.sub_reduce`); hence a polynomial that vanishes on `{±1}^τ` is a derived
  equality in its degree (`SoS.Duality.CubePM.derivesEq_of_eval_eq_zero`). The uniform
  distribution on `{±1}^τ` (`SoS.PseudoExpectation.uniform` on the points
  `SoS.Duality.CubePM.point`) is a pseudo-expectation of every degree satisfying `xᵢ² = 1`.

**Proof.** Duality (`SoS.Derives.of_forall_nonneg_pseudoExpectation`) with `B_k` the monomials
`x_S = ∏_{i ∈ S} xᵢ`, `|S| ≤ k` (`‖x_S‖₁ = 1`), and `L₀` the uniform distribution on
`{±1}^τ`, for which they are orthonormal (`τ = 1`). A polynomial of degree at most `k` equals its
reduction, a combination of the `x_S` with `|S| ≤ k`, up to a derived equality of degree `k`, by
`x^{a+2} - x^a = x^a (x² - 1)`. A derived equality `e` vanishes on the cube, so its reduction,
multilinear, is `0`, and `e` has one of size at most `d ‖e‖₁` (`κ = d`); and `L₀(g) ≤ ‖g‖₁`.

## References

* [M. Marshall, *Optimization of polynomial functions*][Mar03]
* [R. O'Donnell, *SOS is not obviously automatizable, even approximately*][ODo17]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

variable {τ : Type*}

namespace Duality.CubePM

/-! ### The reduction modulo `xᵢ² = 1` -/

/-- The equalities `xᵢ² = 1` hold at every point of `{±1}^τ`. -/
theorem eval_eq_zero_of_mem {x : τ → ℝ} (hx : ∀ i, x i ^ 2 = 1) :
    ∀ h ∈ (cubeSystem τ).eq, eval x h = 0 := by
  rintro _ ⟨i, rfl⟩
  simp [hx i]

/-- `x^b = x^{b mod 2}` from `x² = 1`, a derived equality in degree `b` and size `b`. -/
theorem pow_sub_pow_mod_two (a : τ) (b : ℕ) :
    DerivesEq (cubeSystem τ) b b (X a ^ b - X a ^ (b % 2)) := by
  have hdeg : (X a ^ 2 - 1 : MvPolynomial τ ℝ).totalDegree ≤ 2 :=
    (totalDegree_sub _ _).trans (max_le (totalDegree_X_pow _ _).le (by simp))
  have hj : ∀ j ∈ range (b / 2), DerivesEq (cubeSystem τ) b 2
      (X a ^ (b % 2 + 2 * j) * (X a ^ 2 - 1)) := fun j hj ↦ by
    refine (DerivesEq.ideal (X_sq_sub_one_mem_cubeSystem a) _ ?_).mono_size ?_
    · have := mem_range.1 hj
      rw [totalDegree_X_pow]
      omega
    · rw [coeffNorm1_X_pow, one_mul]
      exact (coeffNorm1_sub_le_of_le (coeffNorm1_X_pow a 2).le coeffNorm1_one.le).trans_eq
        one_add_one_eq_two
  refine ((DerivesEq.sum _ hj).mono_size ?_).congr ?_
  · rw [sum_const, card_range, nsmul_eq_mul]
    exact_mod_cast (by omega : b / 2 * 2 ≤ b)
  · have e : ∀ j, (X a ^ (b % 2 + 2 * j) * (X a ^ 2 - 1) : MvPolynomial τ ℝ) =
        X a ^ (b % 2 + 2 * (j + 1)) - X a ^ (b % 2 + 2 * j) := fun j ↦ by ring
    simp only [e]
    rw [sum_range_sub (fun j ↦ (X a : MvPolynomial τ ℝ) ^ (b % 2 + 2 * j)), Nat.mod_add_div,
      mul_zero, add_zero]

/-- An exponent vector with every exponent taken mod `2`. -/
noncomputable def parExp (m : τ →₀ ℕ) : τ →₀ ℕ :=
  Finsupp.mapRange (· % 2) (Nat.zero_mod 2) m

theorem parExp_apply (m : τ →₀ ℕ) (i : τ) : parExp m i = m i % 2 :=
  Finsupp.mapRange_apply ..

private theorem parExp_single_add {a : τ} {b : ℕ} {f : τ →₀ ℕ} (ha : a ∉ f.support) :
    parExp (Finsupp.single a b + f) = Finsupp.single a (b % 2) + parExp f := by
  classical
  ext i
  rw [Finsupp.mem_support_iff, not_not] at ha
  simp only [parExp_apply, Finsupp.add_apply, Finsupp.single_apply]
  split_ifs with h
  · subst h
    simp [ha]
  · simp

private theorem card_support_parExp_le (m : τ →₀ ℕ) : (parExp m).support.card ≤ m.degree :=
  calc (parExp m).support.card ≤ m.support.card := card_le_card Finsupp.support_mapRange
    _ = ∑ _i ∈ m.support, 1 := card_eq_sum_ones _
    _ ≤ ∑ i ∈ m.support, m i :=
        sum_le_sum fun _ hi ↦ Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
    _ = m.degree := rfl

/-- A monomial `x^m` equals `x^{m mod 2}` from `xᵢ² = 1`, in degree `|m|` and size `|m|`. -/
private theorem monomial_sub_parExp (m : τ →₀ ℕ) :
    DerivesEq (cubeSystem τ) m.degree m.degree (monomial m 1 - monomial (parExp m) 1) := by
  induction m using Finsupp.induction with
  | zero => simpa [parExp] using DerivesEq.zero (cubeSystem τ) 0 le_rfl
  | single_add a b f ha hb ih =>
    have hd : (Finsupp.single a b + f).degree = b + f.degree := by
      rw [map_add, Finsupp.degree_single]
    have hcd : (monomial (parExp f) (1 : ℝ)).totalDegree ≤ f.degree :=
      (totalDegree_monomial_le _ _).trans (Finsupp.degree_mono fun i ↦ by
        rw [parExp_apply]; exact Nat.mod_le _ _)
    have t₁ := (ih.mul_left (X a ^ b)).mono (k' := b + f.degree)
      (by rw [totalDegree_X_pow]) (le_of_eq (by rw [coeffNorm1_X_pow, one_mul]))
    have t₂ := ((pow_sub_pow_mod_two a b).mul_left (monomial (parExp f) 1)).mono
      (k' := b + f.degree) (by omega)
      (le_of_eq (by rw [coeffNorm1_monomial, abs_one, one_mul]))
    rw [hd]
    refine ((t₁.add t₂).mono_size ?_).congr ?_
    · push_cast
      linarith
    · rw [parExp_single_add ha, monomial_single_add, monomial_single_add]
      ring

/-- The reduction of a polynomial modulo `xᵢ² = 1`: every exponent taken mod `2`. -/
noncomputable def reduce (p : MvPolynomial τ ℝ) : MvPolynomial τ ℝ :=
  ∑ m ∈ p.support, monomial (parExp m) (p.coeff m)

/-- **The reduction**: `p` equals its reduction modulo `xᵢ² = 1` (every exponent taken mod `2`),
a derived equality in degree `deg p` and size `deg p ‖p‖₁`. -/
theorem sub_reduce (p : MvPolynomial τ ℝ) :
    DerivesEq (cubeSystem τ) p.totalDegree (p.totalDegree * coeffNorm1 p) (p - reduce p) := by
  have hm : ∀ m ∈ p.support, DerivesEq (cubeSystem τ) p.totalDegree
      (|p.coeff m| * p.totalDegree)
      (C (p.coeff m) * (monomial m 1 - monomial (parExp m) 1)) := fun m hm ↦ by
    have hdeg : m.degree ≤ p.totalDegree := le_totalDegree hm
    exact ((monomial_sub_parExp m).C_mul (p.coeff m)).mono hdeg
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hdeg) (abs_nonneg _))
  refine ((DerivesEq.sum p.support hm).mono_size (le_of_eq ?_)).congr ?_
  · rw [coeffNorm1, mul_sum]
    exact sum_congr rfl fun m _ ↦ by ring
  · calc _ = ∑ m ∈ p.support, (monomial m (p.coeff m) - monomial (parExp m) (p.coeff m)) :=
          sum_congr rfl fun m _ ↦ by rw [mul_sub, C_mul_monomial, C_mul_monomial, mul_one]
      _ = p - reduce p := by rw [sum_sub_distrib, ← p.as_sum, reduce]

/-- The reduction has degree at most `1` in every variable. -/
private theorem degreeOf_reduce_lt (p : MvPolynomial τ ℝ) (i : τ) : (reduce p).degreeOf i < 2 := by
  classical
  refine (degreeOf_lt_iff (by norm_num)).2 fun m' hm' ↦ ?_
  obtain ⟨m, -, hm⟩ := mem_biUnion.1 (support_sum hm')
  rw [mem_singleton.1 (support_monomial_subset hm), parExp_apply]
  exact Nat.mod_lt _ two_pos

/-- A polynomial of degree at most `k` that vanishes on `{±1}^τ` is a derived equality from
`xᵢ² = 1`, in degree `k` and size `k ‖e‖₁`. -/
theorem derivesEq_of_eval_eq_zero [Finite τ] {e : MvPolynomial τ ℝ} {k : ℕ}
    (hk : e.totalDegree ≤ k) (he : ∀ x : τ → ℝ, (∀ i, x i ^ 2 = 1) → eval x e = 0) :
    DerivesEq (cubeSystem τ) k (k * coeffNorm1 e) e := by
  have h0 : reduce e = 0 := by
    refine eq_zero_of_eval_zero_at_prod_finset _ (fun _ ↦ {-1, 1})
      (fun i ↦ (degreeOf_reduce_lt e i).trans_eq (card_pair (by norm_num)).symm) fun x hx ↦ ?_
    have hx' : ∀ i, x i ^ 2 = 1 := fun i ↦ by
      rcases mem_insert.1 (hx i) with h | h
      · rw [h]
        norm_num
      · rw [mem_singleton.1 h, one_pow]
    have h2 := (sub_reduce e).eval_eq_zero (eval_eq_zero_of_mem hx')
    rwa [eval_sub, he x hx', zero_sub, neg_eq_zero] at h2
  refine ((sub_reduce e).mono hk ?_).congr (by rw [h0, sub_zero])
  gcongr

/-! ### The monomials `x_S` -/

/-- The monomials `S ↦ x_S = ∏_{i ∈ S} xᵢ`, as an embedding. -/
noncomputable def monomialEmb : Finset τ ↪ MvPolynomial τ ℝ :=
  ⟨fun S ↦ ∏ i ∈ S, X i, fun S T h ↦ Finsupp.sum_single_one_injective <|
    monomial_left_injective (R := ℝ) one_ne_zero <|
      (prod_X_eq_monomial S fun i ↦ i).symm.trans (h.trans (prod_X_eq_monomial T fun i ↦ i))⟩

@[simp] theorem monomialEmb_apply (S : Finset τ) :
    monomialEmb S = ∏ i ∈ S, (X i : MvPolynomial τ ℝ) :=
  rfl

/-- A reduced monomial is a multiple of some `x_S`. -/
theorem monomial_parExp (m : τ →₀ ℕ) (c : ℝ) :
    monomial (parExp m) c = C c * monomialEmb (parExp m).support := by
  classical
  have e : (∑ i ∈ (parExp m).support, Finsupp.single i 1 : τ →₀ ℕ) = parExp m := by
    ext i
    simp only [Finsupp.sum_single_one_apply, Finsupp.mem_support_iff, parExp_apply]
    split_ifs <;> omega
  rw [monomialEmb_apply, prod_X_eq_monomial _ fun i ↦ i, e, C_mul_monomial, mul_one]

/-- The point `(sgn aᵢ)ᵢ` of `{±1}^τ`. -/
def point (a : τ → Bool) : τ → ℝ := fun i ↦ Cube.sgn (a i)

theorem eval_point_monomialEmb (S : Finset τ) (a : τ → Bool) :
    eval (point a) (monomialEmb S) = Cube.chi S a := by
  simp [point, Cube.chi]

variable [Fintype τ] [DecidableEq τ]

omit [DecidableEq τ] in
open Duality.Boolean (levels mem_levels) in
/-- A polynomial `p` of degree at most `k` is a combination of the monomials `x_S`, `|S| ≤ k`,
up to a derived equality in degree `k`: its reduction. -/
theorem exists_derivesEq_sub_sum {k : ℕ} {p : MvPolynomial τ ℝ} (hp : p.totalDegree ≤ k) :
    ∃ x : MvPolynomial τ ℝ → ℝ, ∃ Z, DerivesEq (cubeSystem τ) k Z
      (p - ∑ b ∈ (levels k).map monomialEmb, C (x b) * b) := by
  classical
  set g : (τ →₀ ℕ) → MvPolynomial τ ℝ := fun m ↦ monomialEmb (parExp m).support
  have hg : ∀ m ∈ p.support, g m ∈ (levels k).map monomialEmb := fun m hm ↦
    mem_map_of_mem _ (mem_levels.2 ((card_support_parExp_le m).trans
      ((le_totalDegree hm).trans hp)))
  refine ⟨fun b ↦ ∑ m ∈ p.support with g m = b, p.coeff m, _,
    ((sub_reduce p).mono_degree hp).congr ?_⟩
  rw [reduce, ← sum_fiberwise_of_maps_to hg]
  congr 1
  refine sum_congr rfl fun b _ ↦ ?_
  rw [map_sum, sum_mul]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [monomial_parExp, ← (mem_filter.1 hm).2]

/-! ### The uniform distribution on `{±1}^τ` -/

/-- **Orthonormality of monomials**: `L₀((∑_S c_S x_S)²) = ∑_S c_S²` for the uniform
distribution `L₀` on `{±1}^τ`. -/
theorem uniform_sq_sum (d : ℕ) (F : Finset (Finset τ)) (x : MvPolynomial τ ℝ → ℝ) :
    PseudoExpectation.uniform d point ((∑ b ∈ F.map monomialEmb, C (x b) * b) ^ 2) =
      ∑ b ∈ F.map monomialEmb, x b ^ 2 := by
  simp only [sum_map, PseudoExpectation.uniform_apply, eval_pow, map_sum, eval_mul, eval_C,
    eval_point_monomialEmb, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  have e : ∑ a : τ → Bool, (∑ S ∈ F, x (monomialEmb S) * Cube.chi S a) ^ 2 =
      ∑ S ∈ F, ∑ T ∈ F, x (monomialEmb S) * x (monomialEmb T) *
        ∑ a, Cube.chi S a * Cube.chi T a := by
    simp only [sq, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [sum_comm]
    exact sum_congr rfl fun T _ ↦ sum_congr rfl fun a _ ↦ by ring
  rw [e, mul_sum]
  refine sum_congr rfl fun S hS ↦ ?_
  simp only [Cube.sum_chi_mul_chi, mul_ite, mul_zero]
  rw [sum_ite_eq, ite_eq_left hS]
  field_simp

end Duality.CubePM

namespace Derives

variable [Fintype τ]

open Duality.CubePM in
open Duality.Boolean (levels mem_levels card_levels_le) in
/-- **Duality on the `±1` cube**: if `Ẽ g ≥ 0` for every degree-`d` pseudo-expectation
satisfying `xᵢ² = 1` and `deg g ≤ d`, then `g ≥ 0` from these equalities, in degree `d` and size
`(d + (1 + d) N) ‖g‖₁`, `N = ∑_{j ≤ ⌊d/2⌋} binom(n, j)`.

Extends [Mar03, Theorem 3.1] (on `{xᵢ² = xᵢ}` and on `{xᵢ² = 1}`) and [Lau09, Lemma 6.6] (on `{xᵢ² =
xᵢ}`), which give no duality gap, with no size bound: an explicit size, by the trace bound as in
[ODo17, §4] (there on `{xᵢ² = 1}`). -/
theorem cube_of_forall_nonneg_pseudoExpectation {d : ℕ} {g : MvPolynomial τ ℝ}
    (hg : g.totalDegree ≤ d)
    (h : ∀ E : PseudoExpectation τ d, E.Satisfies (cubeSystem τ) → 0 ≤ E g) :
    Derives (cubeSystem τ) d 0
      ((d + (1 + d) * ∑ j ∈ range (d / 2 + 1), ((Fintype.card τ).choose j : ℝ)) *
        coeffNorm1 g) g := by
  classical
  have hempty : ∀ S : Finset (MvPolynomial τ ℝ),
      (S : Set (MvPolynomial τ ℝ)) ⊆ (cubeSystem τ).ineq → S = ∅ := fun S hS ↦ by
    rwa [show (cubeSystem τ).ineq = ∅ from rfl, Set.subset_empty_iff, coe_eq_empty] at hS
  have hB : ∀ k, 2 * k ≤ d → ∀ b ∈ (levels k).map (monomialEmb (τ := τ)),
      b.totalDegree ≤ k ∧ coeffNorm1 b ≤ 1 := fun k _ b hb ↦ by
    obtain ⟨S, hS, rfl⟩ := mem_map.1 hb
    rw [monomialEmb_apply]
    exact ⟨(totalDegree_prod_X_le S fun i ↦ i).trans (mem_levels.1 hS),
      (coeffNorm1_prod_X S fun i ↦ i).le⟩
  have hN : ∀ k, 2 * k ≤ d → (((levels k).map (monomialEmb (τ := τ))).card : ℝ) ≤
      ∑ j ∈ range (d / 2 + 1), ((Fintype.card τ).choose j : ℝ) := fun k hk ↦ by
    rw [card_map]
    calc ((levels k : Finset (Finset τ)).card : ℝ)
        ≤ ∑ j ∈ range (k + 1), ((Fintype.card τ).choose j : ℝ) := by
          exact_mod_cast card_levels_le k
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
          fun _ _ _ ↦ by positivity
  have hideal : ∀ e : MvPolynomial τ ℝ, (∃ Z, DerivesEq (cubeSystem τ) d Z e) →
      DerivesEq (cubeSystem τ) d (d * coeffNorm1 e) e := fun e ⟨_, he⟩ ↦
    derivesEq_of_eval_eq_zero he.totalDegree_le fun x hx ↦
      he.eval_eq_zero (eval_eq_zero_of_mem hx)
  have hmargin : ∀ S : Finset (MvPolynomial τ ℝ),
      (S : Set (MvPolynomial τ ℝ)) ⊆ (cubeSystem τ).ineq →
      ∑ p ∈ S, p.totalDegree ≤ d → ∀ x : MvPolynomial τ ℝ → ℝ,
        1 * ∑ b ∈ (levels ((d - ∑ p ∈ S, p.totalDegree) / 2)).map monomialEmb, x b ^ 2 ≤
          PseudoExpectation.uniform d point
            ((∑ b ∈ (levels ((d - ∑ p ∈ S, p.totalDegree) / 2)).map monomialEmb,
            C (x b) * b) ^ 2 * ∏ p ∈ S, p) := fun S hS _ x ↦ by
    rw [hempty S hS, sum_empty, prod_empty, Nat.sub_zero, mul_one, one_mul]
    exact (uniform_sq_sum d _ x).ge
  have key := of_forall_nonneg_pseudoExpectation (q := 0) (P := 1) (τ := 1)
    (by simp [cubeSystem]) hB hN (fun k _ p hp ↦ exists_derivesEq_sub_sum hp) (by positivity)
    hideal (PseudoExpectation.uniform d point)
    (PseudoExpectation.satisfies_uniform (by simp [cubeSystem])
      fun a ↦ eval_eq_zero_of_mem fun i ↦ Cube.sgn_sq (a i)) one_pos hmargin
    (fun S hS _ ↦ by simp [hempty S hS]) (fun S hS _ ↦ by simp [hempty S hS]) hg h
  refine key.mono_size ?_
  set N := ∑ j ∈ range (d / 2 + 1), ((Fintype.card τ).choose j : ℝ)
  have hN0 : 0 ≤ N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hg0 := coeffNorm1_nonneg g
  rw [one_pow, mul_one, mul_one, div_one]
  calc _ ≤ d * coeffNorm1 g + (1 + d) * N * coeffNorm1 g := by
        gcongr
        exact PseudoExpectation.uniform_le_coeffNorm1 (fun a i ↦ by
          unfold point Cube.sgn
          split_ifs <;> norm_num) g
    _ = _ := by ring

end Derives

end SoS
