module

public import SumOfSquares.PseudoExpectation

/-!
# Basic facts about pseudo-expectations

* `SoS.PseudoExpectation.sq_apply_mul_le`, `SoS.PseudoExpectation.abs_apply_mul_le`: the
  Cauchy–Schwarz inequality `Ẽ[f g]² ≤ Ẽ[f f] Ẽ[g g]` for `f`, `g` of degree at most `ℓ / 2`.
* **Zero factors** (`SoS.PseudoExpectation.apply_mul_eq_zero_of_apply_mul_self_eq_zero`):
  `Ẽ (g²) = 0` with `2 deg g ≤ ℓ` gives `Ẽ (g q) = 0` for `deg q + deg g < 2 ⌊ℓ/2⌋`; and for
  `deg q + deg g ≤ 2 ⌊ℓ/2⌋` if `Ẽ (g²) = 0` gives `Ẽ ((g xᵢ)²) = 0` below the top degree, as on the
  hypercube and on the sphere
  (`SoS.PseudoExpectation.apply_mul_eq_zero_of_apply_mul_self_eq_zero_of_mul_X`). Write
  `T = ⌊ℓ/2⌋`. Peeling off one variable at a time, `Ẽ (g xᵐ) = 0` for every monomial with
  `|m| + deg g ≤ 2T`, respectively `2T - 1`, by Cauchy–Schwarz once `|m| ≤ T`; in general,
  `Ẽ ((g xᵢ)²) = Ẽ (g · g xᵢ²) = 0` by Cauchy–Schwarz when `deg g + 2 ≤ T`.
* `SoS.PseudoExpectation.reweight`: reweighting by a sum of squares `p` of degree at most
  `t ≤ ℓ` with `Ẽ p ≠ 0`, `f ↦ Ẽ[p f] / Ẽ[p]`, a pseudo-expectation of degree `ℓ - t` that still
  satisfies every system `Ẽ` satisfies (`SoS.PseudoExpectation.Satisfies.reweight`), and up to
  `η ‖p‖₁ / Ẽ p` every system `Ẽ` satisfies up to `η`
  (`SoS.PseudoExpectation.ApproxSatisfies.reweight`).
* `SoS.PseudoExpectation.subst`: substitution, `f ↦ Ẽ f(φ)` for polynomials `φ j` of degree at
  most `e`, a pseudo-expectation of every degree `ℓ'` with `e ℓ' ≤ ℓ`, which satisfies `A` if `Ẽ`
  satisfies the substituted system `A[φ]` (`SoS.PseudoExpectation.Satisfies.subst`).

## References

* [A. Bakshi and P. K. Kothari, *Outlier-robust clustering of non-spherical mixtures*][BK20]
* [B. Barak, F. G. S. L. Brandão, A. W. Harrow, J. A. Kelner, D. Steurer, and Y. Zhou,
  *Hypercontractivity, sum-of-squares proofs, and their applications*][BBHKSZ12]
* [B. Barak, J. A. Kelner, and D. Steurer, *Dictionary learning and tensor decomposition via the
  sum-of-squares method*][BKS15]
* [B. Barak, P. K. Kothari, and D. Steurer, *Quantum entanglement, sum of squares, and the log rank
  conjecture*][BKS17]
* [M. Laurent, *Sums of squares, moment matrices and optimization over polynomials*][Lau09]
-/

@[expose] public section

namespace SoS

namespace PseudoExpectation

open MvPolynomial

variable {σ : Type*} {ℓ : ℕ} (E : PseudoExpectation σ ℓ)

/-- **The Cauchy–Schwarz inequality** for pseudo-expectations: `Ẽ[f g]² ≤ Ẽ[f f] Ẽ[g g]` for
`f`, `g` of degree at most `ℓ / 2`.

Known; for pseudo-expectations in [BBHKSZ12, Lemma 3.5]. -/
theorem sq_apply_mul_le {f g : MvPolynomial σ ℝ} (hf : 2 * f.totalDegree ≤ ℓ)
    (hg : 2 * g.totalDegree ≤ ℓ) : E (f * g) ^ 2 ≤ E (f * f) * E (g * g) :=
  E.isPosSemidef.sq_apply_mul_le hf hg

/-- **The Cauchy–Schwarz inequality**, `|Ẽ[f g]| ≤ √Ẽ[f f] √Ẽ[g g]`, for `f`, `g` of degree at most
`ℓ / 2`.

Known; for pseudo-expectations in [BBHKSZ12, Lemma 3.5]. -/
theorem abs_apply_mul_le {f g : MvPolynomial σ ℝ} (hf : 2 * f.totalDegree ≤ ℓ)
    (hg : 2 * g.totalDegree ≤ ℓ) : |E (f * g)| ≤ √(E (f * f)) * √(E (g * g)) := by
  rw [← Real.sqrt_mul (E.map_mul_self_nonneg hf), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (E.sq_apply_mul_le hf hg)

/-! ### Zero factors -/

section ZeroFactors

/-- Cauchy–Schwarz: `Ẽ (g²) = 0` gives `Ẽ (g q) = 0` for `2 deg g ≤ ℓ` and `2 deg q ≤ ℓ`. -/
private theorem apply_mul_eq_zero_of_mul_self {g q : MvPolynomial σ ℝ}
    (hg : 2 * g.totalDegree ≤ ℓ) (hq : 2 * q.totalDegree ≤ ℓ) (h0 : E (g * g) = 0) :
    E (g * q) = 0 := by
  have h := E.sq_apply_mul_le hg hq
  rw [h0, zero_mul] at h
  exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h (sq_nonneg _))

variable {E}

/-- Zero factors at a monomial, with a slack `s`: suppose that `Ẽ (g²) = 0` gives
`Ẽ ((g xᵢ)²) = 0` for every `i` when `deg g + 1 + s ≤ ⌊ℓ/2⌋`. Then `Ẽ (g²) = 0` with
`deg g + k + s ≤ ⌊ℓ/2⌋` gives `Ẽ (g xᵐ) = 0` for `|m| ≤ ⌊ℓ/2⌋ + k`, by induction on `k`, peeling
off one variable at a time, and by Cauchy–Schwarz once `|m| ≤ ⌊ℓ/2⌋`. -/
private theorem apply_mul_monomial_eq_zero {s : ℕ}
    (hX : ∀ g : MvPolynomial σ ℝ, g.totalDegree + 1 + s ≤ ℓ / 2 → E (g * g) = 0 →
      ∀ i, E (g * X i * (g * X i)) = 0) (k : ℕ) :
    ∀ g : MvPolynomial σ ℝ, g.totalDegree + k + s ≤ ℓ / 2 → E (g * g) = 0 →
      ∀ m : σ →₀ ℕ, m.degree ≤ ℓ / 2 + k → E (g * monomial m 1) = 0 := by
  have hℓ : 2 * (ℓ / 2) ≤ ℓ := Nat.mul_div_le ℓ 2
  induction k with
  | zero =>
    intro g hg h0 m hm
    refine E.apply_mul_eq_zero_of_mul_self (by omega) ?_ h0
    rw [totalDegree_monomial_one]
    omega
  | succ k ih =>
    intro g hg h0 m hm
    by_cases hmT : m.degree ≤ ℓ / 2
    · refine E.apply_mul_eq_zero_of_mul_self (by omega) ?_ h0
      rw [totalDegree_monomial_one]
      omega
    · obtain ⟨i, m', rfl, hdeg⟩ :=
        Finsupp.exists_eq_single_add_of_ne_zero (m := m) (by rintro rfl; simp at hmT)
      rw [monomial_single_add, pow_one, ← mul_assoc]
      have hgi := totalDegree_mul_le_of_le (le_refl g.totalDegree) (totalDegree_X (R := ℝ) i).le
      exact ih (g * X i) (by omega) (hX g (by omega) h0 i) m' (by omega)

/-- Zero factors with a slack `s`: suppose that `Ẽ (g²) = 0` gives `Ẽ ((g xᵢ)²) = 0` for every `i`
when `deg g + 1 + s ≤ ⌊ℓ/2⌋`. Then `Ẽ (g²) = 0` with `2 deg g ≤ ℓ` gives `Ẽ (g q) = 0` for
`deg q + deg g + s ≤ 2 ⌊ℓ/2⌋`. -/
private theorem apply_mul_eq_zero_of_slack {s : ℕ}
    (hX : ∀ g : MvPolynomial σ ℝ, g.totalDegree + 1 + s ≤ ℓ / 2 → E (g * g) = 0 →
      ∀ i, E (g * X i * (g * X i)) = 0)
    {g : MvPolynomial σ ℝ} (hg : 2 * g.totalDegree ≤ ℓ) (h0 : E (g * g) = 0)
    {q : MvPolynomial σ ℝ} (hq : q.totalDegree + g.totalDegree + s ≤ 2 * (ℓ / 2)) :
    E (g * q) = 0 := by
  have hℓ : 2 * (ℓ / 2) ≤ ℓ := Nat.mul_div_le ℓ 2
  conv_lhs => rw [q.as_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hmq : m.degree ≤ q.totalDegree := le_totalDegree hm
  rw [show monomial m (q.coeff m) = C (q.coeff m) * monomial m 1 by rw [C_mul_monomial, mul_one],
    mul_left_comm, map_C_mul]
  by_cases hgs : g.totalDegree + s ≤ ℓ / 2
  · rw [apply_mul_monomial_eq_zero hX (ℓ / 2 - g.totalDegree - s) g (by omega) h0 m (by omega),
      mul_zero]
  · rw [E.apply_mul_eq_zero_of_mul_self hg (by rw [totalDegree_monomial_one]; omega) h0, mul_zero]

/-- **Zero factors**: `Ẽ (g²) = 0` with `2 deg g ≤ ℓ` gives `Ẽ (g q) = 0` for
`deg q + deg g < 2 ⌊ℓ/2⌋`.

Known; [Lau09, Lemma 5.7(i)] (for a positive semidefinite moment matrix `M_t(y)`, if `f` is in its
kernel and `deg(f g) ≤ t - 1`, then `f g` is in its kernel), which for a pseudo-expectation of
degree `2t` gives `Ẽ (g q) = 0` when `deg g + deg q ≤ 2t - 1`; here also for odd degree. -/
theorem apply_mul_eq_zero_of_apply_mul_self_eq_zero {g : MvPolynomial σ ℝ}
    (hg : 2 * g.totalDegree ≤ ℓ) (h0 : E (g * g) = 0) {q : MvPolynomial σ ℝ}
    (hq : q.totalDegree + g.totalDegree + 1 ≤ 2 * (ℓ / 2)) : E (g * q) = 0 := by
  have hℓ : 2 * (ℓ / 2) ≤ ℓ := Nat.mul_div_le ℓ 2
  refine apply_mul_eq_zero_of_slack (s := 1) (fun g' hg' h0' i ↦ ?_) hg h0 hq
  rw [show g' * X i * (g' * X i) = g' * (g' * X i ^ 2) by ring]
  refine E.apply_mul_eq_zero_of_mul_self (by omega) ?_ h0'
  have := totalDegree_mul_le_of_le (le_refl g'.totalDegree)
    (totalDegree_pow_le_of_le 2 (totalDegree_X (R := ℝ) i).le)
  omega

/-- **Zero factors, with full degree**: suppose that `Ẽ (g²) = 0` gives `Ẽ ((g xᵢ)²) = 0` for every
`i` when `2 deg g + 2 ≤ ℓ`, as on the hypercube and on the sphere. Then `Ẽ (g²) = 0` with
`2 deg g ≤ ℓ` gives `Ẽ (g f) = 0` for `deg f + deg g ≤ 2 ⌊ℓ/2⌋`. -/
theorem apply_mul_eq_zero_of_apply_mul_self_eq_zero_of_mul_X
    (hX : ∀ g : MvPolynomial σ ℝ, 2 * g.totalDegree + 2 ≤ ℓ → E (g * g) = 0 →
      ∀ i, E (g * X i * (g * X i)) = 0)
    {g : MvPolynomial σ ℝ} (hg : 2 * g.totalDegree ≤ ℓ) (h0 : E (g * g) = 0)
    {f : MvPolynomial σ ℝ} (hf : f.totalDegree + g.totalDegree ≤ 2 * (ℓ / 2)) :
    E (g * f) = 0 :=
  apply_mul_eq_zero_of_slack (s := 0) (fun g' hg' h0' i ↦ hX g' (by omega) h0' i) hg h0 hf

end ZeroFactors

/-- A sum of squares `p` of degree at most `ℓ` with `Ẽ p ≠ 0` has `Ẽ p > 0`.

No SoS source found; for `Ẽ p > 0`, `Ẽ` is nonnegative on the sums of squares of degree at most
`ℓ`. -/
theorem pos_of_isSumSq {p : MvPolynomial σ ℝ} (hp : IsSumSq p) (hdeg : p.totalDegree ≤ ℓ)
    (hE : E p ≠ 0) : 0 < E p :=
  (E.nonneg_of_isSumSq hp hdeg).lt_of_ne' hE

/-- **Reweighting**: for a sum of squares `p` of degree at most `t ≤ ℓ` with `Ẽ p ≠ 0`, the
functional `f ↦ Ẽ[p f] / Ẽ[p]` is a pseudo-expectation of degree `ℓ - t`. -/
noncomputable def reweight (t : ℕ) (p : MvPolynomial σ ℝ) (hp : IsSumSq p)
    (hdeg : p.totalDegree ≤ t) (htℓ : t ≤ ℓ) (hE : E p ≠ 0) : PseudoExpectation σ (ℓ - t) where
  toLinearMap := (E p)⁻¹ • (E.toLinearMap ∘ₗ LinearMap.mulLeft ℝ p)
  map_one' := by
    change (E p)⁻¹ * E (p * 1) = 1
    rw [mul_one, inv_mul_cancel₀ hE]
  isPosSemidef := (E.isPosSemidef.comp_mulLeft hp hdeg (by omega)).smul
    (inv_nonneg.2 (E.pos_of_isSumSq hp (hdeg.trans htℓ) hE).le)

@[simp] theorem reweight_apply (t : ℕ) (p : MvPolynomial σ ℝ) (hp : IsSumSq p)
    (hdeg : p.totalDegree ≤ t) (htℓ : t ≤ ℓ) (hE : E p ≠ 0) (f : MvPolynomial σ ℝ) :
    E.reweight t p hp hdeg htℓ hE f = E (p * f) / E p := by
  change (E p)⁻¹ * E (p * f) = _
  rw [div_eq_inv_mul]

variable {E}

/-- The reweighting still satisfies every system that `Ẽ` satisfies.

Extends [BKS15, Lemma 3.2] (the reweighting is a pseudo-expectation of degree `ℓ - deg p`, for
`deg p < ℓ`), [BKS17, §3, after Definition 3.1], and [BK20, Fact 3.13] (both state without proof
that it satisfies the systems that `Ẽ` satisfies, the first for single constraints): a proof
that it does. -/
theorem Satisfies.reweight {t : ℕ} {p : MvPolynomial σ ℝ} {hp : IsSumSq p}
    {hdeg : p.totalDegree ≤ t} {htℓ : t ≤ ℓ} {hE : E p ≠ 0} {A : System σ}
    (hA : E.Satisfies A) : (E.reweight t p hp hdeg htℓ hE).Satisfies A := by
  refine ⟨fun S hS s hs hd ↦ ?_, fun h hh r hd ↦ ?_⟩
  · rw [reweight_apply, ← mul_assoc]
    refine div_nonneg (hA.1 S hS (p * s) (hp.mul hs) ?_)
      (E.pos_of_isSumSq hp (hdeg.trans htℓ) hE).le
    have := totalDegree_mul p s
    omega
  · rw [reweight_apply, ← mul_assoc, hA.2 h hh (p * r) ?_, zero_div]
    have := totalDegree_mul p r
    omega

/-- If `Ẽ` satisfies a system up to `η ≥ 0`, then the reweighting by `p` satisfies it up to
`η ‖p‖₁ / Ẽ p`.

No SoS source found; for satisfaction up to an error, the error is rescaled by `‖p‖₁ / Ẽ p`, as
`‖p s‖₂ ≤ ‖p‖₁ ‖s‖₂`. -/
theorem ApproxSatisfies.reweight {t : ℕ} {p : MvPolynomial σ ℝ} {hp : IsSumSq p}
    {hdeg : p.totalDegree ≤ t} {htℓ : t ≤ ℓ} {hE : E p ≠ 0} {A : System σ} {η : ℝ} (hη : 0 ≤ η)
    (hA : E.ApproxSatisfies A η) :
    (E.reweight t p hp hdeg htℓ hE).ApproxSatisfies A (η * coeffNorm1 p / E p) := by
  have hpos := E.pos_of_isSumSq hp (hdeg.trans htℓ) hE
  refine ⟨fun S hS s hs hd ↦ ?_, fun h hh r hd ↦ ?_⟩
  · rw [reweight_apply, ← mul_assoc]
    have key := hA.1 S hS (p * s) (hp.mul hs) (by have := totalDegree_mul p s; omega)
    calc -(η * coeffNorm1 p / E p * coeffNorm s * ∏ q ∈ S, coeffNorm q)
        = -(η * (coeffNorm s * coeffNorm1 p) * ∏ q ∈ S, coeffNorm q) / E p := by ring
      _ ≤ -(η * coeffNorm (p * s) * ∏ q ∈ S, coeffNorm q) / E p := by
          rw [mul_comm p]
          gcongr
          exact coeffNorm_mul_le_coeffNorm_mul_coeffNorm1 s p
      _ ≤ E (p * s * ∏ q ∈ S, q) / E p := by gcongr
  · rw [reweight_apply, ← mul_assoc, abs_div, abs_of_pos hpos]
    have key := hA.2 h hh (p * r) (by have := totalDegree_mul p r; omega)
    calc |E (p * r * h)| / E p ≤ η * coeffNorm (p * r) * coeffNorm h / E p := by gcongr
      _ ≤ η * (coeffNorm r * coeffNorm1 p) * coeffNorm h / E p := by
          rw [mul_comm p]
          gcongr
          exact coeffNorm_mul_le_coeffNorm_mul_coeffNorm1 r p
      _ = η * coeffNorm1 p / E p * coeffNorm r * coeffNorm h := by ring

/-! ### Substitution -/

section Subst

variable {τ : Type*} (E)

/-- **Substitution**: for polynomials `φ j` in `x` of degree at most `e`, the functional
`f ↦ Ẽ f(φ)` on polynomials in the indeterminates `τ` is a pseudo-expectation of every degree `ℓ'`
with `e ℓ' ≤ ℓ`. -/
noncomputable def subst (φ : τ → MvPolynomial σ ℝ) {e ℓ' : ℕ} (hφ : ∀ j, (φ j).totalDegree ≤ e)
    (hℓ : e * ℓ' ≤ ℓ) : PseudoExpectation τ ℓ' where
  toLinearMap := E.toLinearMap ∘ₗ (aeval φ).toLinearMap
  map_one' := by
    change E.toLinearMap (aeval φ 1) = 1
    rw [_root_.map_one]
    exact E.map_one'
  isPosSemidef g hg := by
    change 0 ≤ E.toLinearMap (aeval φ (g * g))
    rw [_root_.map_mul]
    refine E.isPosSemidef _ ?_
    have hdeg := MvPolynomial.totalDegree_aeval_le g fun i _ ↦ hφ i
    calc 2 * (aeval φ g).totalDegree ≤ 2 * g.totalDegree * e := by
          rw [mul_assoc]
          exact Nat.mul_le_mul_left 2 hdeg
      _ ≤ ℓ' * e := Nat.mul_le_mul_right e hg
      _ ≤ ℓ := by
          rw [mul_comm]
          exact hℓ

@[simp] theorem subst_apply (φ : τ → MvPolynomial σ ℝ) {e ℓ' : ℕ}
    (hφ : ∀ j, (φ j).totalDegree ≤ e) (hℓ : e * ℓ' ≤ ℓ) (f : MvPolynomial τ ℝ) :
    E.subst φ hφ hℓ f = E (aeval φ f) :=
  rfl

variable {E}

/-- A sum of squares `s` times a product `∏_{i ∈ S} f i` is a sum of squares `s'` times the product
of the members of a Finset `T` of values of `f` on `S`, with `deg s' + ∑_{q ∈ T} deg q` at most
`deg s + ∑_{i ∈ S} deg (f i)`: repeated values `f i = f j` contribute squares to `s'`. -/
private theorem exists_isSumSq_mul_prod_eq {ι : Type*} (S : Finset ι)
    (f : ι → MvPolynomial σ ℝ) {s : MvPolynomial σ ℝ} (hs : IsSumSq s) :
    ∃ T : Finset (MvPolynomial σ ℝ), (T : Set (MvPolynomial σ ℝ)) ⊆ f '' S ∧
      ∃ s' : MvPolynomial σ ℝ, IsSumSq s' ∧ s * ∏ i ∈ S, f i = s' * ∏ q ∈ T, q ∧
        s'.totalDegree + ∑ q ∈ T, q.totalDegree ≤ s.totalDegree + ∑ i ∈ S, (f i).totalDegree := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, by simp, s, hs, by simp, by simp⟩
  | insert a S ha ih =>
    obtain ⟨T, hT, s', hs', heq, hdeg⟩ := ih
    have hTa : (T : Set (MvPolynomial σ ℝ)) ⊆ f '' ↑(insert a S) :=
      hT.trans (Set.image_mono (Finset.coe_subset.2 (Finset.subset_insert a S)))
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    by_cases hm : f a ∈ T
    · have hprod := Finset.mul_prod_erase T (fun q ↦ q) hm
      have hsum := Finset.add_sum_erase T totalDegree hm
      refine ⟨T.erase (f a), (Finset.coe_subset.2 (T.erase_subset _)).trans hTa,
        s' * (f a * f a), hs'.mul (IsSumSq.mul_self _), ?_, ?_⟩
      · rw [← hprod] at heq
        linear_combination f a * heq
      · have h1 := totalDegree_mul s' (f a * f a)
        have h2 := totalDegree_mul (f a) (f a)
        omega
    · refine ⟨insert (f a) T, ?_, s', hs', ?_, ?_⟩
      · rw [Finset.coe_insert, Finset.coe_insert, Set.image_insert_eq]
        exact Set.insert_subset_insert hT
      · rw [Finset.prod_insert hm]
        linear_combination f a * heq
      · rw [Finset.sum_insert hm]
        omega

/-- If `Ẽ` satisfies the substituted system `A[φ]`, the substitution `f ↦ Ẽ f(φ)` satisfies
`A`.

Extends [BBHKSZ12, Fact A.2] (stated without proof: for polynomials `P_v` of degree at most `k`, one
for each `v ∈ U`, and a pseudo-expectation of degree `d` over `ℝ^U`, `Q ↦ Ẽ Q((P_v)_{v ∈ U})` is a
pseudo-expectation of degree `d/k` over `ℝ^U`): a proof, for polynomials in any other set of
variables, and satisfaction: the substitution satisfies `𝒜` when `Ẽ` satisfies `𝒜[φ]`. -/
theorem Satisfies.subst {A : System τ} {φ : τ → MvPolynomial σ ℝ} {e ℓ' : ℕ}
    {hφ : ∀ j, (φ j).totalDegree ≤ e} {hℓ : e * ℓ' ≤ ℓ} (hE : E.Satisfies (A.map φ)) :
    (E.subst φ hφ hℓ).Satisfies A := by
  have hdeg : ∀ f : MvPolynomial τ ℝ, (aeval φ f).totalDegree ≤ f.totalDegree * e :=
    fun f ↦ totalDegree_aeval_le f fun i _ ↦ hφ i
  have hℓ' : ℓ' * e ≤ ℓ := by
    rw [mul_comm]
    exact hℓ
  refine ⟨fun S hS s hs hd ↦ ?_, fun h hh r hd ↦ ?_⟩
  · obtain ⟨T, hT, s', hs', heq, hdT⟩ :=
      exists_isSumSq_mul_prod_eq S (aeval φ) (hs.map (aeval φ))
    rw [subst_apply, map_mul, map_prod, heq]
    refine hE.1 T (hT.trans (Set.image_mono hS)) s' hs' (hdT.trans ?_)
    calc (aeval φ s).totalDegree + ∑ p ∈ S, (aeval φ p).totalDegree
        ≤ s.totalDegree * e + ∑ p ∈ S, p.totalDegree * e :=
          add_le_add (hdeg s) (Finset.sum_le_sum fun p _ ↦ hdeg p)
      _ = (s.totalDegree + ∑ p ∈ S, p.totalDegree) * e := by rw [add_mul, Finset.sum_mul]
      _ ≤ ℓ := (Nat.mul_le_mul_right e hd).trans hℓ'
  · rw [subst_apply, map_mul, hE.2 _ ⟨h, hh, rfl⟩ _ ?_]
    calc (aeval φ r).totalDegree + (aeval φ h).totalDegree
        ≤ r.totalDegree * e + h.totalDegree * e := add_le_add (hdeg r) (hdeg h)
      _ = (r.totalDegree + h.totalDegree) * e := (add_mul _ _ _).symm
      _ ≤ ℓ := (Nat.mul_le_mul_right e hd).trans hℓ'

end Subst

end PseudoExpectation

end SoS
