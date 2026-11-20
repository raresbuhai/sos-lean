module

public import SumOfSquares.Facts
public import SumOfSquares.Gram
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Conditioning pseudo-expectations on the sphere: basic notions

Pseudo-expectations `L` in the indeterminates `v = (vᵢ)_{i ∈ ι}` on the sphere `s = ‖v‖² = 1`
(`SoS.sphereSystem`), and their finite mixture decompositions.

* Polynomials of matrices and vectors: the quadratic form `SoS.Conditioning.quadForm B = vᵀ B v`,
  the linear form `SoS.Conditioning.linForm c = ⟨c, v⟩`, and the symmetric part
  `SoS.Conditioning.symmPart B = (B + Bᵀ)/2`, with `quadForm (symmPart B) = quadForm B`.
* Pseudo-moments: the mean `L.mean = L v`, the second moment `L.secondMoment = L v vᵀ`, the
  covariance `L.cov = M - μ μᵀ`, the variance `L.var f = L (f²) - (L f)²`, and the weighted
  variance `L.weightedVar r f = L (r f²) - L (r f)² / L r`. For `ℓ ≥ 2`, `M ⪰ 0` and `Σ ⪰ 0`; on
  the sphere `Tr M = 1` and `Tr Σ = 1 - ‖μ‖² ≤ 1`.
* Sphere reductions: `L ((s - 1) r) = 0` and `L (s^j f) = L f` within the degree.
* **Zero factors** (`apply_mul_eq_zero_of_isSumSq`, `apply_mul_eq_zero_of_apply_sq_eq_zero`): a sum
  of squares `r` of degree `≤ a` with `L r = 0` has `L (r f) = 0` for `a + deg f ≤ 2 ⌊ℓ/2⌋`; a
  linear `h` with `L (h²) = 0` has `L (h f) = 0` for `deg f + 1 ≤ 2 ⌊ℓ/2⌋`.
* **Range restriction** (`apply_aeval_eq_of_apply_sq_eq_zero`): if every coordinate of `v - A v`
  is a kernel direction of `L`, then `L (F (A v)) = L (F v)` for `deg F ≤ 2 ⌊ℓ/2⌋`.
* **Mixtures** (`SoS.PseudoExpectation.Mixture L ℓ'`): weights `pᵢ ≥ 0` with `∑ pᵢ = 1` and
  sphere pseudo-expectations `Lᵢ` of degree `ℓ'` with `∑ pᵢ Lᵢ f = L f` for `deg f ≤ ℓ'`. They
  restrict to lower degrees (`Mixture.mono`), compose with product weights
  (`Mixture.exists_comp`), average the mean and second moment (`Mixture.mean_eq`,
  `Mixture.secondMoment_eq`), split the covariance into within and between parts
  (`Mixture.cov_eq`), and do not increase the variance on average (`Mixture.sum_mul_var_le`).
* **Partitions** (`exists_mixture_of_partition`): sums of squares `r_j` of degree `≤ a` with
  `∑ r_j = 1 + (s - 1) h` give a mixture of degree `ℓ'` for `a + ℓ' ≤ 2 ⌊ℓ/2⌋`, with weights
  `L r_j` and children `f ↦ L (r_j f) / L r_j`, over the `j` with `L r_j > 0`.

**Proof sketch.** Write `T = ⌊ℓ/2⌋`. Zero factors: if `L (g²) = 0` and `deg g < T`, then
`∑ᵢ L ((g vᵢ)²) = L (g² s) = L (g²) = 0`, so every `L ((g vᵢ)²)` vanishes. Hence, peeling off one
variable at a time, `L (g vᵐ) = 0` for every monomial `vᵐ` with `|m| + deg g ≤ 2T`, by
Cauchy–Schwarz once `|m| ≤ T`. A sum of squares `r = ∑ qₖ²` of degree `≤ a` has `2 deg qₖ ≤ a`
(no cancellation of leading terms), and `L r = 0` forces `L (qₖ²) = 0`. For odd `ℓ` the top degree
is not controlled, whence `2T`. Range restriction: replacing the variables of a monomial one at a
time by the coordinates of `A v` changes it by terms `(vₐ - (A v)ₐ) g` with `deg g < 2T`, which
vanish by the linear case. Partitions: the children are reweightings
(`SoS.PseudoExpectation.reweight`), zero weights drop out by zero factors, and `∑ pᵢ Lᵢ f = L f`
is `L ((s - 1) h f) = 0`, within the degree since `deg h + deg (s - 1) = deg ((s - 1) h) ≤ a`
(real polynomials have no zero divisors). The mixture facts are linearity, and
`∑ pᵢ xᵢ² - (∑ pᵢ xᵢ)² = ∑ pᵢ (xᵢ - x̄)² ≥ 0`.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset Matrix

namespace Conditioning

variable {ι : Type*} [Fintype ι]

/-- The quadratic form `vᵀ B v = ∑ₐ ∑_b B_{ab} vₐ v_b` of a matrix `B`, as a polynomial. -/
noncomputable def quadForm (B : Matrix ι ι ℝ) : MvPolynomial ι ℝ :=
  ∑ a, ∑ b, C (B a b) * X a * X b

/-- The linear form `⟨c, v⟩ = ∑ₐ cₐ vₐ`, as a polynomial. -/
noncomputable def linForm (c : ι → ℝ) : MvPolynomial ι ℝ := ∑ a, C (c a) * X a

/-- The symmetric part `(B + Bᵀ)/2` of a matrix. -/
noncomputable def symmPart {κ : Type*} (B : Matrix κ κ ℝ) : Matrix κ κ ℝ := (2⁻¹ : ℝ) • (B + Bᵀ)

/-- The symmetric part is symmetric. -/
theorem isSymm_symmPart {κ : Type*} (B : Matrix κ κ ℝ) : (symmPart B).IsSymm := by
  rw [symmPart, Matrix.IsSymm, transpose_smul, transpose_add, transpose_transpose, add_comm]

/-- A quadratic form only depends on the symmetric part. -/
theorem quadForm_symmPart (B : Matrix ι ι ℝ) : quadForm (symmPart B) = quadForm B := by
  have hT : ∑ a, ∑ b, C (B b a) * X a * X b = quadForm B := by
    rw [quadForm, Finset.sum_comm]
    exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring
  calc quadForm (symmPart B)
      = C 2⁻¹ * quadForm B + C 2⁻¹ * ∑ a, ∑ b, C (B b a) * X a * X b := by
        simp only [quadForm, symmPart, Matrix.smul_apply, Matrix.add_apply,
          Matrix.transpose_apply, smul_eq_mul,
          mul_sum, ← sum_add_distrib, map_mul, map_add]
        exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring
    _ = quadForm B := by
        rw [hT, ← add_mul, ← C_add]
        norm_num

/-- `quadForm` is additive. -/
theorem quadForm_add (B B' : Matrix ι ι ℝ) : quadForm (B + B') = quadForm B + quadForm B' := by
  simp only [quadForm, Matrix.add_apply, map_add, add_mul, sum_add_distrib]

/-- `quadForm` commutes with subtraction. -/
theorem quadForm_sub (B B' : Matrix ι ι ℝ) : quadForm (B - B') = quadForm B - quadForm B' := by
  simp only [quadForm, Matrix.sub_apply, map_sub, sub_mul, sum_sub_distrib]

/-- `vᵀ (c B) v = c vᵀ B v`. -/
theorem quadForm_smul (c : ℝ) (B : Matrix ι ι ℝ) : quadForm (c • B) = C c * quadForm B := by
  simp only [quadForm, Matrix.smul_apply, smul_eq_mul, map_mul, mul_sum, mul_assoc]

/-- `vᵀ I v = ‖v‖²`. -/
theorem quadForm_one [DecidableEq ι] : quadForm (1 : Matrix ι ι ℝ) = ∑ i, X i ^ 2 := by
  simp [quadForm, Matrix.one_apply, sq, apply_ite C, ite_mul]

/-- `vᵀ (c cᵀ) v = ⟨c, v⟩²`. -/
theorem quadForm_vecMulVec (c : ι → ℝ) : quadForm (vecMulVec c c) = linForm c ^ 2 := by
  rw [quadForm, linForm, sq, sum_mul_sum]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.vecMulVec_apply, map_mul]
  ring

/-- The quadratic form at a point `x` is `xᵀ B x`. -/
theorem eval_quadForm (B : Matrix ι ι ℝ) (x : ι → ℝ) : eval x (quadForm B) = x ⬝ᵥ (B *ᵥ x) := by
  simp only [quadForm, map_sum, map_mul, eval_C, eval_X, dotProduct, mulVec, mul_sum]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring

/-- The linear form at a point `x` is `⟨c, x⟩`. -/
theorem eval_linForm (c x : ι → ℝ) : eval x (linForm c) = c ⬝ᵥ x := by
  simp [linForm, dotProduct]

/-- A quadratic form has degree at most `2`. -/
theorem totalDegree_quadForm_le (B : Matrix ι ι ℝ) : (quadForm B).totalDegree ≤ 2 :=
  totalDegree_finsetSum_le fun a _ ↦ totalDegree_finsetSum_le fun b _ ↦
    totalDegree_mul_le_of_le (totalDegree_mul_le_of_le (totalDegree_C _).le (totalDegree_X a).le)
      (totalDegree_X b).le

/-- A linear form has degree at most `1`. -/
theorem totalDegree_linForm_le (c : ι → ℝ) : (linForm c).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun a _ ↦ (totalDegree_C_mul_le _ _).trans (totalDegree_X a).le

/-- The quadratic form of a positive semidefinite matrix is a sum of squares. -/
theorem isSumSq_quadForm {B : Matrix ι ι ℝ} (hB : B.PosSemidef) : IsSumSq (quadForm B) :=
  isSumSq_quad_form hB

end Conditioning

namespace PseudoExpectation

open Conditioning

variable {ι : Type*} {ℓ : ℕ}

/-- Satisfaction passes to the restriction to a lower degree. -/
theorem Satisfies.mono {E : PseudoExpectation ι ℓ} {A : System ι} (hE : E.Satisfies A)
    {ℓ' : ℕ} (h : ℓ' ≤ ℓ) : (E.mono h).Satisfies A :=
  ⟨fun S hS s hs hd ↦ hE.1 S hS s hs (hd.trans h), fun g hg r hd ↦ hE.2 g hg r (hd.trans h)⟩

variable (L : PseudoExpectation ι ℓ)

/-! ### Pseudo-moments -/

/-- The pseudo-mean `μ = L v`. -/
noncomputable def mean : ι → ℝ := fun a ↦ L (X a)

/-- The pseudo-second moment `M = L v vᵀ`. -/
noncomputable def secondMoment : Matrix ι ι ℝ := Matrix.of fun a b ↦ L (X a * X b)

/-- The pseudo-covariance `Σ = M - μ μᵀ`. -/
noncomputable def cov : Matrix ι ι ℝ := L.secondMoment - vecMulVec L.mean L.mean

/-- The pseudo-variance `L (f²) - (L f)²`. -/
noncomputable def var (f : MvPolynomial ι ℝ) : ℝ := L (f ^ 2) - L f ^ 2

/-- The weighted variance `L (r f²) - L (r f)² / L r`: for a sum of squares `r` with `L r > 0`,
`L r` times the variance of `f` under the reweighting `g ↦ L (r g) / L r`
(`SoS.PseudoExpectation.weightedVar_eq_mul_var`). -/
noncomputable def weightedVar (r f : MvPolynomial ι ℝ) : ℝ := L (r * f ^ 2) - L (r * f) ^ 2 / L r

/-- The variance is nonnegative for `2 deg f ≤ ℓ`. -/
theorem var_nonneg {f : MvPolynomial ι ℝ} (hf : 2 * f.totalDegree ≤ ℓ) : 0 ≤ L.var f := by
  have h := L.sq_apply_mul_le hf (g := 1) (by simp)
  rw [mul_one, mul_one, map_one, mul_one] at h
  rw [var, sq f]
  linarith

/-- A pseudo-expectation `L'` given by reweighting `L` by `r` has `L r · Var_{L'} f` equal to the
weighted variance. -/
theorem weightedVar_eq_mul_var {ℓ' : ℕ} {L' : PseudoExpectation ι ℓ'} {r : MvPolynomial ι ℝ}
    (hr : 0 < L r) (hL' : ∀ g, L' g = L (r * g) / L r) (f : MvPolynomial ι ℝ) :
    L.weightedVar r f = L r * L'.var f := by
  simp only [weightedVar, var, hL']
  field_simp

/-- `L ((∑ᵢ cᵢ vᵢ)²) = ∑ᵢ ∑ⱼ cᵢ L (vᵢ vⱼ) cⱼ`. -/
private theorem apply_sum_C_mul_X_sq (S : Finset ι) (c : ι → ℝ) :
    L ((∑ i ∈ S, C (c i) * X i) ^ 2) = ∑ i ∈ S, ∑ j ∈ S, c i * L (X i * X j) * c j := by
  rw [sq, sum_mul_sum, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [show C (c i) * X i * (C (c j) * X j) = C (c i * c j) * (X i * X j) by rw [map_mul]; ring,
    map_C_mul]
  ring

/-- `L (∑ᵢ cᵢ vᵢ) = ∑ᵢ cᵢ μᵢ`. -/
private theorem apply_sum_C_mul_X (S : Finset ι) (c : ι → ℝ) :
    L (∑ i ∈ S, C (c i) * X i) = ∑ i ∈ S, c i * L.mean i := by
  simp [map_sum, mean]

private theorem totalDegree_sum_C_mul_X_le (S : Finset ι) (c : ι → ℝ) :
    (∑ i ∈ S, C (c i) * X i : MvPolynomial ι ℝ).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun i _ ↦ (totalDegree_C_mul_le _ _).trans (totalDegree_X i).le

/-- `M ⪰ 0` for `ℓ ≥ 2`. -/
theorem posSemidef_secondMoment (hℓ : 2 ≤ ℓ) : L.secondMoment.PosSemidef := by
  refine ⟨IsHermitian.ext fun a b ↦ ?_, fun x ↦ ?_⟩
  · simp [secondMoment, mul_comm]
  · have h := L.map_mul_self_nonneg (f := ∑ i ∈ x.support, C (x i) * X i)
      (by have := totalDegree_sum_C_mul_X_le x.support x; omega)
    rw [← sq, apply_sum_C_mul_X_sq] at h
    simpa [Finsupp.sum, secondMoment] using h

/-- `Σ ⪰ 0` for `ℓ ≥ 2`. -/
theorem posSemidef_cov (hℓ : 2 ≤ ℓ) : L.cov.PosSemidef := by
  refine ⟨IsHermitian.ext fun a b ↦ ?_, fun x ↦ ?_⟩
  · simp [cov, secondMoment, Matrix.vecMulVec_apply, mul_comm]
  · have h := L.var_nonneg (f := ∑ i ∈ x.support, C (x i) * X i)
      (by have := totalDegree_sum_C_mul_X_le x.support x; omega)
    rw [var, apply_sum_C_mul_X_sq, apply_sum_C_mul_X, sq, sum_mul_sum, ← sum_sub_distrib] at h
    convert h using 1
    simp only [Finsupp.sum, star_trivial]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [cov, secondMoment, Matrix.sub_apply, Matrix.of_apply, Matrix.vecMulVec_apply]
    ring

/-- Cauchy–Schwarz: `L (g²) = 0` gives `L (g q) = 0` for `2 deg g ≤ ℓ` and `2 deg q ≤ ℓ`. -/
private theorem apply_mul_eq_zero_of_mul_self {g q : MvPolynomial ι ℝ}
    (hg : 2 * g.totalDegree ≤ ℓ) (hq : 2 * q.totalDegree ≤ ℓ) (h0 : L (g * g) = 0) :
    L (g * q) = 0 := by
  have h := L.sq_apply_mul_le hg hq
  rw [h0, zero_mul] at h
  exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h (sq_nonneg _))

/-- A nonzero monomial exponent is `eᵢ + m'`. -/
private theorem exists_eq_single_add {m : ι →₀ ℕ} (hm : m ≠ 0) :
    ∃ i m', m = Finsupp.single i 1 + m' ∧ m'.degree + 1 = m.degree := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hm
  have hle : Finsupp.single i 1 ≤ m :=
    Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi))
  have hm' : m = Finsupp.single i 1 + (m - Finsupp.single i 1) := (add_tsub_cancel_of_le hle).symm
  refine ⟨i, m - Finsupp.single i 1, hm', ?_⟩
  conv_rhs => rw [hm']
  rw [map_add, Finsupp.degree_single, add_comm]

variable [Fintype ι]

/-- `L ⟨c, v⟩ = ⟨c, μ⟩`. -/
theorem apply_linForm (c : ι → ℝ) : L (linForm c) = c ⬝ᵥ L.mean := by
  rw [linForm, apply_sum_C_mul_X]
  rfl

/-- `L (vᵀ B v) = Tr (B M)`. -/
theorem apply_quadForm (B : Matrix ι ι ℝ) : L (quadForm B) = (B * L.secondMoment).trace := by
  simp only [quadForm, map_sum, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, secondMoment,
    Matrix.of_apply]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  rw [mul_assoc, map_C_mul, mul_comm (X a)]

/-- `Var_L ⟨c, v⟩ = cᵀ Σ c`. -/
theorem var_linForm (c : ι → ℝ) : L.var (linForm c) = c ⬝ᵥ (L.cov *ᵥ c) := by
  rw [var, linForm, apply_sum_C_mul_X_sq, apply_sum_C_mul_X, sq, sum_mul_sum, ← sum_sub_distrib]
  simp only [dotProduct, mulVec, mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun b _ ↦ ?_
  simp only [cov, secondMoment, Matrix.sub_apply, Matrix.of_apply, Matrix.vecMulVec_apply]
  ring

/-! ### Sphere reductions -/

variable {L}

/-- `L ((‖v‖² - 1) r) = 0` for `deg r + 2 ≤ ℓ`. -/
theorem apply_mul_sum_X_sq_sub_one (hL : L.Satisfies (sphereSystem ι)) {r : MvPolynomial ι ℝ}
    (hr : r.totalDegree + 2 ≤ ℓ) : L (r * (∑ i, X i ^ 2 - 1)) = 0 :=
  hL.2 _ (by simp [sphereSystem]) r
    ((Nat.add_le_add_left totalDegree_sum_X_sq_sub_one_le _).trans hr)

/-- `L (‖v‖^{2j} f) = L f` for `2 j + deg f ≤ ℓ`. -/
theorem apply_sum_X_sq_pow_mul (hL : L.Satisfies (sphereSystem ι)) (j : ℕ)
    {f : MvPolynomial ι ℝ} (hf : 2 * j + f.totalDegree ≤ ℓ) :
    L ((∑ i, X i ^ 2) ^ j * f) = L f := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hd : ((∑ i, X i ^ 2) ^ j * f).totalDegree ≤ j * 2 + f.totalDegree :=
      totalDegree_mul_le_of_le (totalDegree_pow_le_of_le j totalDegree_sum_X_sq_le) le_rfl
    have h0 := apply_mul_sum_X_sq_sub_one hL (r := (∑ i, X i ^ 2) ^ j * f) (by omega)
    rw [← ih (by omega), show (∑ i, X i ^ 2) ^ (j + 1) * f = (∑ i, X i ^ 2) ^ j * f +
      (∑ i, X i ^ 2) ^ j * f * (∑ i, X i ^ 2 - 1) by ring, map_add, h0, add_zero]

/-- `Tr M = 1`. -/
theorem trace_secondMoment (hL : L.Satisfies (sphereSystem ι)) (hℓ : 2 ≤ ℓ) :
    L.secondMoment.trace = 1 := by
  have h := apply_sum_X_sq_pow_mul hL 1 (f := 1) (by simpa using hℓ)
  rw [pow_one, mul_one, map_one, map_sum] at h
  simpa [Matrix.trace, secondMoment, sq] using h

/-- `Tr Σ = 1 - ‖μ‖²`. -/
theorem trace_cov (hL : L.Satisfies (sphereSystem ι)) (hℓ : 2 ≤ ℓ) :
    L.cov.trace = 1 - ∑ i, L.mean i ^ 2 := by
  rw [cov, trace_sub, trace_secondMoment hL hℓ]
  simp [Matrix.trace, Matrix.vecMulVec_apply, sq]

/-- `‖μ‖² ≤ 1`. -/
theorem sum_mean_sq_le_one (hL : L.Satisfies (sphereSystem ι)) (hℓ : 2 ≤ ℓ) :
    ∑ i, L.mean i ^ 2 ≤ 1 := by
  have := (L.posSemidef_cov hℓ).trace_nonneg
  rw [trace_cov hL hℓ] at this
  linarith

/-- `Tr Σ ≤ 1`. -/
theorem trace_cov_le_one (hL : L.Satisfies (sphereSystem ι)) (hℓ : 2 ≤ ℓ) :
    L.cov.trace ≤ 1 := by
  rw [trace_cov hL hℓ]
  have := sum_nonneg fun i (_ : i ∈ univ) ↦ sq_nonneg (L.mean i)
  linarith

/-! ### Zero factors and range restriction -/

/-- Raising the degree of a kernel element: `L (g²) = 0` with `deg g < ⌊ℓ/2⌋` gives
`L ((g vᵢ)²) = 0`. -/
private theorem apply_mul_X_mul_self_eq_zero (hL : L.Satisfies (sphereSystem ι))
    {g : MvPolynomial ι ℝ} {d : ℕ} (hg : g.totalDegree ≤ d) (hd : d + 1 ≤ ℓ / 2)
    (h0 : L (g * g) = 0) (i : ι) : L (g * X i * (g * X i)) = 0 := by
  have hdeg : ∀ j, 2 * (g * X j).totalDegree ≤ ℓ := fun j ↦ by
    have := totalDegree_mul_le_of_le hg (totalDegree_X j).le
    omega
  have hsum : ∑ j, L (g * X j * (g * X j)) = 0 := by
    have hs : ∑ j, g * X j * (g * X j) = g * g + g * g * (∑ j, X j ^ 2 - 1) := by
      rw [show g * g + g * g * (∑ j, X j ^ 2 - 1) = g * g * ∑ j, X j ^ 2 by ring, mul_sum]
      exact sum_congr rfl fun j _ ↦ by ring
    have := totalDegree_mul_le_of_le hg hg
    rw [← map_sum, hs, map_add, h0, apply_mul_sum_X_sq_sub_one hL (by omega), add_zero]
  exact (sum_eq_zero_iff_of_nonneg fun j _ ↦ L.map_mul_self_nonneg (hdeg j)).1 hsum i
    (mem_univ i)

/-- Zero factors at a monomial, by induction on `⌊ℓ/2⌋ - d`: `L (g²) = 0` with `deg g ≤ d`
gives `L (g vᵐ) = 0` for `|m| + d ≤ 2 ⌊ℓ/2⌋`. -/
private theorem apply_mul_monomial_eq_zero (hL : L.Satisfies (sphereSystem ι)) (k : ℕ) :
    ∀ d, d + k = ℓ / 2 → ∀ g : MvPolynomial ι ℝ, g.totalDegree ≤ d → L (g * g) = 0 →
      ∀ m : ι →₀ ℕ, m.degree + d ≤ 2 * (ℓ / 2) → L (g * monomial m 1) = 0 := by
  have hℓ : 2 * (ℓ / 2) ≤ ℓ := Nat.mul_div_le ℓ 2
  induction k with
  | zero =>
    intro d hd g hg h0 m hm
    refine apply_mul_eq_zero_of_mul_self L (by omega) ?_ h0
    rw [totalDegree_monomial_one]
    omega
  | succ k ih =>
    intro d hd g hg h0 m hm
    by_cases hmT : m.degree ≤ ℓ / 2
    · refine apply_mul_eq_zero_of_mul_self L (by omega) ?_ h0
      rw [totalDegree_monomial_one]
      omega
    · obtain ⟨i, m', rfl, hdeg⟩ := exists_eq_single_add (m := m) (by rintro rfl; simp at hmT)
      rw [monomial_single_add, pow_one, ← mul_assoc]
      exact ih (d + 1) (by omega) (g * X i) (totalDegree_mul_le_of_le hg (totalDegree_X i).le)
        (apply_mul_X_mul_self_eq_zero hL hg (by omega) h0 i) m' (by omega)

/-- Zero factors: `L (g²) = 0` with `deg g ≤ d ≤ ⌊ℓ/2⌋` gives `L (g q) = 0` for
`deg q + d ≤ 2 ⌊ℓ/2⌋`. -/
private theorem apply_mul_eq_zero_aux (hL : L.Satisfies (sphereSystem ι)) {g : MvPolynomial ι ℝ}
    {d : ℕ} (hg : g.totalDegree ≤ d) (hd : d ≤ ℓ / 2) (h0 : L (g * g) = 0)
    {q : MvPolynomial ι ℝ} (hq : q.totalDegree + d ≤ 2 * (ℓ / 2)) : L (g * q) = 0 := by
  conv_lhs => rw [q.as_sum, mul_sum, map_sum]
  refine sum_eq_zero fun m hm ↦ ?_
  have hmq : m.degree ≤ q.totalDegree := le_totalDegree hm
  rw [show monomial m (q.coeff m) = C (q.coeff m) * monomial m 1 by rw [C_mul_monomial, mul_one],
    mul_left_comm, map_C_mul,
    apply_mul_monomial_eq_zero hL (ℓ / 2 - d) d (by omega) g hg h0 m (by omega), mul_zero]

/-- **Zero factors**: a sum of squares `r` of degree at most `a` with `L r = 0` has `L (r f) = 0`
for `a + deg f ≤ 2 ⌊ℓ/2⌋`. -/
theorem apply_mul_eq_zero_of_isSumSq (hL : L.Satisfies (sphereSystem ι))
    {r : MvPolynomial ι ℝ} (hr : IsSumSq r) {a : ℕ} (hra : r.totalDegree ≤ a) (h0 : L r = 0)
    {f : MvPolynomial ι ℝ} (hf : a + f.totalDegree ≤ 2 * (ℓ / 2)) : L (r * f) = 0 := by
  obtain ⟨l, rfl, hl⟩ := IsSumSq.exists_list_of_totalDegree_le hr hra
  have hℓ : 2 * (ℓ / 2) ≤ ℓ := Nat.mul_div_le ℓ 2
  have hq : ∀ q ∈ l, L (q * q) = 0 := by
    rw [map_list_sum, List.map_map] at h0
    intro q hq
    refine List.all_zero_of_le_zero_le_of_sum_eq_zero (fun x hx ↦ ?_) h0 (List.mem_map_of_mem hq)
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hx
    exact L.map_mul_self_nonneg (by have := hl q' hq'; omega)
  rw [← List.sum_map_mul_right, map_list_sum, List.map_map]
  refine List.sum_eq_zero fun x hx ↦ ?_
  obtain ⟨q, hqm, rfl⟩ := List.mem_map.1 hx
  have h1 := hl q hqm
  have h2 := totalDegree_mul q f
  simp only [Function.comp_apply, mul_assoc]
  exact apply_mul_eq_zero_aux hL le_rfl (by omega) (hq q hqm) (by omega)

/-- **Zero factors, linear case**: a polynomial `h` of degree at most one with `L (h²) = 0` has
`L (h f) = 0` for `deg f + 1 ≤ 2 ⌊ℓ/2⌋`. -/
theorem apply_mul_eq_zero_of_apply_sq_eq_zero (hL : L.Satisfies (sphereSystem ι))
    {h : MvPolynomial ι ℝ} (hh : h.totalDegree ≤ 1) (h0 : L (h ^ 2) = 0)
    {f : MvPolynomial ι ℝ} (hf : f.totalDegree + 1 ≤ 2 * (ℓ / 2)) : L (h * f) = 0 := by
  rw [sq] at h0
  exact apply_mul_eq_zero_aux hL hh (by omega) h0 hf

/-- Range restriction at a monomial, by induction on its degree `n`. -/
private theorem apply_mul_aeval_monomial (hL : L.Satisfies (sphereSystem ι)) (A : Matrix ι ι ℝ)
    (hA : ∀ a, L ((X a - linForm (A a)) ^ 2) = 0) (n : ℕ) :
    ∀ m : ι →₀ ℕ, m.degree = n → ∀ p : MvPolynomial ι ℝ, p.totalDegree + n ≤ 2 * (ℓ / 2) →
      L (p * aeval (fun a ↦ linForm (A a)) (monomial m (1 : ℝ))) = L (p * monomial m 1) := by
  induction n with
  | zero =>
    intro m hm p _
    rw [(Finsupp.degree_eq_zero_iff m).1 hm]
    simp
  | succ n ih =>
    intro m hm p hp
    obtain ⟨i, m', rfl, hdeg⟩ := exists_eq_single_add (m := m) (by rintro rfl; simp at hm)
    have hpi := totalDegree_mul_le_of_le (le_refl p.totalDegree) (totalDegree_linForm_le (A i))
    have hpm := totalDegree_mul_le_of_le (le_refl p.totalDegree)
      (totalDegree_monomial_one (R := ℝ) m').le
    simp only [monomial_single_add, pow_one, map_mul, aeval_X, ← mul_assoc]
    rw [ih m' (by omega) _ (by omega)]
    have hk := apply_mul_eq_zero_of_apply_sq_eq_zero hL (h := X i - linForm (A i))
      ((totalDegree_sub_le_of_le (totalDegree_X i).le (totalDegree_linForm_le (A i))).trans
        (by simp)) (hA i) (f := p * monomial m' 1) (by omega)
    rw [show p * X i * monomial m' 1 = p * linForm (A i) * monomial m' 1 +
      (X i - linForm (A i)) * (p * monomial m' 1) by ring, map_add, hk, add_zero]

/-- **Range restriction**: if every coordinate of `v - A v` is a kernel direction,
`L ((vₐ - (A v)ₐ)²) = 0`, then `L (F (A v)) = L (F v)` for `deg F ≤ 2 ⌊ℓ/2⌋`. -/
theorem apply_aeval_eq_of_apply_sq_eq_zero (hL : L.Satisfies (sphereSystem ι))
    (A : Matrix ι ι ℝ) (hA : ∀ a, L ((X a - linForm (A a)) ^ 2) = 0) {F : MvPolynomial ι ℝ}
    (hF : F.totalDegree ≤ 2 * (ℓ / 2)) : L (aeval (fun a ↦ linForm (A a)) F) = L F := by
  have key : ∀ m ∈ F.support, L (aeval (fun a ↦ linForm (A a)) (monomial m (F.coeff m))) =
      L (monomial m (F.coeff m)) := by
    intro m hm
    have hmF : m.degree ≤ F.totalDegree := le_totalDegree hm
    have h := apply_mul_aeval_monomial hL A hA m.degree m rfl 1 (by simp; omega)
    rw [one_mul, one_mul] at h
    rw [show monomial m (F.coeff m) = C (F.coeff m) * monomial m 1 by rw [C_mul_monomial, mul_one],
      map_mul, aeval_C, algebraMap_eq, map_C_mul, map_C_mul, h]
  conv_lhs => rw [F.as_sum, map_sum, map_sum]
  conv_rhs => rw [F.as_sum, map_sum]
  exact sum_congr rfl key

/-! ### Mixtures -/

variable (L) in
/-- A **mixture decomposition** of `L` at degree `ℓ'`: weights `p i ≥ 0` with `∑ p i = 1` and
pseudo-expectations `child i` of degree `ℓ'` on the sphere with `∑ p i (child i) f = L f` for every
`f` of degree at most `ℓ'`. -/
structure Mixture (ℓ' : ℕ) where
  /-- The number of children. -/
  n : ℕ
  /-- The weights. -/
  p : Fin n → ℝ
  /-- The children. -/
  child : Fin n → PseudoExpectation ι ℓ'
  /-- The weights are nonnegative. -/
  p_nonneg : ∀ i, 0 ≤ p i
  /-- The weights sum to one. -/
  sum_p : ∑ i, p i = 1
  /-- The children lie on the sphere. -/
  satisfies : ∀ i, (child i).Satisfies (sphereSystem ι)
  /-- The children average to `L` in degree at most `ℓ'`. -/
  sum_mul_apply : ∀ f : MvPolynomial ι ℝ, f.totalDegree ≤ ℓ' → ∑ i, p i * child i f = L f

namespace Mixture

variable {ℓ' ℓ'' : ℕ}

/-- The trivial mixture: `L` itself, restricted to degree `ℓ' ≤ ℓ`. -/
def single (hL : L.Satisfies (sphereSystem ι)) (h : ℓ' ≤ ℓ) : L.Mixture ℓ' where
  n := 1
  p _ := 1
  child _ := L.mono h
  p_nonneg _ := zero_le_one
  sum_p := by simp
  satisfies _ := hL.mono h
  sum_mul_apply f _ := by simp

/-- A mixture at degree `ℓ'` is one at every lower degree. -/
def mono (Q : L.Mixture ℓ') (h : ℓ'' ≤ ℓ') : L.Mixture ℓ'' where
  n := Q.n
  p := Q.p
  child i := (Q.child i).mono h
  p_nonneg := Q.p_nonneg
  sum_p := Q.sum_p
  satisfies i := (Q.satisfies i).mono h
  sum_mul_apply f hf := Q.sum_mul_apply f (hf.trans h)

@[simp] theorem single_n (hL : L.Satisfies (sphereSystem ι)) (h : ℓ' ≤ ℓ) :
    (single hL h).n = 1 := rfl

@[simp] theorem single_p (hL : L.Satisfies (sphereSystem ι)) (h : ℓ' ≤ ℓ) (i : Fin 1) :
    (single hL h).p i = 1 := rfl

@[simp] theorem single_child (hL : L.Satisfies (sphereSystem ι)) (h : ℓ' ≤ ℓ) (i : Fin 1) :
    (single hL h).child i = L.mono h := rfl

@[simp] theorem mono_n (Q : L.Mixture ℓ') (h : ℓ'' ≤ ℓ') : (Q.mono h).n = Q.n := rfl

@[simp] theorem mono_p (Q : L.Mixture ℓ') (h : ℓ'' ≤ ℓ') : (Q.mono h).p = Q.p := rfl

@[simp] theorem mono_child (Q : L.Mixture ℓ') (h : ℓ'' ≤ ℓ') (i : Fin Q.n) :
    (Q.mono h).child i = (Q.child i).mono h := rfl

/-- **Composition**: mixtures `R i` of the children of `Q` give a mixture of `L`, whose children
are those of the `R i` with the product weights. -/
theorem exists_comp (Q : L.Mixture ℓ') (R : ∀ i, (Q.child i).Mixture ℓ'') (h : ℓ'' ≤ ℓ') :
    ∃ (T : L.Mixture ℓ'') (e : Fin T.n ≃ (i : Fin Q.n) × Fin (R i).n), ∀ x,
      T.p x = Q.p (e x).1 * (R (e x).1).p (e x).2 ∧ T.child x = (R (e x).1).child (e x).2 := by
  let e : Fin (∑ i, (R i).n) ≃ (i : Fin Q.n) × Fin (R i).n := finSigmaFinEquiv.symm
  have hsum : ∀ g : (i : Fin Q.n) × Fin (R i).n → ℝ, ∑ x, g (e x) = ∑ i, ∑ j, g ⟨i, j⟩ :=
    fun g ↦ by rw [e.sum_comp g, Fintype.sum_sigma]
  refine ⟨⟨∑ i, (R i).n, fun x ↦ Q.p (e x).1 * (R (e x).1).p (e x).2,
    fun x ↦ (R (e x).1).child (e x).2, fun x ↦ mul_nonneg (Q.p_nonneg _) ((R _).p_nonneg _), ?_,
    fun x ↦ (R _).satisfies _, fun f hf ↦ ?_⟩, e, fun x ↦ ⟨rfl, rfl⟩⟩
  · refine (hsum fun y ↦ Q.p y.1 * (R y.1).p y.2).trans ?_
    simp only [← mul_sum, Mixture.sum_p, mul_one]
  · refine (hsum fun y ↦ Q.p y.1 * (R y.1).p y.2 * (R y.1).child y.2 f).trans ?_
    simp only [mul_assoc, ← mul_sum]
    rw [← Q.sum_mul_apply f (hf.trans h)]
    exact sum_congr rfl fun i _ ↦ by rw [(R i).sum_mul_apply f hf]

/-- The mean of `L` is the average of the means of the children. -/
theorem mean_eq (Q : L.Mixture ℓ') (h : 1 ≤ ℓ') : L.mean = ∑ i, Q.p i • (Q.child i).mean := by
  funext a
  rw [Finset.sum_apply]
  exact (Q.sum_mul_apply (X a) ((totalDegree_X a).le.trans h)).symm

/-- The second moment of `L` is the average of those of the children. -/
theorem secondMoment_eq (Q : L.Mixture ℓ') (h : 2 ≤ ℓ') :
    L.secondMoment = ∑ i, Q.p i • (Q.child i).secondMoment := by
  ext a b
  rw [Matrix.sum_apply]
  exact (Q.sum_mul_apply (X a * X b)
    ((totalDegree_mul_le_of_le (totalDegree_X a).le (totalDegree_X b).le).trans h)).symm

/-- **Total covariance**: `Σ = ∑ pᵢ Σᵢ + ∑ pᵢ (μᵢ - μ)(μᵢ - μ)ᵀ`. -/
theorem cov_eq (Q : L.Mixture ℓ') (h : 2 ≤ ℓ') :
    L.cov = ∑ i, Q.p i • ((Q.child i).cov +
      vecMulVec ((Q.child i).mean - L.mean) ((Q.child i).mean - L.mean)) := by
  ext a b
  have hM := congrFun (congrFun (Q.secondMoment_eq h) a) b
  have hμa := congrFun (Q.mean_eq (by omega)) a
  have hμb := congrFun (Q.mean_eq (by omega)) b
  simp only [Matrix.sum_apply, Finset.sum_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    at hM hμa hμb
  simp only [cov, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.vecMulVec_apply,
    Pi.sub_apply, smul_eq_mul]
  have e : ∀ i, Q.p i * ((Q.child i).secondMoment a b - (Q.child i).mean a * (Q.child i).mean b
      + ((Q.child i).mean a - L.mean a) * ((Q.child i).mean b - L.mean b)) =
      Q.p i * (Q.child i).secondMoment a b - Q.p i * (Q.child i).mean a * L.mean b -
        L.mean a * (Q.p i * (Q.child i).mean b) + Q.p i * (L.mean a * L.mean b) :=
    fun i ↦ by ring
  rw [sum_congr rfl fun i _ ↦ e i, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
    ← sum_mul, ← mul_sum, ← sum_mul, ← hM, ← hμa, ← hμb, Q.sum_p]
  ring

/-- **Total variance**: `∑ pᵢ Var_{Lᵢ} f ≤ Var_L f` for `2 deg f ≤ ℓ'`. -/
theorem sum_mul_var_le (Q : L.Mixture ℓ') {f : MvPolynomial ι ℝ} (hf : 2 * f.totalDegree ≤ ℓ') :
    ∑ i, Q.p i * (Q.child i).var f ≤ L.var f := by
  have h1 := Q.sum_mul_apply (f ^ 2) ((totalDegree_pow_le_of_le 2 le_rfl).trans hf)
  have h2 := Q.sum_mul_apply f (by omega)
  have h3 : 0 ≤ ∑ i, Q.p i * ((Q.child i) f - L f) ^ 2 :=
    sum_nonneg fun i _ ↦ mul_nonneg (Q.p_nonneg i) (sq_nonneg _)
  have h4 : ∑ i, Q.p i * ((Q.child i) f - L f) ^ 2 = ∑ i, Q.p i * (Q.child i) f ^ 2 -
      2 * L f * ∑ i, Q.p i * (Q.child i) f + L f ^ 2 * ∑ i, Q.p i := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  have h5 : ∑ i, Q.p i * (Q.child i).var f =
      ∑ i, Q.p i * (Q.child i) (f ^ 2) - ∑ i, Q.p i * (Q.child i) f ^ 2 := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by rw [var]; ring
  rw [h5, h1, var]
  rw [h4, h2, Q.sum_p] at h3
  linarith

end Mixture

/-- `deg h + deg (‖v‖² - 1) ≤ a` when `(‖v‖² - 1) h = ∑ r j - 1` has degree at most `a`. -/
private theorem totalDegree_add_le_of_mul_eq {κ : Type*} [Fintype κ] {r : κ → MvPolynomial ι ℝ}
    {a : ℕ} (hra : ∀ j, (r j).totalDegree ≤ a) {h : MvPolynomial ι ℝ} (h0 : h ≠ 0)
    (hsum : ∑ j, r j = 1 + (∑ i, X i ^ 2 - 1) * h) :
    h.totalDegree + (∑ i, X i ^ 2 - 1 : MvPolynomial ι ℝ).totalDegree ≤ a := by
  have hs : (∑ i, X i ^ 2 - 1 : MvPolynomial ι ℝ) ≠ 0 := fun hs ↦ by
    simpa using congrArg constantCoeff hs
  rw [add_comm, ← totalDegree_mul_of_isDomain hs h0,
    show (∑ i, X i ^ 2 - 1) * h = ∑ j, r j - 1 by rw [hsum]; ring]
  exact (totalDegree_sub_le_of_le (totalDegree_finsetSum_le fun j _ ↦ hra j)
    totalDegree_one.le).trans (by simp)

/-- `L (∑ r j g) = L g` for `deg g ≤ ℓ'`, when `∑ r j = 1 + (‖v‖² - 1) h` has degree at most `a`
and `a + ℓ' ≤ ℓ`. -/
private theorem apply_sum_mul_eq (hL : L.Satisfies (sphereSystem ι)) {κ : Type*} [Fintype κ]
    {r : κ → MvPolynomial ι ℝ} {a ℓ' : ℕ} (hra : ∀ j, (r j).totalDegree ≤ a)
    {h : MvPolynomial ι ℝ} (hsum : ∑ j, r j = 1 + (∑ i, X i ^ 2 - 1) * h) (hℓ : a + ℓ' ≤ ℓ)
    {g : MvPolynomial ι ℝ} (hg : g.totalDegree ≤ ℓ') : L ((∑ j, r j) * g) = L g := by
  rw [hsum, add_mul, one_mul, map_add, add_eq_left]
  rcases eq_or_ne h 0 with rfl | h0
  · simp
  have := totalDegree_add_le_of_mul_eq hra h0 hsum
  have := totalDegree_mul h g
  rw [show (∑ i, X i ^ 2 - 1) * h * g = h * g * (∑ i, X i ^ 2 - 1) by ring]
  exact hL.2 _ (by simp [sphereSystem]) _ (by omega)

/-- **Partitions**: sums of squares `r j` of degree at most `a` with `∑ r j = 1 + (‖v‖² - 1) h`
give a mixture of degree `ℓ'`, for `a + ℓ' ≤ 2 ⌊ℓ/2⌋`, indexed by the `j` with `L (r j) > 0`, with
weights `L (r j)` and children `f ↦ L (r j f) / L (r j)`. -/
theorem exists_mixture_of_partition (hL : L.Satisfies (sphereSystem ι)) {κ : Type*} [Fintype κ]
    {r : κ → MvPolynomial ι ℝ} (hr : ∀ j, IsSumSq (r j)) {a ℓ' : ℕ}
    (hra : ∀ j, (r j).totalDegree ≤ a) {h : MvPolynomial ι ℝ}
    (hsum : ∑ j, r j = 1 + (∑ i, X i ^ 2 - 1) * h) (hℓ : a + ℓ' ≤ 2 * (ℓ / 2)) :
    ∃ (Q : L.Mixture ℓ') (e : Fin Q.n ≃ {j // 0 < L (r j)}), ∀ x,
      Q.p x = L (r (e x)) ∧ ∀ f, Q.child x f = L (r (e x) * f) / L (r (e x)) := by
  classical
  have hℓ2 : 2 * (ℓ / 2) ≤ ℓ := Nat.mul_div_le ℓ 2
  have haℓ : a ≤ ℓ := by omega
  let e : Fin (Fintype.card {j // 0 < L (r j)}) ≃ {j // 0 < L (r j)} :=
    (Fintype.equivFin _).symm
  have hsub : ∀ g, g.totalDegree ≤ ℓ' → ∑ x, L (r (e x) * g) = L g := by
    intro g hg
    rw [e.sum_comp (fun j ↦ L (r j * g)), ← apply_sum_mul_eq hL hra hsum (by omega) hg,
      sum_mul, map_sum, ← Fintype.sum_subtype_add_sum_subtype (fun j ↦ 0 < L (r j))
        (fun j ↦ L (r j * g)), left_eq_add]
    exact sum_eq_zero fun j _ ↦ apply_mul_eq_zero_of_isSumSq hL (hr j) (hra j)
      (le_antisymm (not_lt.1 j.2) (L.nonneg_of_isSumSq (hr j) ((hra j).trans haℓ))) (by omega)
  refine ⟨⟨Fintype.card {j // 0 < L (r j)}, fun x ↦ L (r (e x)),
    fun x ↦ (L.reweight a (r (e x)) (hr _) (hra _) haℓ (e x).2.ne').mono (by omega : ℓ' ≤ ℓ - a),
    fun x ↦ (e x).2.le, ?_, fun x ↦ hL.reweight.mono _, fun f hf ↦ ?_⟩, e,
    fun x ↦ ⟨rfl, fun f ↦ by simp⟩⟩
  · simpa using hsub 1 (by simp)
  · simp only [mono_apply, reweight_apply]
    rw [← hsub f hf]
    exact sum_congr rfl fun x _ ↦ mul_div_cancel₀ _ (e x).2.ne'

end PseudoExpectation

end SoS
