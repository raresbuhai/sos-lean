module

public import SumOfSquares.Covariance
public import SumOfSquares.GaussianRounding
import SumOfSquares.Expectation

/-!
# Degree-two pseudo-expectations are Gaussian moments

A pseudo-expectation of degree at least `2` agrees on the polynomials of degree at most `2` with the
expectation over the Gaussian distribution whose mean and covariance are its mean and covariance
(`SoS.PseudoExpectation.apply_eq_integral_multivariateGaussian`); its covariance is positive
semidefinite (`SoS.PseudoExpectation.posSemidef_cov`).

## References

* [B. Barak, J. A. Kelner, and D. Steurer, *Dictionary learning and tensor decomposition via the
  sum-of-squares method*][BKS15]
* [B. Barak and D. Steurer, *Proofs, beliefs, and algorithms through the lens of
  sum-of-squares*][BS16]
-/

@[expose] public section

namespace SoS

namespace PseudoExpectation

open MvPolynomial MeasureTheory ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

/-! ### Monomials of degree at most two -/

omit [Fintype ι] [DecidableEq ι] in
/-- A monomial of degree at most `2` is `1`, `Xᵢ` or `Xᵢ Xⱼ`. -/
private theorem monomial_cases {m : ι →₀ ℕ} (hm : m.degree ≤ 2) :
    monomial m (1 : ℝ) = 1 ∨ (∃ i, monomial m (1 : ℝ) = X i) ∨
      ∃ i j, monomial m (1 : ℝ) = X i * X j := by
  by_cases h0 : m = 0
  · exact .inl (by rw [h0, one_def])
  obtain ⟨i, m', rfl, hm'⟩ := Finsupp.exists_eq_single_add_of_ne_zero h0
  by_cases h1 : m' = 0
  · exact .inr (.inl ⟨i, by rw [h1, add_zero]; rfl⟩)
  obtain ⟨j, m'', rfl, hm''⟩ := Finsupp.exists_eq_single_add_of_ne_zero h1
  have h2 : m'' = 0 := (Finsupp.degree_eq_zero_iff _).1 (by omega)
  exact .inr (.inr ⟨i, j, by rw [h2, add_zero, monomial_single_add, pow_one]; rfl⟩)

/-- A polynomial is integrable under a Gaussian vector, whose coordinates have finite moments of
every order. -/
private theorem integrable_eval_multivariateGaussian (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (f : MvPolynomial ι ℝ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ eval (fun i ↦ x i) f) (multivariateGaussian μ S) := by
  have hm : Measurable (WithLp.ofLp : EuclideanSpace ℝ ι → ι → ℝ) := by fun_prop
  refine (integrable_eval_of_memLp (fun i ↦ (memLp_map_measure_iff
    (measurable_pi_apply i).aestronglyMeasurable hm.aemeasurable).2 ?_) le_rfl).comp_measurable hm
  exact memLp_eval_multivariateGaussian μ S i (ENNReal.natCast_ne_top _)

section Monomial

variable (E : PseudoExpectation ι ℓ)

/-- The Gaussian with the pseudo-mean and pseudo-covariance of `E`. -/
local notation "𝒩" => multivariateGaussian (WithLp.toLp 2 E.mean) E.cov

/-- On a monomial of degree at most `2`, the pseudo-expectation is the expectation over the
Gaussian. -/
private theorem apply_monomial (hℓ : 2 ≤ ℓ) {m : ι →₀ ℕ} (hm : m.degree ≤ 2) :
    E (monomial m 1) = ∫ x, eval (fun i ↦ x i) (monomial m 1) ∂𝒩 := by
  rcases monomial_cases hm with h | ⟨i, h⟩ | ⟨i, j, h⟩ <;> rw [h]
  · simp
  · simp [integral_eval_multivariateGaussian, mean]
  · simp only [map_mul, eval_X]
    rw [integral_eval_mul_eval_multivariateGaussian _ (E.posSemidef_cov hℓ)]
    simp [cov, secondMoment, Matrix.vecMulVec_apply]

end Monomial

/-- **Degree-two pseudo-expectations are Gaussian moments**: a pseudo-expectation of degree at
least `2` agrees on every polynomial of degree at most `2` with the expectation over the Gaussian
distribution with its mean and covariance.

Known; in [BKS15, Lemma 3.1] (for a pseudo-distribution over `ℝⁿ` of degree at least `2`, a Gaussian
`ξ` with `𝔼 Q(ξ) = Ẽ Q` for every polynomial `Q` of degree at most `2`; its proof takes the Gaussian
with the mean and the covariance of `Ẽ`) and, for degree-`2` pseudo-distributions over `{0, 1}ⁿ`, in
[BS16, Lecture 1.2, Lemma 23]. -/
theorem apply_eq_integral_multivariateGaussian (E : PseudoExpectation ι ℓ) (hℓ : 2 ≤ ℓ)
    {f : MvPolynomial ι ℝ} (hf : f.totalDegree ≤ 2) :
    E f = ∫ x, eval (fun i ↦ x i) f ∂(multivariateGaussian (WithLp.toLp 2 E.mean) E.cov) := by
  have hC (m : ι →₀ ℕ) : monomial m (f.coeff m) = C (f.coeff m) * monomial m 1 := by
    rw [C_mul_monomial, mul_one]
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  simp only [map_sum, hC, map_mul, eval_C, map_C_mul]
  rw [integral_finsetSum _ fun m _ ↦ (integrable_eval_multivariateGaussian _ _ _).const_mul _]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [integral_const_mul, apply_monomial E hℓ ((le_totalDegree hm).trans hf)]

end PseudoExpectation

end SoS
