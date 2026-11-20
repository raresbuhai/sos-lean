module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Moments of a sub-Gaussian random variable

Let `X` be a real random variable with a sub-Gaussian moment generating function with parameter
`c` (`ProbabilityTheory.HasSubgaussianMGF X c μ`: `e^{tX}` is integrable and `E e^{tX} ≤ e^{c t²/2}`
for every real `t`) under a measure `μ`.

* **Mean zero** (`ProbabilityTheory.HasSubgaussianMGF.integral_eq_zero`): `E X = 0`.
* **The second moment** (`ProbabilityTheory.HasSubgaussianMGF.integral_sq_le`): `E X² ≤ c`; hence
  `Var X ≤ c` (`ProbabilityTheory.HasSubgaussianMGF.variance_le`).
* **The exponential square moment**
  (`ProbabilityTheory.HasSubgaussianMGF.integral_exp_mul_sq_le`): `E e^{βX²} ≤ 1/√(1 - 2cβ)` for
  `β ≥ 0` and `2cβ < 1`; `e^{βX²}` is then integrable
  (`ProbabilityTheory.HasSubgaussianMGF.integrable_exp_mul_sq`), and the bound also holds for the
  lower Lebesgue integral (`ProbabilityTheory.HasSubgaussianMGF.lintegral_exp_mul_sq_le`).

The first two need `μ` to be a probability measure or zero (`IsZeroOrProbabilityMeasure`); the
third holds for every `μ`. For a standard Gaussian `g`, `E e^{tg} = e^{t²/2}`
(`ProbabilityTheory.integral_exp_mul_gaussianReal`) and `E e^{γg²} = 1/√(1 - 2γ)` for `γ < 1/2`
(`ProbabilityTheory.integral_exp_mul_sq_gaussianReal`,
`ProbabilityTheory.integrable_exp_mul_sq_gaussianReal`).

**Proof sketch.** `t ↦ e^{c t²/2} - E e^{tX}` is nonnegative and vanishes at `0`, so its
derivative `-E X` there vanishes. By `e^y + e^{-y} ≥ 2 + y²` for `y = √s X`,
`2 + s E X² ≤ E e^{√s X} + E e^{-√s X} ≤ 2 e^{cs/2}` for `s > 0`, and
`(2 e^{cs/2} - 2)/s → c` as `s → 0⁺`. For the exponential square moment,
`e^{βx²} = E_g e^{√(2β) x g}`, and Tonelli with the MGF bound gives
`E e^{βX²} ≤ E_g e^{cβ g²} = 1/√(1 - 2cβ)`.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Filter Topology
open scoped NNReal

/-- `2 + y² ≤ e^y + e^{-y}`. -/
private theorem two_add_sq_le_exp_add_exp_neg (y : ℝ) :
    2 + y ^ 2 ≤ Real.exp y + Real.exp (-y) := by
  have h2 := Real.cosh_two_mul (y / 2)
  rw [show 2 * (y / 2) = y by ring, Real.cosh_sq, Real.cosh_eq] at h2
  have h3 : |y / 2| ≤ |Real.sinh (y / 2)| := by
    rw [Real.abs_sinh]
    exact Real.self_le_sinh_iff.2 (abs_nonneg _)
  have h4 := sq_le_sq.2 h3
  have e : (y / 2) ^ 2 = y ^ 2 / 4 := by ring
  linarith

/-! ### Mean and second moment -/

namespace HasSubgaussianMGF

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsZeroOrProbabilityMeasure μ]
  {X : Ω → ℝ} {c : ℝ≥0}

/-- A random variable with a sub-Gaussian moment generating function has mean zero. -/
theorem integral_eq_zero (h : HasSubgaussianMGF X c μ) : ∫ ω, X ω ∂μ = 0 := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · simp
  set g : ℝ → ℝ := fun t ↦ Real.exp (c * t ^ 2 / 2) - mgf X μ t
  have hmin : IsLocalMin g 0 := Eventually.of_forall fun t ↦ by
    simpa [g, mgf_zero] using h.mgf_le t
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet X μ) := by simp [h.integrableExpSet_eq_univ]
  have hd : HasDerivAt g (0 - ∫ ω, X ω ∂μ) 0 := by
    convert (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (c : ℝ)).div_const 2).exp.sub
      (hasDerivAt_mgf h0) using 1
    simp
  simpa using hmin.hasDerivAt_eq_zero hd

/-- `s E X² ≤ 2 e^{cs/2} - 2` for a sub-Gaussian `X` under a probability measure and `s ≥ 0`. -/
private theorem mul_integral_sq_le [IsProbabilityMeasure μ] (h : HasSubgaussianMGF X c μ)
    {s : ℝ} (hs : 0 ≤ s) :
    s * ∫ ω, X ω ^ 2 ∂μ ≤ 2 * Real.exp (c * s / 2) - 2 := by
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) μ := (h.memLp 2).integrable_sq
  have ht : √s ^ 2 = s := Real.sq_sqrt hs
  have hi := (h.integrable_exp_mul √s).add (h.integrable_exp_mul (-√s))
  have h1 : ∫ ω, (2 + s * X ω ^ 2) ∂μ ≤
      ∫ ω, (Real.exp (√s * X ω) + Real.exp (-√s * X ω)) ∂μ :=
    integral_mono ((integrable_const 2).add (hX2.const_mul s)) hi fun ω ↦ by
      have := two_add_sq_le_exp_add_exp_neg (√s * X ω)
      rw [neg_mul]
      linarith [show (√s * X ω) ^ 2 = s * X ω ^ 2 by rw [mul_pow, ht]]
  rw [integral_add (integrable_const 2) (hX2.const_mul s), integral_const, probReal_univ,
    one_smul, integral_const_mul,
    integral_add (h.integrable_exp_mul √s) (h.integrable_exp_mul (-√s))] at h1
  have h2 := h.mgf_le √s
  have h3 := h.mgf_le (-√s)
  rw [neg_sq, ht] at h3
  rw [ht] at h2
  simp only [mgf] at h2 h3
  linarith

/-- A random variable with a sub-Gaussian moment generating function with parameter `c` has
second moment at most `c`. -/
theorem integral_sq_le (h : HasSubgaussianMGF X c μ) : ∫ ω, X ω ^ 2 ∂μ ≤ c := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
  · simp
  have hd : HasDerivAt (fun s : ℝ ↦ 2 * Real.exp (c * s / 2)) c 0 := by
    convert (((hasDerivAt_id' (0 : ℝ)).const_mul (c : ℝ)).div_const 2).exp.const_mul 2 using 1
    rw [mul_zero, zero_div, Real.exp_zero]
    ring
  refine ge_of_tendsto hd.tendsto_slope_zero_right
    (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ ?_)
  rw [smul_eq_mul, le_inv_mul_iff₀ hs, zero_add, mul_zero, zero_div, Real.exp_zero, mul_one]
  exact h.mul_integral_sq_le hs.le

/-- A random variable with a sub-Gaussian moment generating function with parameter `c` has
variance at most `c`. -/
theorem variance_le (h : HasSubgaussianMGF X c μ) : variance X μ ≤ c := by
  rw [variance_of_integral_eq_zero h.aemeasurable h.integral_eq_zero]
  exact h.integral_sq_le

end HasSubgaussianMGF

/-! ### Exponential square moments -/

/-- `E e^{t g} = e^{t²/2}` for a standard Gaussian `g`. -/
theorem integral_exp_mul_gaussianReal (t : ℝ) :
    ∫ x, Real.exp (t * x) ∂gaussianReal 0 1 = Real.exp (t ^ 2 / 2) := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
  rw [mgf] at h
  simpa only [id, zero_mul, zero_add, NNReal.coe_one, one_mul] using h

/-- `E e^{γ g²} = 1/√(1 - 2γ)` for a standard Gaussian `g` and `γ < 1/2`. -/
theorem integral_exp_mul_sq_gaussianReal {γ : ℝ} (hγ : γ < 1 / 2) :
    ∫ x, Real.exp (γ * x ^ 2) ∂gaussianReal 0 1 = (√(1 - 2 * γ))⁻¹ := by
  have h : ∀ x : ℝ, gaussianPDFReal 0 1 x • Real.exp (γ * x ^ 2) =
      (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - γ) * x ^ 2) := fun x ↦ by
    rw [gaussianPDFReal, smul_eq_mul, mul_assoc, ← Real.exp_add]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    congr 2
    ring
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [h]
  rw [integral_const_mul, integral_gaussian]
  have h1 : 0 < 1 - 2 * γ := by linarith
  have h2 : Real.pi / (1 / 2 - γ) = 2 * Real.pi / (1 - 2 * γ) := by
    field_simp
  have h3 : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  rw [h2, Real.sqrt_div (by positivity)]
  field_simp

/-- `e^{γ g²}` is integrable for a standard Gaussian `g` and `γ < 1/2`. -/
theorem integrable_exp_mul_sq_gaussianReal {γ : ℝ} (hγ : γ < 1 / 2) :
    Integrable (fun x ↦ Real.exp (γ * x ^ 2)) (gaussianReal 0 1) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_exp_mul_sq_gaussianReal hγ]
  exact (inv_pos.2 (Real.sqrt_pos.2 (by linarith))).ne'

namespace HasSubgaussianMGF

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {c : ℝ≥0}

/-- A sub-Gaussian `X` with variance proxy `c` has `E e^{β X²} ≤ 1/√(1 - 2cβ)` for `β ≥ 0` and
`2cβ < 1`, as a lower Lebesgue integral. -/
theorem lintegral_exp_mul_sq_le (h : HasSubgaussianMGF X c μ) {β : ℝ} (hβ : 0 ≤ β)
    (hβc : 2 * c * β < 1) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (β * X ω ^ 2)) ∂μ ≤ ENNReal.ofReal (√(1 - 2 * c * β))⁻¹ := by
  have : IsFiniteMeasure μ := by
    have h0 := h.integrable_exp_mul 0
    simp only [zero_mul, Real.exp_zero] at h0
    exact (integrable_const_iff.1 h0).resolve_left one_ne_zero
  set t := √(2 * β)
  have ht : t ^ 2 = 2 * β := Real.sq_sqrt (by linarith)
  have key : ∀ x : ℝ, ENNReal.ofReal (Real.exp (β * x ^ 2)) =
      ∫⁻ g, ENNReal.ofReal (Real.exp (t * x * g)) ∂gaussianReal 0 1 := fun x ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal (t * x))
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), integral_exp_mul_gaussianReal]
    congr 2
    rw [mul_pow, ht]
    ring
  have hX := h.aemeasurable
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (β * X ω ^ 2)) ∂μ
      = ∫⁻ ω, ∫⁻ g, ENNReal.ofReal (Real.exp (t * X ω * g)) ∂gaussianReal 0 1 ∂μ := by
        simp_rw [key]
    _ = ∫⁻ g, ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω * g)) ∂μ ∂gaussianReal 0 1 :=
        lintegral_lintegral_swap (by fun_prop)
    _ ≤ ∫⁻ g, ENNReal.ofReal (Real.exp (c * β * g ^ 2)) ∂gaussianReal 0 1 := by
        refine lintegral_mono fun g ↦ ?_
        have hi := h.integrable_exp_mul (t * g)
        have e : ∀ ω, t * X ω * g = t * g * X ω := fun ω ↦ by ring
        simp_rw [e]
        rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
        refine ENNReal.ofReal_le_ofReal ((h.mgf_le (t * g)).trans_eq ?_)
        congr 1
        rw [mul_pow, ht]
        ring
    _ = ENNReal.ofReal (√(1 - 2 * c * β))⁻¹ := by
        have hγ : (c : ℝ) * β < 1 / 2 := by linarith
        rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_sq_gaussianReal hγ)
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), integral_exp_mul_sq_gaussianReal hγ]
        congr 3
        ring

/-- A sub-Gaussian `X` with variance proxy `c` has `e^{β X²}` integrable for `β ≥ 0` and
`2cβ < 1`. -/
theorem integrable_exp_mul_sq (h : HasSubgaussianMGF X c μ) {β : ℝ} (hβ : 0 ≤ β)
    (hβc : 2 * c * β < 1) : Integrable (fun ω ↦ Real.exp (β * X ω ^ 2)) μ := by
  refine ⟨(h.aemeasurable.pow_const 2 |>.const_mul β).exp.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  exact (h.lintegral_exp_mul_sq_le hβ hβc).trans_lt ENNReal.ofReal_lt_top

/-- A sub-Gaussian `X` with variance proxy `c` has `E e^{β X²} ≤ 1/√(1 - 2cβ)` for `β ≥ 0` and
`2cβ < 1`. -/
theorem integral_exp_mul_sq_le (h : HasSubgaussianMGF X c μ) {β : ℝ} (hβ : 0 ≤ β)
    (hβc : 2 * c * β < 1) : ∫ ω, Real.exp (β * X ω ^ 2) ∂μ ≤ (√(1 - 2 * c * β))⁻¹ := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    (h.integrable_exp_mul_sq hβ hβc).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h.lintegral_exp_mul_sq_le hβ hβc)

end HasSubgaussianMGF

end ProbabilityTheory
