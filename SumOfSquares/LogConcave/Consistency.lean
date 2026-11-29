module

public import SumOfSquares.LogConcave.Construction
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Taylor consistency and the equation error of the discounted sum

* **Taylor consistency** (`ProbabilityTheory.LogConcave.norm_generator_sub_stepOp_le`): for any
  vector field `b`, `h > 0`, and `w` with `‖D²w‖ ≤ C₂`, `‖D³w‖ ≤ C₃`, the error
  `e_h = 𝓛_b w - (P_h w - w)/h` has
  `‖e_h(x)‖ ≤ (h/2) C₂ ‖b(x)‖² + (2C₃/3) (h² ‖b(x)‖³ + 2^{3/2} √h E‖G‖³)`.
* **Mollified drift** (`ProbabilityTheory.LogConcave.mollifiedDrift`): for a convex potential `V`
  with curvature in `[κ, Λ]` and `a > 0`, `b_a(x) = E ∇V(x + aG)` is a smooth drift with
  curvature in `[κ, Λ]`, `‖D²b_a‖ ≤ Λ/a`, and `‖D³b_a‖ ≤ 2Λ/a²`
  (`ProbabilityTheory.LogConcave.IsConvexPotential.isSmoothDrift_mollifiedDrift`), and
  `‖b_a - ∇V‖ ≤ Λ a √|ι|`
  (`ProbabilityTheory.LogConcave.IsConvexPotential.norm_mollifiedDrift_sub_le`).
* **The equation error** (`ProbabilityTheory.LogConcave.equationError`)
  `e = s u - 𝓛_V u - f` of the original generator has polynomial growth with `u` and `f`
  (`ProbabilityTheory.LogConcave.IsConvexPotential.hasPolyGrowth_equationError`),
  `∫ e dμ = s ∫ u dμ - ∫ f dμ`
  (`ProbabilityTheory.IsSmoothLogConcave.integral_equationError`), and **it can be made small**
  (`ProbabilityTheory.IsSmoothLogConcave.exists_integral_norm_equationError_le`): for a smooth
  log-concave law `μ` with curvature in `[κ, Λ]`, `f` with bounded first three derivatives,
  `s ≥ 0` with `s + κ > 0`, and `ξ > 0`, there are `a, h > 0` (`2Λh ≤ 1`) and `n` such that the
  discounted sum `u` of `f` for the drift `b_a` has `E ‖e - E e‖⁴ ≤ ξ⁴`. Thus `ũ = u - E u`
  solves `(s - 𝓛_V) ũ = f - E f + ẽ` with a centered `ẽ = e - E e`, small in `L⁴`; for `s = 0`,
  `f = id`, and `E X = 0` this is `x + 𝓛_V u = -e`.

**Proof sketch.** *Taylor.* Along `t ↦ w(x + tΔ)`, `Δ = -h b(x) + √(2h) G`, three comparison
steps give the sharp remainder `‖w(x + Δ) - w x - Dw Δ - D²w[Δ, Δ]/2‖ ≤ C₃ ‖Δ‖³/6`. Since
`E G = 0` and `E D²w[G, G] = Δw(x)` (the covariance of `G` is `I`), the first two terms integrate
to `h 𝓛_b w + (h²/2) D²w[b, b]`, and `(α + β)³ ≤ 4 (α³ + β³)` bounds the remainder.
*Mollified drift.* `D b_a = E D(∇V)(x + aG)` by differentiation under the integral, which gives
the symmetry and the curvature bounds. The standard Gaussian has the density `c e^{-‖v‖²/2}`
(`ProbabilityTheory.stdGaussian_eq_withDensity`), so after a translation `x` sits only in the
kernel; then
`D²b_a(x)[u] = a⁻¹ E ⟨G, u⟩ D(∇V)(x + aG)` and
`D³b_a(x)[u, v] = a⁻² E (⟨G, u⟩⟨G, v⟩ - ⟨u, v⟩) D(∇V)(x + aG)`, with `E |⟨G, u⟩| ≤ ‖u‖`,
`E |⟨G, u⟩⟨G, v⟩ - ⟨u, v⟩| ≤ 2 ‖u‖ ‖v‖`; `‖b_a - ∇V‖ ≤ Λ a E‖G‖ ≤ Λ a √|ι|`.
*Equation error.* `𝓛_V u` is continuous with polynomial growth, so integrable, and
`E 𝓛_V u = 0`. By telescoping for the drift `b_a`, `e = -ρⁿ Fₙ - e_h - Du (b_a - ∇V)`, so with
`c₀ = -ρⁿ Fₙ(0)` and `Z = (1 + ‖x‖)³`,
`‖e - c₀‖ ≤ ((ρσ)ⁿ L₁ + √h K_a + L₁ Λ a √|ι|/(s + κ)) Z` for `h ≤ 1`, a constant `K_a` free of
`h, n`; then `E ‖e - E e‖⁴ ≤ τ⁴ E (Z + E Z)⁴` for the bracket `τ`. Choose `a`, then `h`, then
`n`.
-/

@[expose] public section

open MeasureTheory Laplacian
open scoped RealInnerProductSpace

namespace ProbabilityTheory

namespace LogConcave

namespace TaylorAux

section General

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']

private lemma hasDerivAt_comp_line {G : E₀ → F'} (hG : Differentiable ℝ G) (x d : E₀) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ G (x + t • d)) (fderiv ℝ G (x + t • d) d) t := by
  have h1 : HasDerivAt (fun t : ℝ ↦ x + t • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add x
  exact (hG _).hasFDerivAt.comp_hasDerivAt t h1

omit [NormedSpace ℝ F'] in
private lemma norm_le_of_hasDerivAt [NormedSpace ℝ F'] {r r' : ℝ → F'} {B B' : ℝ → ℝ}
    (hr : ∀ t, HasDerivAt r (r' t) t) (hB : ∀ t, HasDerivAt B (B' t) t) (h0 : ‖r 0‖ ≤ B 0)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖r' t‖ ≤ B' t) : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖r t‖ ≤ B t :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t _ ↦ (hr t).continuousAt.continuousWithinAt) (fun t _ ↦ (hr t).hasDerivWithinAt) h0 hB
    (fun t ht ↦ hb t (Set.Ico_subset_Icc_self ht))

private lemma norm_apply_three_le (A : E₀ →L[ℝ] E₀ →L[ℝ] E₀ →L[ℝ] F') (d : E₀) :
    ‖A d d d‖ ≤ ‖A‖ * ‖d‖ ^ 3 := by
  calc ‖A d d d‖ ≤ ‖A d d‖ * ‖d‖ := (A d d).le_opNorm d
    _ ≤ ‖A d‖ * ‖d‖ * ‖d‖ := by gcongr; exact (A d).le_opNorm d
    _ ≤ ‖A‖ * ‖d‖ * ‖d‖ * ‖d‖ := by gcongr; exact A.le_opNorm d
    _ = ‖A‖ * ‖d‖ ^ 3 := by ring

/-- The sharp second-order Taylor remainder: `‖w(x + d) - w(x) - Dw(x) d - D²w(x)[d, d]/2‖ ≤
C ‖d‖³/6` when `‖D³w‖ ≤ C`. -/
private lemma norm_taylor_two_le {w : E₀ → F'} (hw : ContDiff ℝ 3 w) {C : ℝ}
    (hC : ∀ y, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ w)) y‖ ≤ C) (x d : E₀) :
    ‖w (x + d) - w x - fderiv ℝ w x d - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ w) x d d‖ ≤
      C / 6 * ‖d‖ ^ 3 := by
  set G₁ := fderiv ℝ w
  set G₂ := fderiv ℝ G₁
  set G₃ := fderiv ℝ G₂
  have d0 : Differentiable ℝ w := hw.differentiable (by norm_num)
  have hD : ContDiff ℝ 2 G₁ := hw.fderiv_right (by norm_num)
  have d1 : Differentiable ℝ G₁ := hD.differentiable (by norm_num)
  have d2 : Differentiable ℝ G₂ :=
    (hD.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  set M := C * ‖d‖ ^ 3
  have p0 : ∀ t, HasDerivAt (fun t ↦ w (x + t • d)) (G₁ (x + t • d) d) t :=
    hasDerivAt_comp_line d0 x d
  have p1 : ∀ t, HasDerivAt (fun t ↦ G₁ (x + t • d) d) (G₂ (x + t • d) d d) t := fun t ↦ by
    simpa using (hasDerivAt_comp_line d1 x d t).clm_apply (hasDerivAt_const t d)
  have p2 : ∀ t, HasDerivAt (fun t ↦ G₂ (x + t • d) d d) (G₃ (x + t • d) d d d) t := fun t ↦ by
    simpa using ((hasDerivAt_comp_line d2 x d t).clm_apply (hasDerivAt_const t d)).clm_apply
      (hasDerivAt_const t d)
  have b3 : ∀ t : ℝ, ‖G₃ (x + t • d) d d d‖ ≤ M := fun t ↦
    (norm_apply_three_le _ d).trans (mul_le_mul_of_nonneg_right (hC _) (by positivity))
  have s2 := norm_le_of_hasDerivAt (r := fun t ↦ G₂ (x + t • d) d d - G₂ x d d)
    (B := fun t ↦ M * t) (fun t ↦ (p2 t).sub_const _)
    (fun t ↦ by simpa using (hasDerivAt_id t).const_mul M) (by simp) (fun t _ ↦ b3 t)
  have s1 := norm_le_of_hasDerivAt (r := fun t ↦ G₁ (x + t • d) d - G₁ x d - t • G₂ x d d)
    (r' := fun t ↦ G₂ (x + t • d) d d - G₂ x d d) (B := fun t ↦ M * t ^ 2 / 2)
    (B' := fun t ↦ M * t) (fun t ↦ by
      have h := ((p1 t).sub_const (G₁ x d)).sub ((hasDerivAt_id t).smul_const (G₂ x d d))
      exact h.congr_deriv (by simp))
    (fun t ↦ by
      convert ((hasDerivAt_pow 2 t).const_mul M).div_const 2 using 1; ring) (by simp) s2
  have s0 := norm_le_of_hasDerivAt
    (r := fun t ↦ w (x + t • d) - w x - t • G₁ x d - (t ^ 2 / 2) • G₂ x d d)
    (r' := fun t ↦ G₁ (x + t • d) d - G₁ x d - t • G₂ x d d) (B := fun t ↦ M * t ^ 3 / 6)
    (B' := fun t ↦ M * t ^ 2 / 2) (fun t ↦ by
      have := (((p0 t).sub_const (w x)).sub ((hasDerivAt_id t).smul_const (G₁ x d))).sub
        (((hasDerivAt_pow 2 t).div_const 2).smul_const (G₂ x d d))
      exact this.congr_deriv (by simp))
    (fun t ↦ by
      convert ((hasDerivAt_pow 3 t).const_mul M).div_const 6 using 1; ring) (by simp) s1
  have := s0 1 ⟨zero_le_one, le_rfl⟩
  simp only [one_smul, one_pow, mul_one] at this
  exact (by simpa using this : _ ≤ M / 6).trans_eq (by simp only [M]; ring)


end General

section Gaussian

variable {ι : Type*} [Fintype ι]

local notation "𝔼" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian (EuclideanSpace ℝ ι)

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']

private lemma integrable_bilin_stdGaussian (B : 𝔼 →L[ℝ] 𝔼 →L[ℝ] F') :
    Integrable (fun g ↦ B g g) γ := by
  refine Integrable.mono' ((integrable_norm_pow_stdGaussian 2).const_mul ‖B‖)
    (by fun_prop) (ae_of_all _ fun g ↦ ?_)
  calc ‖B g g‖ ≤ ‖B‖ * ‖g‖ * ‖g‖ := B.le_opNorm₂ g g
    _ = ‖B‖ * ‖g‖ ^ 2 := by ring

private lemma integral_bilin_stdGaussian [CompleteSpace F'] (B : 𝔼 →L[ℝ] 𝔼 →L[ℝ] F') :
    ∫ g, B g g ∂γ = ∑ i, B (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ i) := by
  classical
  set e := EuclideanSpace.basisFun ι ℝ
  have hg : ∀ g : 𝔼, B g g = ∑ i, ∑ j, (⟪e i, g⟫ * ⟪e j, g⟫) • B (e i) (e j) := by
    intro g
    conv_lhs => rw [← e.sum_repr' g]
    simp only [map_sum, map_smul, sum_apply, smul_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm]
  have hint : ∀ i j, Integrable (fun g : 𝔼 ↦ ⟪e i, g⟫ * ⟪e j, g⟫) γ := by
    intro i j
    refine Integrable.mono' ((integrable_norm_pow_stdGaussian 2).const_mul (‖e i‖ * ‖e j‖))
      (by fun_prop) (ae_of_all _ fun g ↦ ?_)
    rw [norm_mul]
    calc ‖⟪e i, g⟫‖ * ‖⟪e j, g⟫‖ ≤ (‖e i‖ * ‖g‖) * (‖e j‖ * ‖g‖) := by
          gcongr <;> exact norm_inner_le_norm _ _
      _ = ‖e i‖ * ‖e j‖ * ‖g‖ ^ 2 := by ring
  rw [show (fun g ↦ B g g) = _ from funext hg]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (hint i j).smul_const _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hint i j).smul_const _]
  simp_rw [integral_smul_const, isIsotropic_stdGaussian.integral_inner_mul_inner, e.inner_eq_ite]
  simp
end Gaussian


section Taylor

variable {ι : Type*} [Fintype ι] {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [CompleteSpace F']

local notation "𝔼" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian (EuclideanSpace ℝ ι)

private lemma add_pow_three_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (α + β) ^ 3 ≤ 4 * (α ^ 3 + β ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg hα hβ) (sq_nonneg (α - β))]

/-- The second-order Taylor remainder of `w` at `x` with increment `d`. -/
private noncomputable def rem (w : 𝔼 → F') (x d : 𝔼) : F' :=
  w (x + d) - w x - fderiv ℝ w x d - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ w) x d d

/-- `P_h w(x) = w(x) - h Dw(x) b(x) + (h²/2) D²w(x)[b(x), b(x)] + h Δw(x) + E R`. -/
private lemma stepOp_eq {w : 𝔼 → F'} {L₁ C₂ C₃ : ℝ} (hw : HasBoundedDerivs w L₁ C₂ C₃) (b : 𝔼 → 𝔼)
    {h : ℝ} (hh : 0 < h) (x : 𝔼) :
    stepOp b h w x = w x - h • fderiv ℝ w x (b x) +
      (h ^ 2 / 2) • fderiv ℝ (fderiv ℝ w) x (b x) (b x) + h • Δ w x +
      ∫ g, rem w x (-(h • b x) + √(2 * h) • g) ∂γ := by
  set c := √(2 * h) with hc
  have hc2 : c ^ 2 = 2 * h := Real.sq_sqrt (by positivity)
  set D := fderiv ℝ w x
  set B := fderiv ℝ (fderiv ℝ w) x
  set v : 𝔼 := -(h • b x) with hv
  set L : 𝔼 →L[ℝ] F' := c • D + (c / 2) • B v + (c / 2) • B.flip v
  set K₀ : F' := w x + D v + (1 / 2 : ℝ) • B v v
  have hP : ∀ g, w (x + (v + c • g)) =
      K₀ + L g + (c ^ 2 / 2) • B g g + rem w x (v + c • g) := by
    intro g
    simp only [rem, K₀, L, D, B, map_add, map_smul, add_apply, smul_apply,
      ContinuousLinearMap.flip_apply]
    module
  have hstep : stepOp b h w x = ∫ g, w (x + (v + c • g)) ∂γ := by
    simp only [stepOp, v]
    congr 1; funext g; congr 1; abel
  have iw : Integrable (fun g ↦ w (x + (v + c • g))) γ := by
    simpa only [add_assoc] using integrable_comp_add_smul_stdGaussian hw.norm_sub_le (x + v) c
  have iL : Integrable (fun g ↦ L g) γ := L.integrable_comp IsGaussian.integrable_id
  have iB : Integrable (fun g ↦ (c ^ 2 / 2) • B g g) γ := (integrable_bilin_stdGaussian B).smul _
  have i1 : Integrable (fun g : 𝔼 ↦ K₀ + L g) γ := (integrable_const _).add iL
  have i2 : Integrable (fun g ↦ K₀ + L g + (c ^ 2 / 2) • B g g) γ := i1.add iB
  have iR : Integrable (fun g ↦ rem w x (v + c • g)) γ := by
    refine (iw.sub i2).congr (ae_of_all _ fun g ↦ ?_)
    simp only [Pi.sub_apply, hP g]
    abel
  rw [hstep, integral_congr_ae (ae_of_all _ hP), integral_add i2 iR, integral_add i1 iB,
    integral_add (integrable_const _) iL,
    integral_const, L.integral_comp_comm (φ := fun g : 𝔼 ↦ g) IsGaussian.integrable_id,
    integral_smul,
    integral_bilin_stdGaussian, ← laplacian_eq_sum_fderiv_fderiv (EuclideanSpace.basisFun ι ℝ)]
  simp only [probReal_univ, one_smul, integral_id_stdGaussian, map_zero, add_zero, hc2, K₀,
    hv, map_neg, map_smul, neg_apply, smul_apply]
  module

omit [CompleteSpace F'] in
/-- `‖E R‖ ≤ (2C₃/3) (h³ ‖b(x)‖³ + (2h)^{3/2} E ‖G‖³)`. -/
private lemma norm_integral_rem_le {w : 𝔼 → F'} {L₁ C₂ C₃ : ℝ} (hw : HasBoundedDerivs w L₁ C₂ C₃)
    (b : 𝔼 → 𝔼) {h : ℝ} (hh : 0 < h) (x : 𝔼) :
    ‖∫ g, rem w x (-(h • b x) + √(2 * h) • g) ∂γ‖ ≤
      2 * C₃ / 3 * (h ^ 3 * ‖b x‖ ^ 3 + √(2 * h) ^ 3 * ∫ g, ‖g‖ ^ 3 ∂γ) := by
  have hC₃ : 0 ≤ C₃ := (norm_nonneg _).trans (hw.norm_iteratedFDeriv_three_le 0)
  have hC : ∀ y, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ w)) y‖ ≤ C₃ := fun y ↦
    (norm_iteratedFDeriv_three_eq w y) ▸ hw.norm_iteratedFDeriv_three_le y
  set c := √(2 * h)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hpt : ∀ g, ‖rem w x (-(h • b x) + c • g)‖ ≤
      2 * C₃ / 3 * (h ^ 3 * ‖b x‖ ^ 3) + 2 * C₃ / 3 * c ^ 3 * ‖g‖ ^ 3 := by
    intro g
    have n1 : ‖-(h • b x) + c • g‖ ≤ h * ‖b x‖ + c * ‖g‖ := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg hh.le, Real.norm_of_nonneg hc]
    have n3 : ‖-(h • b x) + c • g‖ ^ 3 ≤ 4 * ((h * ‖b x‖) ^ 3 + (c * ‖g‖) ^ 3) :=
      (pow_le_pow_left₀ (norm_nonneg _) n1 3).trans
        (add_pow_three_le (by positivity) (by positivity))
    calc ‖rem w x (-(h • b x) + c • g)‖ ≤ C₃ / 6 * ‖-(h • b x) + c • g‖ ^ 3 :=
          norm_taylor_two_le hw.contDiff hC x _
      _ ≤ C₃ / 6 * (4 * ((h * ‖b x‖) ^ 3 + (c * ‖g‖) ^ 3)) := by gcongr
      _ = _ := by ring
  have iρ : Integrable (fun g : 𝔼 ↦
      2 * C₃ / 3 * (h ^ 3 * ‖b x‖ ^ 3) + 2 * C₃ / 3 * c ^ 3 * ‖g‖ ^ 3) γ :=
    (integrable_const _).add ((integrable_norm_pow_stdGaussian 3).const_mul _)
  refine (norm_integral_le_of_norm_le iρ (ae_of_all _ hpt)).trans_eq ?_
  rw [integral_add (integrable_const _) ((integrable_norm_pow_stdGaussian 3).const_mul _),
    integral_const, integral_const_mul]
  simp only [probReal_univ, one_smul]
  ring

end Taylor



end TaylorAux

variable {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F]

/-- **Taylor consistency**: `‖𝓛_b w(x) - (P_h w(x) - w(x))/h‖ ≤
(h/2) C₂ ‖b(x)‖² + (2C₃/3) (h² ‖b(x)‖³ + 2^{3/2} √h E‖G‖³)` for `‖D²w‖ ≤ C₂`, `‖D³w‖ ≤ C₃`. -/
theorem norm_generator_sub_stepOp_le {w : EuclideanSpace ℝ ι → F} {L₁ C₂ C₃ : ℝ}
    (hw : HasBoundedDerivs w L₁ C₂ C₃) (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) {h : ℝ}
    (hh : 0 < h) (x : EuclideanSpace ℝ ι) :
    ‖generator b w x - h⁻¹ • (stepOp b h w x - w x)‖ ≤
      h / 2 * C₂ * ‖b x‖ ^ 2 + 2 * C₃ / 3 * (h ^ 2 * ‖b x‖ ^ 3 +
        2 * √2 * √h * ∫ g, ‖g‖ ^ 3 ∂stdGaussian (EuclideanSpace ℝ ι)) := by
  have e := TaylorAux.stepOp_eq hw b hh x
  set R := ∫ g, TaylorAux.rem w x (-(h • b x) + √(2 * h) • g) ∂stdGaussian (EuclideanSpace ℝ ι)
  set B := fderiv ℝ (fderiv ℝ w) x
  have key : generator b w x - h⁻¹ • (stepOp b h w x - w x) =
      -((h / 2) • B (b x) (b x)) - h⁻¹ • R := by
    rw [e, generator]
    have hk : h⁻¹ * h = 1 := inv_mul_cancel₀ hh.ne'
    linear_combination (norm := module)
      -hk • (Δ w x - fderiv ℝ w x (b x) + (h / 2) • B (b x) (b x))
  have hB : ‖B (b x) (b x)‖ ≤ C₂ * ‖b x‖ ^ 2 := by
    have hB' : ‖B‖ ≤ C₂ :=
      (norm_iteratedFDeriv_two_eq w x) ▸ hw.norm_iteratedFDeriv_two_le x
    calc ‖B (b x) (b x)‖ ≤ ‖B‖ * ‖b x‖ * ‖b x‖ := B.le_opNorm₂ _ _
      _ ≤ C₂ * ‖b x‖ * ‖b x‖ := by gcongr
      _ = C₂ * ‖b x‖ ^ 2 := by ring
  have hR := TaylorAux.norm_integral_rem_le hw b hh x
  have hc3 : √(2 * h) ^ 3 = 2 * h * (√2 * √h) := by
    rw [pow_succ, Real.sq_sqrt (by positivity), Real.sqrt_mul (by norm_num)]
  rw [key]
  calc ‖-((h / 2) • B (b x) (b x)) - h⁻¹ • R‖ ≤ ‖(h / 2) • B (b x) (b x)‖ + ‖h⁻¹ • R‖ := by
        simpa using norm_sub_le (-((h / 2) • B (b x) (b x))) (h⁻¹ • R)
    _ ≤ h / 2 * (C₂ * ‖b x‖ ^ 2) + h⁻¹ * (2 * C₃ / 3 * (h ^ 3 * ‖b x‖ ^ 3 +
          √(2 * h) ^ 3 * ∫ g, ‖g‖ ^ 3 ∂stdGaussian (EuclideanSpace ℝ ι))) := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (by positivity)]
        gcongr
    _ = _ := by
        rw [hc3]
        field_simp

/-- The **mollified drift** `b_a(x) = E ∇V(x + aG)`, for a standard Gaussian `G` on `ℝ^ι`. -/
noncomputable def mollifiedDrift (V : EuclideanSpace ℝ ι → ℝ) (a : ℝ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  ∫ g, gradient V (x + a • g) ∂stdGaussian (EuclideanSpace ℝ ι)

/-- The **equation error** `s u - 𝓛_V u - f` of `u` for the source `f`. -/
noncomputable def equationError (V : EuclideanSpace ℝ ι → ℝ) (s : ℝ)
    (u f : EuclideanSpace ℝ ι → F) (x : EuclideanSpace ℝ ι) : F :=
  s • u x - generator (gradient V) u x - f x

omit [CompleteSpace F] in
/-- The equation error of `u` of polynomial growth through order two, for a source `f` of
polynomial growth, has polynomial growth. -/
theorem IsConvexPotential.hasPolyGrowth_equationError {V : EuclideanSpace ℝ ι → ℝ} {κ Λ : ℝ}
    (hV : IsConvexPotential V κ Λ) (s : ℝ) {u f : EuclideanSpace ℝ ι → F}
    (hu : HasPolyGrowth 2 u) (hf : HasPolyGrowth 0 f) :
    HasPolyGrowth 0 (equationError V s u f) :=
  (((hu.mono (Nat.zero_le _)).const_smul s).sub
    (hV.hasPolyGrowth_generator (Nat.zero_le 1) hu)).sub hf

namespace MollifyAux

open TaylorAux

local notation "𝔼" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian (EuclideanSpace ℝ ι)

private lemma integrable_exp_neg_mul_sq_norm {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : 𝔼 ↦ Real.exp (-b * ‖z‖ ^ 2)) := by
  simpa using integrable_exp_neg_mul_sq_norm_add_inner (0 : 𝔼) hb

/-- Change of variables: `E Ψ(G) = ∫ ρ(z - y) Ψ(z - y) dz` for every shift `y`. -/
private lemma integral_stdGaussian_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Ψ : 𝔼 → G) (y : 𝔼) : ∫ g, Ψ g ∂γ = ∫ z, stdGaussianDensity (z - y) • Ψ (z - y) := by
  rw [stdGaussian_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
    continuous_stdGaussianDensity.measurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (stdGaussianDensity_pos _).le]
  exact (integral_sub_right_eq_self (fun z ↦ stdGaussianDensity z • Ψ z) y).symm

private lemma exp_shift_le (z y : 𝔼) :
    Real.exp (-(1 / 4) * ‖z - y‖ ^ 2) ≤
      Real.exp (‖y‖ ^ 2 / 4) * Real.exp (-(1 / 8) * ‖z‖ ^ 2) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h' : ‖z‖ ≤ ‖z - y‖ + ‖y‖ := by
    have := norm_le_insert' z y; linarith
  nlinarith [norm_nonneg (z - y), norm_nonneg y, norm_nonneg z, sq_nonneg (‖z - y‖ - ‖y‖)]

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W G : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- The lift `liftBil B T f v = B (T v) f` of a bilinear map. -/
private noncomputable def liftBil (B : W →L[ℝ] F' →L[ℝ] G) :
    (𝔼 →L[ℝ] W) →L[ℝ] F' →L[ℝ] (𝔼 →L[ℝ] G) :=
  ((ContinuousLinearMap.compL ℝ 𝔼 W G) ∘L B.flip).flip

@[simp] private lemma liftBil_apply (B : W →L[ℝ] F' →L[ℝ] G) (T : 𝔼 →L[ℝ] W) (f : F') (v : 𝔼) :
    liftBil B T f v = B (T v) f := rfl

/-- The kernel integral `x ↦ ∫ B (ψ (z - a⁻¹ x)) (H (a z)) dz`. -/
private noncomputable def kint (B : W →L[ℝ] F' →L[ℝ] G) (ψ : 𝔼 → W) (H : 𝔼 → F') (a : ℝ) (x : 𝔼) :
    G :=
  ∫ z, B (ψ (z - a⁻¹ • x)) (H (a • z))

private lemma integrable_kernel (B : W →L[ℝ] F' →L[ℝ] G) {ψ : 𝔼 → W} (hψc : Continuous ψ) {K : ℝ}
    (hψb : ∀ w, ‖ψ w‖ ≤ K * Real.exp (-(1 / 4) * ‖w‖ ^ 2)) {H : 𝔼 → F'} (hH : Continuous H)
    {Λ : ℝ} (hHb : ∀ z, ‖H z‖ ≤ Λ) (a : ℝ) (y : 𝔼) :
    Integrable fun z ↦ B (ψ (z - y)) (H (a • z)) := by
  have hint : Integrable fun z : 𝔼 ↦ ‖B‖ * K * Λ * Real.exp (-(1 / 4) * ‖z - y‖ ^ 2) :=
    ((integrable_exp_neg_mul_sq_norm (by norm_num : (0 : ℝ) < 1 / 4)).comp_sub_right y).const_mul
      _
  refine hint.mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  calc ‖B (ψ (z - y)) (H (a • z))‖ ≤ ‖B‖ * ‖ψ (z - y)‖ * ‖H (a • z)‖ := B.le_opNorm₂ _ _
    _ ≤ ‖B‖ * (K * Real.exp (-(1 / 4) * ‖z - y‖ ^ 2)) * Λ :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hψb _) (norm_nonneg _)) (hHb _) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hψb _)))
    _ = _ := by ring


private lemma exp_shift_le_of_norm_le {y : 𝔼} {R : ℝ} (hy : ‖y‖ ≤ R) (z : 𝔼) :
    Real.exp (-(1 / 4) * ‖z - y‖ ^ 2) ≤
      Real.exp (R ^ 2 / 4) * Real.exp (-(1 / 8) * ‖z‖ ^ 2) := by
  refine (exp_shift_le z y).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  refine Real.exp_le_exp.2 ?_
  have := norm_nonneg y
  nlinarith

private lemma hasFDerivAt_kernel (B : W →L[ℝ] F' →L[ℝ] G) {ψ : 𝔼 → W} {ψ' : 𝔼 → 𝔼 →L[ℝ] W}
    (hψ : ∀ w, HasFDerivAt ψ (ψ' w) w) (H : 𝔼 → F') (a : ℝ) (z x : 𝔼) :
    HasFDerivAt (fun x ↦ B (ψ (z - a⁻¹ • x)) (H (a • z)))
      (-(a⁻¹) • liftBil B (ψ' (z - a⁻¹ • x)) (H (a • z))) x := by
  have h1 : HasFDerivAt (fun x : 𝔼 ↦ z - a⁻¹ • x) (-(a⁻¹ • ContinuousLinearMap.id ℝ 𝔼)) x := by
    exact ((hasFDerivAt_id x).const_smul a⁻¹).const_sub z
  have h2 := ((B.flip (H (a • z))).hasFDerivAt).comp x ((hψ (z - a⁻¹ • x)).comp x h1)
  refine h2.congr_fderiv ?_
  ext v
  simp

private lemma hasFDerivAt_kint (B : W →L[ℝ] F' →L[ℝ] G) {ψ : 𝔼 → W} {ψ' : 𝔼 → 𝔼 →L[ℝ] W}
    (hψ : ∀ w, HasFDerivAt ψ (ψ' w) w) (hψ'c : Continuous ψ') {K : ℝ}
    (hψb : ∀ w, ‖ψ w‖ ≤ K * Real.exp (-(1 / 4) * ‖w‖ ^ 2))
    (hψ'b : ∀ w, ‖ψ' w‖ ≤ K * Real.exp (-(1 / 4) * ‖w‖ ^ 2)) {H : 𝔼 → F'} (hH : Continuous H)
    {Λ : ℝ} (hHb : ∀ z, ‖H z‖ ≤ Λ) (a : ℝ) (x₀ : 𝔼) :
    HasFDerivAt (kint B ψ H a) (-(a⁻¹) • kint (liftBil B) ψ' H a x₀) x₀ := by
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun w ↦ (hψ w).continuousAt
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (hψb 0)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hHb 0)
  set R := |a⁻¹| * (‖x₀‖ + 1)
  have hint : Integrable fun z : 𝔼 ↦ |a⁻¹| * ‖liftBil (ι := ι) B‖ * K * Λ * Real.exp (R ^ 2 / 4) *
      Real.exp (-(1 / 8) * ‖z‖ ^ 2) :=
    (integrable_exp_neg_mul_sq_norm (by norm_num : (0 : ℝ) < 1 / 8)).const_mul _
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x z ↦ B (ψ (z - a⁻¹ • x)) (H (a • z)))
    (F' := fun x z ↦ -(a⁻¹) • liftBil B (ψ' (z - a⁻¹ • x)) (H (a • z)))
    (Metric.ball_mem_nhds x₀ one_pos)
    (Filter.Eventually.of_forall fun x ↦
      (integrable_kernel B hψc hψb hH hHb a _).aestronglyMeasurable)
    (integrable_kernel B hψc hψb hH hHb a _) (by fun_prop) (ae_of_all _ fun z x hx ↦ ?_) hint
    (ae_of_all _ fun z x _ ↦ hasFDerivAt_kernel B hψ H a z x)
  · rw [integral_smul] at key
    exact key
  have hx' : ‖a⁻¹ • x‖ ≤ R := by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := norm_le_insert' x x₀
    have := (Metric.mem_ball.1 hx)
    rw [dist_eq_norm] at this
    linarith
  calc ‖-(a⁻¹) • liftBil B (ψ' (z - a⁻¹ • x)) (H (a • z))‖
      ≤ |a⁻¹| * (‖liftBil (ι := ι) B‖ * ‖ψ' (z - a⁻¹ • x)‖ * ‖H (a • z)‖) := by
        rw [norm_smul, norm_neg, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((liftBil (ι := ι) B).le_opNorm₂ _ _) (abs_nonneg _)
    _ ≤ |a⁻¹| * (‖liftBil (ι := ι) B‖ *
          (K * (Real.exp (R ^ 2 / 4) * Real.exp (-(1 / 8) * ‖z‖ ^ 2))) * Λ) := by
        gcongr
        · exact (hψ'b _).trans (mul_le_mul_of_nonneg_left (exp_shift_le_of_norm_le hx' z) hK)
        · exact hHb _
    _ = _ := by ring


private lemma continuous_kint (B : W →L[ℝ] F' →L[ℝ] G) {ψ : 𝔼 → W} (hψc : Continuous ψ) {K : ℝ}
    (hψb : ∀ w, ‖ψ w‖ ≤ K * Real.exp (-(1 / 4) * ‖w‖ ^ 2)) {H : 𝔼 → F'} (hH : Continuous H)
    {Λ : ℝ} (hHb : ∀ z, ‖H z‖ ≤ Λ) (a : ℝ) : Continuous (kint B ψ H a) := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (hψb 0)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  set R := |a⁻¹| * (‖x₀‖ + 1)
  have hint : Integrable fun z : 𝔼 ↦ ‖B‖ * K * Λ * Real.exp (R ^ 2 / 4) *
      Real.exp (-(1 / 8) * ‖z‖ ^ 2) :=
    (integrable_exp_neg_mul_sq_norm (by norm_num : (0 : ℝ) < 1 / 8)).const_mul _
  refine continuousAt_of_dominated (F := fun x z ↦ B (ψ (z - a⁻¹ • x)) (H (a • z)))
    (Filter.Eventually.of_forall fun x ↦
      (integrable_kernel B hψc hψb hH hHb a _).aestronglyMeasurable)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ one_pos) fun x hx ↦
      ae_of_all _ fun z ↦ ?_) hint
    (ae_of_all _ fun z ↦ (by fun_prop : Continuous fun x ↦ B (ψ (z - a⁻¹ • x)) (H (a • z)))
      |>.continuousAt)
  have hx' : ‖a⁻¹ • x‖ ≤ R := by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := norm_le_insert' x x₀
    have := (Metric.mem_ball.1 hx)
    rw [dist_eq_norm] at this
    linarith
  calc ‖B (ψ (z - a⁻¹ • x)) (H (a • z))‖ ≤ ‖B‖ * ‖ψ (z - a⁻¹ • x)‖ * ‖H (a • z)‖ :=
        B.le_opNorm₂ _ _
    _ ≤ ‖B‖ * (K * (Real.exp (R ^ 2 / 4) * Real.exp (-(1 / 8) * ‖z‖ ^ 2))) * Λ := by
        gcongr
        · exact (hψb _).trans (mul_le_mul_of_nonneg_left (exp_shift_le_of_norm_le hx' z) hK)
        · exact hHb _
    _ = _ := by ring

/-- `Dρ(w) = -ρ(w) ⟪w, ·⟫`. -/
private noncomputable def dens1 (w : 𝔼) : 𝔼 →L[ℝ] ℝ := -(stdGaussianDensity w) • innerSL ℝ w

/-- The real inner product as a continuous bilinear map. -/
private noncomputable def ipL : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ := innerSL ℝ

@[simp] private lemma ipL_apply (u v : 𝔼) : ipL u v = ⟪u, v⟫ := rfl

/-- `D²ρ(w) = ρ(w) (⟪w, ·⟫ ⟪w, ·⟫ - ⟪·, ·⟫)`. -/
private noncomputable def dens2 (w : 𝔼) : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ :=
  stdGaussianDensity w • ((ipL w).smulRight (ipL w) - ipL)

@[simp] private lemma dens1_apply (w u : 𝔼) : dens1 w u = -(stdGaussianDensity w * ⟪w, u⟫) := by
  simp [dens1]

@[simp] private lemma dens2_apply (w u v : 𝔼) :
    dens2 w u v = stdGaussianDensity w * (⟪w, u⟫ * ⟪w, v⟫ - ⟪u, v⟫) := by
  simp [dens2]

private lemma hasFDerivAt_dens (w : 𝔼) : HasFDerivAt stdGaussianDensity (dens1 w) w := by
  have h := (((hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_mul (-(1 / 2 : ℝ))).exp).const_mul
    (stdGaussianConst ι)
  refine h.congr_fderiv ?_
  ext u
  simp [dens1, stdGaussianDensity]
  ring

private lemma hasFDerivAt_dens1 (w : 𝔼) : HasFDerivAt dens1 (dens2 w) w := by
  have h := ((hasFDerivAt_dens w).neg).smul ((ipL (ι := ι)).hasFDerivAt (x := w))
  refine h.congr_fderiv ?_
  ext u v
  simp [dens2]
  ring

private lemma continuous_dens1 : Continuous (dens1 (ι := ι)) :=
  continuous_iff_continuousAt.2 fun w ↦ (hasFDerivAt_dens1 w).continuousAt

private lemma continuous_dens2 : Continuous (dens2 (ι := ι)) := by
  unfold dens2
  have : Continuous fun w : 𝔼 ↦ (ipL w).smulRight (ipL w) :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ 𝔼 (𝔼 →L[ℝ] ℝ)).continuous₂.comp
      (ipL.continuous.prodMk ipL.continuous) :)
  exact continuous_stdGaussianDensity.smul (this.sub continuous_const)


private lemma exp_mul_sq_add_one_le (t : ℝ) :
    Real.exp (-(1 / 2) * t ^ 2) * (t ^ 2 + 1) ≤ 4 * Real.exp (-(1 / 4) * t ^ 2) := by
  have h1 : t ^ 2 + 1 ≤ 4 * Real.exp (t ^ 2 / 4) := by
    have := Real.add_one_le_exp (t ^ 2 / 4); linarith
  have h2 : Real.exp (-(1 / 2) * t ^ 2) * Real.exp (t ^ 2 / 4) = Real.exp (-(1 / 4) * t ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  calc Real.exp (-(1 / 2) * t ^ 2) * (t ^ 2 + 1)
      ≤ Real.exp (-(1 / 2) * t ^ 2) * (4 * Real.exp (t ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = _ := by rw [← h2]; ring

private lemma norm_le_dens_mul (w : 𝔼) {f : ℝ} (hf : f ≤ ‖w‖ ^ 2 + 1) :
    stdGaussianDensity w * f ≤ 4 * stdGaussianConst ι * Real.exp (-(1 / 4) * ‖w‖ ^ 2) := by
  have := exp_mul_sq_add_one_le ‖w‖
  calc stdGaussianDensity w * f ≤ stdGaussianDensity w * (‖w‖ ^ 2 + 1) :=
        mul_le_mul_of_nonneg_left hf (stdGaussianDensity_pos w).le
    _ = stdGaussianConst ι * (Real.exp (-(1 / 2) * ‖w‖ ^ 2) * (‖w‖ ^ 2 + 1)) := by
        rw [stdGaussianDensity]; ring
    _ ≤ stdGaussianConst ι * (4 * Real.exp (-(1 / 4) * ‖w‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left this stdGaussianConst_pos.le
    _ = _ := by ring

private lemma norm_dens_le (w : 𝔼) :
    ‖stdGaussianDensity w‖ ≤ 4 * stdGaussianConst ι * Real.exp (-(1 / 4) * ‖w‖ ^ 2) := by
  rw [Real.norm_of_nonneg (stdGaussianDensity_pos w).le, ← mul_one (stdGaussianDensity w)]
  exact norm_le_dens_mul w (by nlinarith [sq_nonneg ‖w‖])

private lemma norm_dens1_le (w : 𝔼) :
    ‖dens1 w‖ ≤ 4 * stdGaussianConst ι * Real.exp (-(1 / 4) * ‖w‖ ^ 2) := by
  rw [dens1, norm_smul, norm_neg, Real.norm_of_nonneg (stdGaussianDensity_pos w).le,
    innerSL_apply_norm]
  exact norm_le_dens_mul w (by nlinarith [sq_nonneg (‖w‖ - 1)])

private lemma norm_dens2_le (w : 𝔼) :
    ‖dens2 w‖ ≤ 4 * stdGaussianConst ι * Real.exp (-(1 / 4) * ‖w‖ ^ 2) := by
  rw [dens2, norm_smul, Real.norm_of_nonneg (stdGaussianDensity_pos w).le]
  refine norm_le_dens_mul w ?_
  refine (norm_sub_le _ _).trans ?_
  rw [ContinuousLinearMap.norm_smulRight_apply]
  have h1 : ‖ipL w‖ = ‖w‖ := innerSL_apply_norm ℝ w
  have h2 : ‖(ipL : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ)‖ ≤ 1 := norm_innerSL_le ℝ
  rw [h1]; nlinarith


private lemma integrable_inner_stdGaussian (u : 𝔼) : Integrable (fun g : 𝔼 ↦ ⟪g, u⟫) γ :=
  (isIsotropic_stdGaussian.integrable_inner u).congr (ae_of_all _ fun _ ↦ real_inner_comm _ _)

private lemma integrable_inner_mul_inner_stdGaussian (u v : 𝔼) :
    Integrable (fun g : 𝔼 ↦ ⟪g, u⟫ * ⟪g, v⟫) γ :=
  (isIsotropic_stdGaussian.integrable_inner_mul_inner u v).congr
    (ae_of_all _ fun g ↦ by simp only; rw [real_inner_comm g u, real_inner_comm g v])

/-- `E ⟪G, u⟫ ⟪G, v⟫ = ⟪u, v⟫`. -/
private lemma integral_inner_mul_inner_stdGaussian' (u v : 𝔼) :
    ∫ g, ⟪g, u⟫ * ⟪g, v⟫ ∂γ = ⟪u, v⟫ := by
  rw [← isIsotropic_stdGaussian.integral_inner_mul_inner u v]
  congr 1 with g
  rw [real_inner_comm g u, real_inner_comm g v]

/-- `E |⟪G, u⟫| ≤ ‖u‖`. -/
private lemma integral_abs_inner_le (u : 𝔼) : ∫ g, |⟪g, u⟫| ∂γ ≤ ‖u‖ := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hpt : ∀ g : 𝔼, |⟪g, u⟫| ≤ (⟪g, u⟫ * ⟪g, u⟫) / (2 * ‖u‖) + ‖u‖ / 2 := by
    intro g
    rw [div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (|⟪g, u⟫| - ‖u‖), sq_abs ⟪g, u⟫]
  calc ∫ g, |⟪g, u⟫| ∂γ ≤ ∫ g, ((⟪g, u⟫ * ⟪g, u⟫) / (2 * ‖u‖) + ‖u‖ / 2) ∂γ :=
        integral_mono (integrable_inner_stdGaussian u).abs
          (((integrable_inner_mul_inner_stdGaussian u u).div_const _).add (integrable_const _))
          hpt
    _ = ‖u‖ := by
        rw [integral_add ((integrable_inner_mul_inner_stdGaussian u u).div_const _)
          (integrable_const _), integral_div, integral_inner_mul_inner_stdGaussian',
          real_inner_self_eq_norm_sq]
        simp only [integral_const, probReal_univ, one_smul]
        field_simp
        ring

/-- `E |⟪G, u⟫ ⟪G, v⟫| ≤ ‖u‖ ‖v‖`. -/
private lemma integral_abs_inner_mul_inner_le (u v : 𝔼) :
    ∫ g, |⟪g, u⟫ * ⟪g, v⟫| ∂γ ≤ ‖u‖ * ‖v‖ := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hpt : ∀ g : 𝔼, |⟪g, u⟫ * ⟪g, v⟫| ≤
      (‖v‖ ^ 2 * (⟪g, u⟫ * ⟪g, u⟫) + ‖u‖ ^ 2 * (⟪g, v⟫ * ⟪g, v⟫)) / (2 * (‖u‖ * ‖v‖)) := by
    intro g
    rw [le_div_iff₀ (by positivity), abs_mul]
    nlinarith [sq_nonneg (‖v‖ * |⟪g, u⟫| - ‖u‖ * |⟪g, v⟫|), sq_abs ⟪g, u⟫, sq_abs ⟪g, v⟫]
  have hi : Integrable (fun g : 𝔼 ↦ ‖v‖ ^ 2 * (⟪g, u⟫ * ⟪g, u⟫) +
      ‖u‖ ^ 2 * (⟪g, v⟫ * ⟪g, v⟫)) γ :=
    ((integrable_inner_mul_inner_stdGaussian u u).const_mul _).add
      ((integrable_inner_mul_inner_stdGaussian v v).const_mul _)
  calc ∫ g, |⟪g, u⟫ * ⟪g, v⟫| ∂γ ≤ ∫ g, (‖v‖ ^ 2 * (⟪g, u⟫ * ⟪g, u⟫) +
        ‖u‖ ^ 2 * (⟪g, v⟫ * ⟪g, v⟫)) / (2 * (‖u‖ * ‖v‖)) ∂γ :=
        integral_mono (integrable_inner_mul_inner_stdGaussian u v).abs (hi.div_const _) hpt
    _ = ‖u‖ * ‖v‖ := by
        rw [integral_div, integral_add ((integrable_inner_mul_inner_stdGaussian u u).const_mul _)
          ((integrable_inner_mul_inner_stdGaussian v v).const_mul _), integral_const_mul,
          integral_const_mul, integral_inner_mul_inner_stdGaussian',
          integral_inner_mul_inner_stdGaussian', real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq]
        field_simp
        ring

/-- `E |⟪G, u⟫ ⟪G, v⟫ - ⟪u, v⟫| ≤ 2 ‖u‖ ‖v‖`. -/
private lemma integral_abs_inner_mul_inner_sub_le (u v : 𝔼) :
    ∫ g, |⟪g, u⟫ * ⟪g, v⟫ - ⟪u, v⟫| ∂γ ≤ 2 * (‖u‖ * ‖v‖) := by
  have hi := (integrable_inner_mul_inner_stdGaussian u v).abs
  calc ∫ g, |⟪g, u⟫ * ⟪g, v⟫ - ⟪u, v⟫| ∂γ ≤ ∫ g, (|⟪g, u⟫ * ⟪g, v⟫| + |⟪u, v⟫|) ∂γ :=
        integral_mono ((integrable_inner_mul_inner_stdGaussian u v).sub
          (integrable_const _)).abs (hi.add (integrable_const _)) fun g ↦ abs_sub _ _
    _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := by
        rw [integral_add hi (integrable_const _)]
        simp only [integral_const, probReal_univ, one_smul]
        exact add_le_add (integral_abs_inner_mul_inner_le u v) (abs_real_inner_le_norm u v)
    _ = _ := by ring


omit [Fintype ι] in
private lemma add_smul_sub_inv_smul {a : ℝ} (ha : a ≠ 0) (x z : 𝔼) :
    x + a • (z - a⁻¹ • x) = a • z := by
  rw [smul_sub, smul_smul, mul_inv_cancel₀ ha, one_smul, add_sub_cancel]

/-- The scalar multiplication `ℝ × F' → F'` as a bilinear map. -/
private noncomputable abbrev B₀ : ℝ →L[ℝ] F' →L[ℝ] F' := ContinuousLinearMap.lsmul ℝ ℝ

/-- The bilinear map `(T, f) ↦ (v ↦ T v • f)`. -/
private noncomputable abbrev B₁ : (EuclideanSpace ℝ ι →L[ℝ] ℝ) →L[ℝ] F' →L[ℝ]
    (EuclideanSpace ℝ ι →L[ℝ] F') :=
  liftBil B₀

/-- The bilinear map `(T, f) ↦ (u ↦ v ↦ T u v • f)`. -/
private noncomputable abbrev B₂ :
    (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) →L[ℝ] F' →L[ℝ]
      (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] F') :=
  liftBil B₁

private lemma gaussianSmooth_eq_kint {H : 𝔼 → F'} {a : ℝ} (ha : a ≠ 0) :
    gaussianSmooth a H = kint B₀ stdGaussianDensity H a := by
  funext x
  rw [gaussianSmooth, integral_stdGaussian_eq _ (a⁻¹ • x)]
  simp [kint, add_smul_sub_inv_smul ha]

variable {H : EuclideanSpace ℝ ι → F'} {Λ : ℝ}

private lemma kint_dens1_apply (hH : Continuous H) (hHb : ∀ z, ‖H z‖ ≤ Λ) {a : ℝ} (ha : a ≠ 0)
    (x u : 𝔼) :
    kint B₁ dens1 H a x u = -∫ g, ⟪g, u⟫ • H (x + a • g) ∂γ := by
  rw [kint, ContinuousLinearMap.integral_apply
    (integrable_kernel _ continuous_dens1 norm_dens1_le hH hHb a _),
    integral_stdGaussian_eq _ (a⁻¹ • x), ← integral_neg]
  congr 1 with z
  simp [add_smul_sub_inv_smul ha, smul_smul]

private lemma kint_dens2_apply (hH : Continuous H) (hHb : ∀ z, ‖H z‖ ≤ Λ) {a : ℝ} (ha : a ≠ 0)
    (x u v : 𝔼) :
    kint (B₂) dens2 H a x u v =
      ∫ g, (⟪g, u⟫ * ⟪g, v⟫ - ⟪u, v⟫) • H (x + a • g) ∂γ := by
  have hi := integrable_kernel (B₂) continuous_dens2 norm_dens2_le hH hHb a
    (a⁻¹ • x)
  rw [kint, ContinuousLinearMap.integral_apply hi, ContinuousLinearMap.integral_apply
    (hi.apply_continuousLinearMap u), integral_stdGaussian_eq _ (a⁻¹ • x)]
  congr 1 with z
  simp [add_smul_sub_inv_smul ha, smul_smul]

private lemma norm_kint_dens1_le (hH : Continuous H) (hHb : ∀ z, ‖H z‖ ≤ Λ) {a : ℝ} (ha : a ≠ 0)
    (x : 𝔼) : ‖kint B₁ dens1 H a x‖ ≤ Λ := by
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hHb 0)
  refine ContinuousLinearMap.opNorm_le_bound _ hΛ fun u ↦ ?_
  rw [kint_dens1_apply hH hHb ha, norm_neg]
  calc ‖∫ g, ⟪g, u⟫ • H (x + a • g) ∂γ‖ ≤ ∫ g, |⟪g, u⟫| * Λ ∂γ :=
        norm_integral_le_of_norm_le ((integrable_inner_stdGaussian u).abs.mul_const Λ)
          (ae_of_all _ fun g ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hHb _) (abs_nonneg _))
    _ = (∫ g, |⟪g, u⟫| ∂γ) * Λ := integral_mul_const _ _
    _ ≤ ‖u‖ * Λ := mul_le_mul_of_nonneg_right (integral_abs_inner_le u) hΛ
    _ = Λ * ‖u‖ := mul_comm _ _

private lemma norm_kint_dens2_le (hH : Continuous H) (hHb : ∀ z, ‖H z‖ ≤ Λ) {a : ℝ} (ha : a ≠ 0)
    (x : 𝔼) : ‖kint (B₂) dens2 H a x‖ ≤ 2 * Λ := by
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hHb 0)
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun u v ↦ ?_
  rw [kint_dens2_apply hH hHb ha]
  have hi : Integrable (fun g : 𝔼 ↦ |⟪g, u⟫ * ⟪g, v⟫ - ⟪u, v⟫|) γ :=
    ((integrable_inner_mul_inner_stdGaussian u v).sub (integrable_const _)).abs
  calc ‖∫ g, (⟪g, u⟫ * ⟪g, v⟫ - ⟪u, v⟫) • H (x + a • g) ∂γ‖
      ≤ ∫ g, |⟪g, u⟫ * ⟪g, v⟫ - ⟪u, v⟫| * Λ ∂γ :=
        norm_integral_le_of_norm_le (hi.mul_const Λ)
          (ae_of_all _ fun g ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hHb _) (abs_nonneg _))
    _ = (∫ g, |⟪g, u⟫ * ⟪g, v⟫ - ⟪u, v⟫| ∂γ) * Λ := integral_mul_const _ _
    _ ≤ (2 * (‖u‖ * ‖v‖)) * Λ :=
        mul_le_mul_of_nonneg_right (integral_abs_inner_mul_inner_sub_le u v) hΛ
    _ = 2 * Λ * ‖u‖ * ‖v‖ := by ring

/-- The two kernel derivatives of `T_a H`, `x ↦ -a⁻¹ K₁(x)` and `x ↦ a⁻² K₂(x)`. -/
private lemma hasFDerivAt_gaussianSmooth_kint (hH : Continuous H) (hHb : ∀ z, ‖H z‖ ≤ Λ) {a : ℝ}
    (ha : a ≠ 0) (x : 𝔼) :
    HasFDerivAt (gaussianSmooth a H) (-(a⁻¹) • kint B₁ dens1 H a x) x := by
  rw [gaussianSmooth_eq_kint ha]
  exact hasFDerivAt_kint B₀ hasFDerivAt_dens continuous_dens1 norm_dens_le norm_dens1_le hH hHb
    a x

private lemma hasFDerivAt_kint_dens1 (hH : Continuous H) (hHb : ∀ z, ‖H z‖ ≤ Λ) (a : ℝ) (x : 𝔼) :
    HasFDerivAt (fun x ↦ -(a⁻¹) • kint B₁ dens1 H a x)
      (-(a⁻¹) • (-(a⁻¹) • kint (B₂) dens2 H a x)) x :=
  (hasFDerivAt_kint (ι := ι) (B₁ (F' := F')) hasFDerivAt_dens1 continuous_dens2 norm_dens1_le
    norm_dens2_le hH hHb a x).const_smul (-(a⁻¹))

omit [NormedSpace ℝ F'] in
private lemma integrable_of_bounded {f : 𝔼 → F'} (hf : Continuous f) {C : ℝ} (h : ∀ g, ‖f g‖ ≤ C) :
    Integrable f γ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ h)

private lemma inner_gaussianSmooth_apply_apply {H : 𝔼 → 𝔼 →L[ℝ] 𝔼} (hH : Continuous H) {Λ : ℝ}
    (hHb : ∀ z, ‖H z‖ ≤ Λ) (a : ℝ) (x v w : 𝔼) :
    ⟪gaussianSmooth a H x v, w⟫ = ∫ g, ⟪H (x + a • g) v, w⟫ ∂γ := by
  have hi : Integrable (fun g : 𝔼 ↦ H (x + a • g)) γ :=
    integrable_of_bounded (hH.comp (by fun_prop)) fun g ↦ hHb _
  rw [gaussianSmooth, ContinuousLinearMap.integral_apply hi, real_inner_comm,
    ← integral_inner (hi.apply_continuousLinearMap v)]
  simp_rw [real_inner_comm w]

/-- `E ‖G‖ ≤ √|ι|`. -/
private lemma integral_norm_le_sqrt_card : ∫ g, ‖g‖ ∂γ ≤ √(Fintype.card ι) := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h0
    have hz : ∀ g : 𝔼, ‖g‖ = 0 := fun g ↦ by rw [Subsingleton.elim g 0, norm_zero]
    simp [hz]
  set d : ℝ := (Fintype.card ι : ℝ)
  have hd : 0 < √d := Real.sqrt_pos.2 (by simp [d, hpos])
  have hsq : ∫ g, ‖g‖ ^ 2 ∂γ = d := by
    have e : ∀ g : 𝔼, ‖g‖ ^ 2 = ∑ i, ⟪g, EuclideanSpace.basisFun ι ℝ i⟫ *
        ⟪g, EuclideanSpace.basisFun ι ℝ i⟫ := fun g ↦ by
      rw [← real_inner_self_eq_norm_sq, ← (EuclideanSpace.basisFun ι ℝ).sum_inner_mul_inner g g]
      simp_rw [real_inner_comm g (EuclideanSpace.basisFun ι ℝ _)]
    simp_rw [e]
    rw [integral_finsetSum _ fun i _ ↦ integrable_inner_mul_inner_stdGaussian _ _]
    simp_rw [integral_inner_mul_inner_stdGaussian', real_inner_self_eq_norm_sq,
      (EuclideanSpace.basisFun ι ℝ).orthonormal.1, one_pow]
    simp [d]
  have hpt : ∀ g : 𝔼, ‖g‖ ≤ ‖g‖ ^ 2 / (2 * √d) + √d / 2 := fun g ↦ by
    rw [div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (‖g‖ - √d)]
  calc ∫ g, ‖g‖ ∂γ ≤ ∫ g, (‖g‖ ^ 2 / (2 * √d) + √d / 2) ∂γ :=
        integral_mono (by simpa using integrable_norm_pow_stdGaussian (ι := ι) 1)
          (((integrable_norm_pow_stdGaussian 2).div_const _).add (integrable_const _)) hpt
    _ = √d := by
        rw [integral_add ((integrable_norm_pow_stdGaussian 2).div_const _) (integrable_const _),
          integral_div, hsq]
        simp only [integral_const, probReal_univ, one_smul]
        have hd2 : √d * √d = d := Real.mul_self_sqrt (by positivity)
        have : d / (2 * √d) = √d / 2 := by
          rw [div_eq_div_iff (by positivity) (by norm_num)]
          nlinarith [hd2]
        linarith

end MollifyAux

namespace IsConvexPotential

variable {V : EuclideanSpace ℝ ι → ℝ} {κ Λ : ℝ}

open MollifyAux TaylorAux in
/-- The mollified drift is a smooth drift with curvature in `[κ, Λ]`, `‖D²b_a‖ ≤ Λ/a`, and
`‖D³b_a‖ ≤ 2Λ/a²`. -/
theorem isSmoothDrift_mollifiedDrift (hV : IsConvexPotential V κ Λ) {a : ℝ} (ha : 0 < a) :
    IsSmoothDrift (mollifiedDrift V a) κ Λ (Λ / a) (2 * Λ / a ^ 2) := by
  have hg := contDiff_gradient (n := 1) hV.contDiff
  have hHc : Continuous (fderiv ℝ (gradient V)) := hg.continuous_fderiv one_ne_zero
  have hHb := hV.norm_fderiv_gradient_le
  have hb1 : ∀ x, HasFDerivAt (mollifiedDrift V a) (gaussianSmooth a (fderiv ℝ (gradient V)) x) x :=
    hasFDerivAt_gaussianSmooth (hg.differentiable one_ne_zero) hHb hHc a
  have hS1 := hasFDerivAt_gaussianSmooth_kint hHc hHb ha.ne'
  have hS2 := hasFDerivAt_kint_dens1 hHc hHb a
  have hS2c := ((continuous_kint (B₂) continuous_dens2 norm_dens2_le hHc hHb
    a).const_smul (-(a⁻¹))).const_smul (-(a⁻¹))
  have e1 := funext fun x ↦ (hb1 x).fderiv
  have e2 := funext fun x ↦ (hS1 x).fderiv
  have e3 := funext fun x ↦ (hS2 x).fderiv
  have hbd : ∀ x v, ‖⟪fderiv ℝ (gradient V) x v, v⟫‖ ≤ Λ * ‖v‖ * ‖v‖ := fun x v ↦
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (((fderiv ℝ (gradient V) x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hHb x) (norm_nonneg _))) (norm_nonneg _))
  have hi : ∀ x v, Integrable (fun g ↦ ⟪fderiv ℝ (gradient V) (x + a • g) v, v⟫)
      (stdGaussian (EuclideanSpace ℝ ι)) := fun x v ↦
    integrable_of_bounded (by fun_prop) fun g ↦ hbd _ v
  refine ⟨?_, hV.curv_nonneg, hV.curv_le, fun x v w ↦ ?_, fun x v ↦ ?_, fun x v ↦ ?_,
    fun x ↦ ?_, fun x ↦ ?_⟩
  · refine contDiff_succ_iff_hasFDerivAt (n := 2).2 ⟨_, ?_, hb1⟩
    refine contDiff_succ_iff_hasFDerivAt (n := 1).2 ⟨_, ?_, hS1⟩
    exact contDiff_succ_iff_hasFDerivAt (n := 0).2 ⟨_, contDiff_zero.2 hS2c, hS2⟩
  · rw [e1, inner_gaussianSmooth_apply_apply hHc hHb, real_inner_comm,
      inner_gaussianSmooth_apply_apply hHc hHb]
    exact integral_congr_ae (ae_of_all _ fun g ↦ by
      simp only
      rw [real_inner_comm, inner_fderiv_gradient_comm hV.contDiff, real_inner_comm])
  · rw [e1, inner_gaussianSmooth_apply_apply hHc hHb]
    calc κ * ‖v‖ ^ 2 = ∫ _g, κ * ‖v‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ ι)) := by simp
      _ ≤ _ := integral_mono (integrable_const _) (hi x v) fun g ↦ hV.hessian_lower _ v
  · rw [e1, inner_gaussianSmooth_apply_apply hHc hHb]
    calc _ ≤ ∫ _g, Λ * ‖v‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ ι)) :=
          integral_mono (hi x v) (integrable_const _) fun g ↦ hV.hessian_upper _ v
      _ = Λ * ‖v‖ ^ 2 := by simp
  · rw [norm_iteratedFDeriv_two_eq, e1, e2, norm_smul, norm_neg, Real.norm_eq_abs, abs_inv,
      abs_of_pos ha, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_kint_dens1_le hHc hHb ha.ne' x) (by positivity)
  · rw [norm_iteratedFDeriv_three_eq, e1, e2, e3, norm_smul, norm_smul, norm_neg,
      Real.norm_eq_abs, abs_inv, abs_of_pos ha]
    calc a⁻¹ * (a⁻¹ * ‖kint (B₂) dens2 (fderiv ℝ (gradient V)) a x‖)
        ≤ a⁻¹ * (a⁻¹ * (2 * Λ)) := by
          gcongr
          exact norm_kint_dens2_le hHc hHb ha.ne' x
      _ = 2 * Λ / a ^ 2 := by field_simp

/-- `‖b_a(x) - ∇V(x)‖ ≤ Λ a √|ι|`. -/
theorem norm_mollifiedDrift_sub_le (hV : IsConvexPotential V κ Λ) {a : ℝ} (ha : 0 ≤ a)
    (x : EuclideanSpace ℝ ι) :
    ‖mollifiedDrift V a x - gradient V x‖ ≤ Λ * a * √(Fintype.card ι) := by
  have hΛ : 0 ≤ Λ := hV.curv_nonneg.trans hV.curv_le
  have hd := (contDiff_gradient (n := 1) hV.contDiff).differentiable one_ne_zero
  have hlip := norm_sub_le_of_norm_fderiv_le hd hV.norm_fderiv_gradient_le
  have hi := integrable_comp_add_smul_stdGaussian hlip x a
  have e : mollifiedDrift V a x - gradient V x =
      ∫ g, (gradient V (x + a • g) - gradient V x) ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
    rfl
  rw [e]
  calc ‖∫ g, (gradient V (x + a • g) - gradient V x) ∂(stdGaussian (EuclideanSpace ℝ ι))‖
      ≤ ∫ g, Λ * a * ‖g‖ ∂(stdGaussian (EuclideanSpace ℝ ι)) :=
        norm_integral_le_of_norm_le ((by simpa using integrable_norm_pow_stdGaussian (ι := ι) 1 :
          Integrable (fun g : EuclideanSpace ℝ ι ↦ ‖g‖) _).const_mul _)
          (ae_of_all _ fun g ↦ by
            refine (hlip _ _).trans (le_of_eq ?_)
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha, mul_assoc])
    _ = Λ * a * ∫ g, ‖g‖ ∂(stdGaussian (EuclideanSpace ℝ ι)) := integral_const_mul _ _
    _ ≤ Λ * a * √(Fintype.card ι) :=
        mul_le_mul_of_nonneg_left MollifyAux.integral_norm_le_sqrt_card (by positivity)

end IsConvexPotential

namespace TaylorAux

section Assembly

variable {ι : Type*} [Fintype ι] {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [CompleteSpace F']

local notation "𝔼" => EuclideanSpace ℝ ι

omit [CompleteSpace F'] in
/-- The equation error splits as `e = -ρⁿ Fₙ - e_h - Du (b - ∇V)`. -/
private lemma equationError_eq {V : 𝔼 → ℝ} {b : 𝔼 → 𝔼} {κ Λ M₃ M₄ : ℝ}
    (hb : IsSmoothDrift b κ Λ M₃ M₄) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (hΛh : 2 * Λ * h ≤ 1)
    {f : 𝔼 → F'} {L : ℝ} (hf : ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖) (n : ℕ) (x : 𝔼) :
    equationError V s (discountedSum b s h n f) f x =
      -((1 + s * h)⁻¹ ^ n • (stepOp b h)^[n] f x) -
        (generator b (discountedSum b s h n f) x -
          h⁻¹ • (stepOp b h (discountedSum b s h n f) x - discountedSum b s h n f x)) -
        fderiv ℝ (discountedSum b s h n f) x (b x - gradient V x) := by
  have ht := hb.discountedSum_telescope hs hh hΛh hf n x
  simp only [equationError, generator, map_sub]
  linear_combination (norm := module) ht

omit [Fintype ι] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] in
private lemma taylor_bound_le {h C₂ C₃ β R t m : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hC₂ : 0 ≤ C₂)
    (hC₃ : 0 ≤ C₃) (hβ0 : 0 ≤ β) (hβ : β ≤ R * t) (ht : 1 ≤ t) (hm : 0 ≤ m) :
    h / 2 * C₂ * β ^ 2 + 2 * C₃ / 3 * (h ^ 2 * β ^ 3 + 2 * √2 * √h * m) ≤
      √h * (C₂ / 2 * R ^ 2 + 2 * C₃ / 3 * (R ^ 3 + 2 * √2 * m)) * t ^ 3 := by
  have hR : 0 ≤ R := by nlinarith
  have hs1 : √h ≤ 1 := Real.sqrt_le_one.mpr hh1
  have hs : h ≤ √h := by
    calc h = √h * √h := (Real.mul_self_sqrt hh0).symm
      _ ≤ √h * 1 := by gcongr
      _ = √h := mul_one _
  have hs2 : h ^ 2 ≤ √h := by nlinarith
  have ht3 : 1 ≤ t ^ 3 := one_le_pow₀ ht
  have hβ2 : β ^ 2 ≤ R ^ 2 * t ^ 3 := by
    calc β ^ 2 ≤ (R * t) ^ 2 := pow_le_pow_left₀ hβ0 hβ 2
      _ = R ^ 2 * t ^ 2 := mul_pow _ _ _
      _ ≤ R ^ 2 * t ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by norm_num)) (by positivity)
  have hβ3 : β ^ 3 ≤ R ^ 3 * t ^ 3 := by
    calc β ^ 3 ≤ (R * t) ^ 3 := pow_le_pow_left₀ hβ0 hβ 3
      _ = R ^ 3 * t ^ 3 := mul_pow _ _ _
  have e1 : h / 2 * C₂ * β ^ 2 ≤ √h / 2 * C₂ * (R ^ 2 * t ^ 3) := by gcongr
  have e2 : h ^ 2 * β ^ 3 ≤ √h * (R ^ 3 * t ^ 3) := by gcongr
  have e3 : 2 * √2 * √h * m ≤ 2 * √2 * √h * m * t ^ 3 := le_mul_of_one_le_right (by positivity) ht3
  calc h / 2 * C₂ * β ^ 2 + 2 * C₃ / 3 * (h ^ 2 * β ^ 3 + 2 * √2 * √h * m)
      ≤ √h / 2 * C₂ * (R ^ 2 * t ^ 3) +
          2 * C₃ / 3 * (√h * (R ^ 3 * t ^ 3) + 2 * √2 * √h * m * t ^ 3) := by gcongr
    _ = _ := by ring

/-- The pointwise bound `‖e(x) - c₀‖ ≤ ((ρσ)ⁿ L₁ + √h K + C₁ δ₀) (1 + ‖x‖)³`, with
`c₀ = -ρⁿ Fₙ(0)`, for a drift `b` with `‖b - ∇V‖ ≤ δ₀`. -/
private lemma norm_equationError_sub_le {V : 𝔼 → ℝ} {κ Λ : ℝ} (hV : IsConvexPotential V κ Λ)
    {b : 𝔼 → 𝔼} {M₃ M₄ : ℝ} (hb : IsSmoothDrift b κ Λ M₃ M₄) {δ₀ : ℝ}
    (hbV : ∀ x, ‖b x - gradient V x‖ ≤ δ₀) {f : 𝔼 → F'} {L₁ L₂ L₃ : ℝ}
    (hf : HasBoundedDerivs f L₁ L₂ L₃) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (hh1 : h ≤ 1)
    (hΛh : 2 * Λ * h ≤ 1) (n : ℕ) {C₁ C₂ C₃ : ℝ}
    (hu : HasBoundedDerivs (discountedSum b s h n f) C₁ C₂ C₃) (x : 𝔼) :
    ‖equationError V s (discountedSum b s h n f) f x -
        -((1 + s * h)⁻¹ ^ n • (stepOp b h)^[n] f 0)‖ ≤
      (((1 + s * h)⁻¹ * (1 - κ * h)) ^ n * L₁ +
        √h * (C₂ / 2 * (‖gradient V 0‖ + Λ + δ₀) ^ 2 + 2 * C₃ / 3 *
          ((‖gradient V 0‖ + Λ + δ₀) ^ 3 + 2 * √2 * ∫ g, ‖g‖ ^ 3 ∂stdGaussian 𝔼)) +
        C₁ * δ₀) * (1 + ‖x‖) ^ 3 := by
  have hdec := equationError_eq (V := V) hb hs hh hΛh hf.norm_sub_le n x
  set u := discountedSum b s h n f
  set Fn := (stepOp b h)^[n] f
  set ρ := (1 + s * h)⁻¹
  have hρ : 0 ≤ ρ := inv_nonneg.2 (by positivity)
  have hΛ : 0 ≤ Λ := hV.curv_nonneg.trans hV.curv_le
  have hσ : 0 ≤ 1 - κ * h := by nlinarith [hV.curv_le]
  have hδ₀ : 0 ≤ δ₀ := (norm_nonneg _).trans (hbV 0)
  have hC₁ : 0 ≤ C₁ := (norm_nonneg _).trans (hu.norm_fderiv_le 0)
  have hC₂ : 0 ≤ C₂ := (norm_nonneg _).trans (hu.norm_iteratedFDeriv_two_le 0)
  have hC₃ : 0 ≤ C₃ := (norm_nonneg _).trans (hu.norm_iteratedFDeriv_three_le 0)
  have hm : 0 ≤ ∫ g, ‖g‖ ^ 3 ∂stdGaussian 𝔼 := integral_nonneg fun _ ↦ by positivity
  have ht : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
  have hx3 : ‖x‖ ≤ (1 + ‖x‖) ^ 3 :=
    (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ ht (by norm_num))
  have hL₁ : 0 ≤ L₁ := (norm_nonneg _).trans (hf.norm_fderiv_le 0)
  have B1 : ‖ρ ^ n • (Fn x - Fn 0)‖ ≤ (ρ * (1 - κ * h)) ^ n * L₁ * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have := hb.norm_iterate_stepOp_sub_le hh hΛh hf.norm_sub_le n x 0
    rw [sub_zero] at this
    calc ρ ^ n * ‖Fn x - Fn 0‖ ≤ ρ ^ n * (L₁ * (1 - κ * h) ^ n * ‖x‖) := by gcongr
      _ = (ρ * (1 - κ * h)) ^ n * L₁ * ‖x‖ := by rw [mul_pow]; ring
  have hβ : ‖b x‖ ≤ (‖gradient V 0‖ + Λ + δ₀) * (1 + ‖x‖) := by
    have h1 : ‖b x‖ ≤ ‖gradient V x‖ + ‖b x - gradient V x‖ := norm_le_insert' _ _
    have h2 := hV.norm_gradient_le x
    nlinarith [hbV x, norm_nonneg (gradient V 0), norm_nonneg x]
  have B2 := (norm_generator_sub_stepOp_le hu b hh x).trans
    (taylor_bound_le hh.le hh1 hC₂ hC₃ (norm_nonneg _) hβ ht hm)
  have B3 : ‖fderiv ℝ u x (b x - gradient V x)‖ ≤ C₁ * δ₀ :=
    ((fderiv ℝ u x).le_opNorm _).trans (mul_le_mul (hu.norm_fderiv_le x) (hbV x)
      (norm_nonneg _) hC₁)
  have hsplit : equationError V s u f x - -(ρ ^ n • Fn 0) =
      -(ρ ^ n • (Fn x - Fn 0)) - (generator b u x - h⁻¹ • (stepOp b h u x - u x)) -
        fderiv ℝ u x (b x - gradient V x) := by
    rw [hdec]; module
  have hA : ‖-(ρ ^ n • (Fn x - Fn 0))‖ ≤ (ρ * (1 - κ * h)) ^ n * L₁ * (1 + ‖x‖) ^ 3 := by
    rw [norm_neg]
    exact B1.trans (mul_le_mul_of_nonneg_left hx3
      (mul_nonneg (pow_nonneg (mul_nonneg hρ hσ) n) hL₁))
  have hC : C₁ * δ₀ ≤ C₁ * δ₀ * (1 + ‖x‖) ^ 3 :=
    le_mul_of_one_le_right (mul_nonneg hC₁ hδ₀) (one_le_pow₀ ht)
  rw [hsplit]
  calc _ ≤ ‖-(ρ ^ n • (Fn x - Fn 0))‖ + ‖generator b u x - h⁻¹ • (stepOp b h u x - u x)‖ +
        ‖fderiv ℝ u x (b x - gradient V x)‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ (ρ * (1 - κ * h)) ^ n * L₁ * (1 + ‖x‖) ^ 3 + √h * (C₂ / 2 * (‖gradient V 0‖ + Λ + δ₀) ^ 2 +
          2 * C₃ / 3 * ((‖gradient V 0‖ + Λ + δ₀) ^ 3 +
            2 * √2 * ∫ g, ‖g‖ ^ 3 ∂stdGaussian 𝔼)) * (1 + ‖x‖) ^ 3 +
          C₁ * δ₀ * (1 + ‖x‖) ^ 3 := by linarith
    _ = _ := by ring

omit [Fintype ι] in
/-- If `‖e - c₀‖ ≤ τ Z` pointwise, then `E ‖e - E e‖⁴ ≤ τ⁴ E (Z + E Z)⁴`. -/
private lemma integral_norm_sub_integral_pow_four_le {μ : Measure 𝔼} [IsProbabilityMeasure μ]
    {e : 𝔼 → F'} (he : Integrable e μ) (c₀ : F') {τ : ℝ} {Z : 𝔼 → ℝ}
    (hZ : Integrable Z μ) (hZ4 : Integrable (fun x ↦ (Z x + ∫ y, Z y ∂μ) ^ 4) μ)
    (hb : ∀ x, ‖e x - c₀‖ ≤ τ * Z x) :
    ∫ x, ‖e x - ∫ y, e y ∂μ‖ ^ 4 ∂μ ≤ τ ^ 4 * ∫ x, (Z x + ∫ y, Z y ∂μ) ^ 4 ∂μ := by
  set M := ∫ y, Z y ∂μ
  have h1 : ‖(∫ y, e y ∂μ) - c₀‖ ≤ τ * M := by
    have : (∫ y, e y ∂μ) - c₀ = ∫ y, (e y - c₀) ∂μ := by
      rw [integral_sub he (integrable_const _), integral_const]; simp
    rw [this]
    exact (norm_integral_le_of_norm_le (hZ.const_mul τ) (ae_of_all _ hb)).trans_eq
      (integral_const_mul _ _)
  have h2 : ∀ x, ‖e x - ∫ y, e y ∂μ‖ ^ 4 ≤ τ ^ 4 * (Z x + M) ^ 4 := by
    intro x
    have : ‖e x - ∫ y, e y ∂μ‖ ≤ τ * (Z x + M) :=
      calc ‖e x - ∫ y, e y ∂μ‖ = ‖(e x - c₀) - ((∫ y, e y ∂μ) - c₀)‖ := by congr 1; abel
        _ ≤ ‖e x - c₀‖ + ‖(∫ y, e y ∂μ) - c₀‖ := norm_sub_le _ _
        _ ≤ τ * Z x + τ * M := add_le_add (hb x) h1
        _ = τ * (Z x + M) := by ring
    calc ‖e x - ∫ y, e y ∂μ‖ ^ 4 ≤ (τ * (Z x + M)) ^ 4 :=
          pow_le_pow_left₀ (norm_nonneg _) this 4
      _ = τ ^ 4 * (Z x + M) ^ 4 := mul_pow _ _ _
  calc ∫ x, ‖e x - ∫ y, e y ∂μ‖ ^ 4 ∂μ ≤ ∫ x, τ ^ 4 * (Z x + M) ^ 4 ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun x ↦ by positivity) (hZ4.const_mul _)
          (ae_of_all _ h2)
    _ = τ ^ 4 * ∫ x, (Z x + M) ^ 4 ∂μ := integral_const_mul _ _

omit [Fintype ι] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] in
private lemma exists_step {K τ Λ : ℝ} (hK : 0 ≤ K) (hτ : 0 < τ) (hΛ : 0 ≤ Λ) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ 2 * Λ * h ≤ 1 ∧ √h * K ≤ τ / 3 := by
  set t := τ / (3 * (K + 1))
  have ht : 0 < t := by positivity
  refine ⟨min (min 1 (1 / (2 * Λ + 1))) (t ^ 2), by positivity,
    (min_le_left _ _).trans (min_le_left _ _), ?_, ?_⟩
  · have h1 : min (min 1 (1 / (2 * Λ + 1))) (t ^ 2) ≤ 1 / (2 * Λ + 1) :=
      (min_le_left _ _).trans (min_le_right _ _)
    calc 2 * Λ * min (min 1 (1 / (2 * Λ + 1))) (t ^ 2) ≤ 2 * Λ * (1 / (2 * Λ + 1)) := by gcongr
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  · have h1 : √(min (min 1 (1 / (2 * Λ + 1))) (t ^ 2)) ≤ t := by
      rw [Real.sqrt_le_left ht.le]; exact min_le_right _ _
    calc √(min (min 1 (1 / (2 * Λ + 1))) (t ^ 2)) * K ≤ t * K := by gcongr
      _ ≤ τ / 3 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith

omit [Fintype ι] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] in
private lemma exists_pow_mul_le {q L ε : ℝ} (hq1 : q < 1) (hL : 0 ≤ L) (hε : 0 < ε) :
    ∃ n : ℕ, q ^ n * L ≤ ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / (L + 1)) hq1
  refine ⟨n, (mul_le_mul_of_nonneg_right hn.le hL).trans ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

omit [Fintype ι] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] in
private lemma exists_pos_mul_le {k τ : ℝ} (hk : 0 ≤ k) (hτ : 0 < τ) : ∃ a > 0, k * a ≤ τ / 3 := by
  refine ⟨τ / (3 * (1 + k)), by positivity, ?_⟩
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

omit [Fintype ι] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] in
private lemma pow_four_mul_le {ξ N : ℝ} (hξ : 0 < ξ) (hN : 0 ≤ N) :
    (ξ / (1 + N)) ^ 4 * N ≤ ξ ^ 4 := by
  have h1 : N ≤ (1 + N) ^ 4 := (le_add_of_nonneg_left zero_le_one).trans
    (le_self_pow₀ (le_add_of_nonneg_right hN) (by norm_num))
  calc (ξ / (1 + N)) ^ 4 * N ≤ (ξ / (1 + N)) ^ 4 * (1 + N) ^ 4 := by gcongr
    _ = ξ ^ 4 := by rw [← mul_pow, div_mul_cancel₀ _ (by positivity)]

end Assembly

end TaylorAux

end LogConcave

open LogConcave

namespace IsSmoothLogConcave

variable {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {μ : Measure (EuclideanSpace ℝ ι)} {V : EuclideanSpace ℝ ι → ℝ} {κ Λ : ℝ}

omit [CompleteSpace F] in
/-- `∫ (s u - 𝓛_V u - f) dμ = s ∫ u dμ - ∫ f dμ` for `u` of polynomial growth through order two
and integrable `f`. -/
theorem integral_equationError (hμ : IsSmoothLogConcave μ V κ Λ) (s : ℝ)
    {u f : EuclideanSpace ℝ ι → F} (hu : HasPolyGrowth 2 u) (hf : Integrable f μ) :
    ∫ x, equationError V s u f x ∂μ = s • ∫ x, u x ∂μ - ∫ x, f x ∂μ := by
  have iu : Integrable u μ :=
    hμ.integrable_of_hasPolyGrowth (hu.mono (Nat.zero_le _))
  have iL : Integrable (generator (gradient V) u) μ :=
    hμ.integrable_of_hasPolyGrowth
      (hμ.toIsConvexPotential.hasPolyGrowth_generator (Nat.zero_le 1) hu)
  have i1 : Integrable (fun x ↦ s • u x) μ := iu.smul s
  have i2 : Integrable (fun x ↦ s • u x - generator (gradient V) u x) μ := i1.sub iL
  simp only [equationError]
  rw [integral_sub i2 hf, integral_sub i1 iL, integral_smul,
    hμ.integral_generator_eq_zero hu, sub_zero]

/-- **The equation error can be made small**: for `f` with bounded first three derivatives,
`s ≥ 0`, `s + κ > 0`, and `ξ > 0`, there are `a, h > 0` with `2Λh ≤ 1` and `n` such that the
discounted sum `u` of `f` for the mollified drift `b_a` has `E ‖e - E e‖⁴ ≤ ξ⁴` for the equation
error `e = s u - 𝓛_V u - f`. -/
theorem exists_integral_norm_equationError_le (hμ : IsSmoothLogConcave μ V κ Λ)
    {f : EuclideanSpace ℝ ι → F} {L₁ L₂ L₃ : ℝ} (hf : HasBoundedDerivs f L₁ L₂ L₃) {s : ℝ}
    (hs : 0 ≤ s) (hsκ : 0 < s + κ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ a h : ℝ, ∃ n : ℕ, 0 < a ∧ 0 < h ∧ 2 * Λ * h ≤ 1 ∧
      ∫ x, ‖equationError V s (discountedSum (mollifiedDrift V a) s h n f) f x -
          ∫ y, equationError V s (discountedSum (mollifiedDrift V a) s h n f) f y ∂μ‖ ^ 4 ∂μ ≤
        ξ ^ 4 := by
  have hV := hμ.toIsConvexPotential
  have := hμ.isProbabilityMeasure
  have hΛ : 0 ≤ Λ := hV.curv_nonneg.trans hV.curv_le
  have hL₁ : 0 ≤ L₁ := (norm_nonneg _).trans (hf.norm_fderiv_le 0)
  have hL₂ : 0 ≤ L₂ := (norm_nonneg _).trans (hf.norm_iteratedFDeriv_two_le 0)
  have hL₃ : 0 ≤ L₃ := (norm_nonneg _).trans (hf.norm_iteratedFDeriv_three_le 0)
  have hZ1 : ∀ x : EuclideanSpace ℝ ι, 1 ≤ (1 + ‖x‖) ^ 3 := fun x ↦
    one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x))
  have hZ : Integrable (fun x : EuclideanSpace ℝ ι ↦ (1 + ‖x‖) ^ 3) μ :=
    hμ.integrable_of_hasPolyGrowth (hasPolyGrowth_zero_iff.2 ⟨by fun_prop, 1, 3,
      fun x ↦ by rw [one_mul, Real.norm_of_nonneg (by positivity)]⟩)
  set M := ∫ x, (1 + ‖x‖) ^ 3 ∂μ with hMdef
  have hM : 0 ≤ M := integral_nonneg fun x ↦ zero_le_one.trans (hZ1 x)
  have hZ4 : Integrable (fun x : EuclideanSpace ℝ ι ↦ ((1 + ‖x‖) ^ 3 + M) ^ 4) μ := by
    refine hμ.integrable_of_hasPolyGrowth (hasPolyGrowth_zero_iff.2 ⟨by fun_prop,
      (1 + M) ^ 4, 12, fun x ↦ ?_⟩)
    rw [Real.norm_of_nonneg (by positivity), show (1 + M) ^ 4 * (1 + ‖x‖) ^ 12 =
      ((1 + M) * (1 + ‖x‖) ^ 3) ^ 4 by ring]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [hZ1 x]) 4
  set N := ∫ x, ((1 + ‖x‖) ^ 3 + M) ^ 4 ∂μ with hNdef
  have hN : 0 ≤ N := integral_nonneg fun x ↦ by positivity
  set τ := ξ / (1 + N) with hτdef
  have hτ : 0 < τ := by positivity
  obtain ⟨a, ha, haδ⟩ := TaylorAux.exists_pos_mul_le
    (by positivity : 0 ≤ L₁ / (s + κ) * Λ * √(Fintype.card ι)) hτ
  have hb := hV.isSmoothDrift_mollifiedDrift ha
  have hK : 0 ≤ (L₂ / (s + κ) + L₁ * (Λ / a) / (s + κ) ^ 2) / 2 *
      (‖gradient V 0‖ + Λ + Λ * a * √(Fintype.card ι)) ^ 2 +
      2 * (L₃ / (s + κ) + 3 * L₂ * (Λ / a) / (s + κ) ^ 2 +
        L₁ * (2 * Λ / a ^ 2 / (s + κ) ^ 2 + 3 * (Λ / a) ^ 2 / (s + κ) ^ 3)) / 3 *
      ((‖gradient V 0‖ + Λ + Λ * a * √(Fintype.card ι)) ^ 3 +
        2 * √2 * ∫ g, ‖g‖ ^ 3 ∂stdGaussian (EuclideanSpace ℝ ι)) := by
    have : 0 ≤ ∫ g, ‖g‖ ^ 3 ∂stdGaussian (EuclideanSpace ℝ ι) :=
      integral_nonneg fun _ ↦ by positivity
    positivity
  obtain ⟨h, hh, hh1, hΛh, hhK⟩ := TaylorAux.exists_step hK hτ hΛ
  have hq1 : (1 + s * h)⁻¹ * (1 - κ * h) < 1 := by
    rw [inv_mul_lt_iff₀ (by positivity), mul_one]
    nlinarith [mul_pos hsκ hh]
  obtain ⟨n, hn⟩ := TaylorAux.exists_pow_mul_le hq1 hL₁ (by positivity : 0 < τ / 3)
  refine ⟨a, h, n, ha, hh, hΛh, ?_⟩
  have hu := hb.hasBoundedDerivs_discountedSum hs hsκ hh hΛh hf n
  have hpt := TaylorAux.norm_equationError_sub_le hV hb (hV.norm_mollifiedDrift_sub_le ha.le) hf
    hs hh hh1 hΛh n hu
  have hpt' : ∀ x, ‖equationError V s (discountedSum (mollifiedDrift V a) s h n f) f x -
      -((1 + s * h)⁻¹ ^ n • (stepOp (mollifiedDrift V a) h)^[n] f 0)‖ ≤ τ * (1 + ‖x‖) ^ 3 := by
    intro x
    refine (hpt x).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have : L₁ / (s + κ) * (Λ * a * √(Fintype.card ι)) =
        L₁ / (s + κ) * Λ * √(Fintype.card ι) * a := by ring
    linarith
  have hup := hu.hasPolyGrowth
  have he : Integrable (equationError V s (discountedSum (mollifiedDrift V a) s h n f) f) μ :=
    hμ.integrable_of_hasPolyGrowth (hV.hasPolyGrowth_equationError s (hup.mono (by norm_num))
      (hf.hasPolyGrowth.mono (Nat.zero_le _)))
  refine (TaylorAux.integral_norm_sub_integral_pow_four_le he _ hZ hZ4 hpt').trans ?_
  exact TaylorAux.pow_four_mul_le hξ hN

end IsSmoothLogConcave

end ProbabilityTheory
