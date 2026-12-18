module

public import SumOfSquares.Expectation
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.UrysohnsLemma

/-!
# Haviland's theorem

**Haviland's theorem** (`SoS.haviland`): for a closed set `K ⊆ ℝⁿ`, a linear functional `L` on the
real polynomials in `x = (xᵢ)_{i ∈ σ}` is nonnegative on every polynomial that is nonnegative on
`K` if and only if it is integration against a measure on `K`: there is a measure `μ` on `ℝⁿ` with
`μ (ℝⁿ ∖ K) = 0`, under which every polynomial is integrable, with `L p = ∫ p dμ` for every `p`.
With `L 1 = 1`, `μ` is a probability measure, and `L` agrees with its pseudo-expectations
(`SoS.PseudoExpectation.ofMeasure`).

**Proof.** One direction is the nonnegativity of integrals. For the other, let `V` be the space of
the real functions on `ℝⁿ` that are bounded in absolute value on `K` by a polynomial. The
polynomials (as functions) are a subspace of `V` that dominates it: every `f ∈ V` has `f + p ≥ 0` on
`K` for some polynomial `p`. By the M. Riesz extension theorem (`riesz_extension`), `L` extends to a
linear functional `Λ` on `V` that is nonnegative on the functions nonnegative on `K`. On the
continuous functions with compact support, `Λ` is a positive functional, so it is integration
against a measure `μ` by the Riesz–Markov–Kakutani theorem (`RealRMK.integral_rieszMeasure`), and
`μ (ℝⁿ ∖ K) = 0` as `Λ` vanishes on the functions that vanish on `K`. For `p ≥ 0` on `K` and the
cutoffs `cₖ = min(1, max(0, k + 1 - ‖x‖²))`, `Λ (cₖ p)` lies between
`L p - L ((1 + ‖x‖²) p)/(k + 1)` and `L p`, as `(1 - cₖ) p ≤ (1 + ‖x‖²) p/(k + 1)` on `K`; so
`∫ cₖ p dμ = Λ (cₖ p) → L p`, and `∫ p dμ = L p` by monotone convergence. Every polynomial is
`((p + 1)² - (p - 1)²)/4`.

## References

* [E. K. Haviland, *On the momentum problem for distribution functions in more than one
  dimension*][Hav35]
* [E. K. Haviland, *On the momentum problem for distribution functions in more than one
  dimension. II*][Hav36]
* [P. J. di Dio, *The early history of moment problems and non-negative polynomials with
  gaps*][Dio23]
* [M. Laurent, *Sums of squares, moment matrices and optimization over polynomials*][Lau09]
-/

@[expose] public section

namespace SoS

open MvPolynomial MeasureTheory Filter Topology Set
open scoped CompactlySupported

variable {σ : Type*}

namespace Haviland

variable (K : Set (σ → ℝ))

/-- `|t| ≤ (t² + 1) / 2`. -/
private theorem abs_le_sq_add_one_div_two (t : ℝ) : |t| ≤ (t * t + 1) / 2 := by
  nlinarith [abs_mul_abs_self t, sq_nonneg (|t| - 1)]

/-- The real functions on `ℝⁿ` that are bounded in absolute value on `K` by a polynomial. -/
private def dom : Submodule ℝ ((σ → ℝ) → ℝ) where
  carrier := {f | ∃ p : MvPolynomial σ ℝ, ∀ x ∈ K, |f x| ≤ eval x p}
  add_mem' := by
    rintro f g ⟨p, hp⟩ ⟨q, hq⟩
    exact ⟨p + q, fun x hx ↦ by
      simpa using (abs_add_le _ _).trans (add_le_add (hp x hx) (hq x hx))⟩
  zero_mem' := ⟨0, fun x _ ↦ by simp⟩
  smul_mem' := by
    rintro c f ⟨p, hp⟩
    exact ⟨C |c| * p, fun x hx ↦ by
      simpa [abs_mul] using mul_le_mul_of_nonneg_left (hp x hx) (abs_nonneg c)⟩

/-- The polynomials, as functions in `dom K`. -/
private def poly : MvPolynomial σ ℝ →ₗ[ℝ] dom K where
  toFun p := ⟨fun x ↦ eval x p, C (1 / 2) * (p * p + 1), fun x _ ↦ by
    simpa [div_eq_inv_mul] using abs_le_sq_add_one_div_two (eval x p)⟩
  map_add' p q := Subtype.ext (funext fun x ↦ by simp)
  map_smul' c p := Subtype.ext (funext fun x ↦ by simp)

private theorem poly_apply (p : MvPolynomial σ ℝ) (x : σ → ℝ) :
    (poly K p : (σ → ℝ) → ℝ) x = eval x p :=
  rfl

private theorem poly_injective : Function.Injective (poly K) := fun _ _ h ↦
  MvPolynomial.funext fun x ↦ congrFun (congrArg Subtype.val h) x

/-- The functions of `dom K` that are nonnegative on `K`. -/
private def cone : PointedCone ℝ (dom K) where
  carrier := {f | ∀ x ∈ K, 0 ≤ (f : (σ → ℝ) → ℝ) x}
  add_mem' hf hg x hx := add_nonneg (hf x hx) (hg x hx)
  zero_mem' _ _ := le_rfl
  smul_mem' c _ hf x hx := mul_nonneg c.val_nonneg (hf x hx)

/-- **The M. Riesz extension**: `L` extends from the polynomials to `dom K`, nonnegative on the
functions nonnegative on `K`. -/
private theorem exists_extension (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (hL : ∀ p : MvPolynomial σ ℝ, (∀ x ∈ K, 0 ≤ eval x p) → 0 ≤ L p) :
    ∃ g : dom K →ₗ[ℝ] ℝ, (∀ p, g (poly K p) = L p) ∧
      ∀ f : dom K, (∀ x ∈ K, 0 ≤ (f : (σ → ℝ) → ℝ) x) → 0 ≤ g f := by
  set e := LinearEquiv.ofInjective (poly K) (poly_injective K)
  let f : dom K →ₗ.[ℝ] ℝ := ⟨LinearMap.range (poly K), L ∘ₗ e.symm.toLinearMap⟩
  have hf : ∀ p, f ⟨poly K p, p, rfl⟩ = L p := fun p ↦ by
    change L (e.symm (e p)) = L p
    rw [LinearEquiv.symm_apply_apply]
  obtain ⟨g, hgf, hg⟩ := riesz_extension (cone K) f
    (fun ⟨_, p, rfl⟩ hp ↦ by rw [hf]; exact hL p hp)
    (fun ⟨y, p, hp⟩ ↦ ⟨⟨poly K p, p, rfl⟩, fun x hx ↦ by
      change 0 ≤ eval x p + y x
      linarith [neg_abs_le (y x), hp x hx]⟩)
  exact ⟨g, fun p ↦ (hgf ⟨poly K p, p, rfl⟩).trans (hf p), hg⟩

variable {K}

/-- A nonnegative functional on `dom K` is monotone with respect to the order on `K`. -/
private theorem apply_le_apply {g : dom K →ₗ[ℝ] ℝ}
    (hg : ∀ f : dom K, (∀ x ∈ K, 0 ≤ (f : (σ → ℝ) → ℝ) x) → 0 ≤ g f) {f f' : dom K}
    (h : ∀ x ∈ K, (f : (σ → ℝ) → ℝ) x ≤ (f' : (σ → ℝ) → ℝ) x) : g f ≤ g f' := by
  have := hg (f' - f) fun x hx ↦ by
    change 0 ≤ (f' : (σ → ℝ) → ℝ) x - (f : (σ → ℝ) → ℝ) x
    linarith [h x hx]
  rw [map_sub] at this
  linarith

/-- A continuous function with compact support, as a function in `dom K`. -/
private def ofCc : C_c(σ → ℝ, ℝ) →ₗ[ℝ] dom K where
  toFun φ := ⟨φ, by
    obtain ⟨M, hM⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
    exact ⟨C M, fun x _ ↦ by simpa using hM x⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem ofCc_apply (φ : C_c(σ → ℝ, ℝ)) (x : σ → ℝ) :
    (ofCc (K := K) φ : (σ → ℝ) → ℝ) x = φ x :=
  rfl

/-- The extension on the continuous functions with compact support, a positive functional. -/
private def onCc (g : dom K →ₗ[ℝ] ℝ)
    (hg : ∀ f : dom K, (∀ x ∈ K, 0 ≤ (f : (σ → ℝ) → ℝ) x) → 0 ≤ g f) :
    C_c(σ → ℝ, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀ (g ∘ₗ ofCc) fun _ hφ ↦ hg _ fun x _ ↦
    (CompactlySupportedContinuousMap.le_def.1 hφ) x

variable [Finite σ]

/-- The measure of the extension vanishes off `K`. -/
private theorem rieszMeasure_compl_eq_zero (hK : IsClosed K) {g : dom K →ₗ[ℝ] ℝ}
    (hg : ∀ f : dom K, (∀ x ∈ K, 0 ≤ (f : (σ → ℝ) → ℝ) x) → 0 ≤ g f) :
    RealRMK.rieszMeasure (onCc g hg) Kᶜ = 0 := by
  rw [hK.isOpen_compl.measure_eq_iSup_isCompact]
  refine le_antisymm (iSup₂_le fun C hC ↦ iSup_le fun hCc ↦ ?_) bot_le
  obtain ⟨φ, hφC, hφK, hφs, hφ01⟩ :=
    exists_continuous_one_zero_of_isCompact hCc hK (subset_compl_iff_disjoint_right.1 hC)
  let ψ : C_c(σ → ℝ, ℝ) := ⟨φ, hφs⟩
  have h0 : onCc g hg ψ = 0 := by
    have h₁ := hg (ofCc ψ) fun x _ ↦ (hφ01 x).1
    have h₂ := hg (-ofCc ψ) fun x hx ↦ by
      change 0 ≤ -φ x
      rw [hφK hx, Pi.zero_apply, neg_zero]
    rw [map_neg] at h₂
    change g (ofCc ψ) = 0
    linarith
  have := RealRMK.rieszMeasure_le_of_eq_one (onCc g hg) (f := ψ) (fun x ↦ (hφ01 x).1) hCc
    fun x hx ↦ hφC hx
  rwa [h0, ENNReal.ofReal_zero] at this

/-! ### Cutoffs -/

omit [Finite σ]
variable [Fintype σ]

/-- The cutoff `cₖ(x) = max(0, min(1, k + 1 - ‖x‖²))`: `1` for `‖x‖² ≤ k`, `0` for
`‖x‖² ≥ k + 1`. -/
private noncomputable def cutoff (k : ℕ) (x : σ → ℝ) : ℝ :=
  max 0 (min 1 ((k : ℝ) + 1 - ∑ i, x i ^ 2))

private theorem continuous_cutoff (k : ℕ) : Continuous (cutoff (σ := σ) k) := by
  unfold cutoff
  fun_prop

private theorem cutoff_nonneg (k : ℕ) (x : σ → ℝ) : 0 ≤ cutoff k x := le_max_left _ _

private theorem cutoff_le_one (k : ℕ) (x : σ → ℝ) : cutoff k x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private theorem cutoff_eq_one {k : ℕ} {x : σ → ℝ} (hx : ∑ i, x i ^ 2 ≤ k) : cutoff k x = 1 := by
  unfold cutoff
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private theorem cutoff_mono (x : σ → ℝ) : Monotone fun k : ℕ ↦ cutoff k x := fun k l hkl ↦ by
  have : (k : ℝ) ≤ l := Nat.cast_le.2 hkl
  change cutoff k x ≤ cutoff l x
  unfold cutoff
  gcongr

/-- The ball `‖x‖² ≤ r` is compact. -/
private theorem isCompact_sum_sq_le (r : ℝ) : IsCompact {x : σ → ℝ | ∑ i, x i ^ 2 ≤ r} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const) ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨(r + 1) / 2, fun x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by
    have : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have := hx.out
    linarith)]
  intro i
  have h₁ : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
    Finset.single_le_sum (f := fun j ↦ x j ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have h₂ := abs_le_sq_add_one_div_two (x i)
  rw [Real.norm_eq_abs]
  have := hx.out
  nlinarith

/-- `cₖ p` as a continuous function with compact support. -/
private noncomputable def cutoffMul (k : ℕ) (p : MvPolynomial σ ℝ) : C_c(σ → ℝ, ℝ) where
  toFun x := cutoff k x * eval x p
  continuous_toFun := (continuous_cutoff k).mul (MvPolynomial.continuous_eval p)
  hasCompactSupport' := HasCompactSupport.intro (isCompact_sum_sq_le ((k : ℝ) + 1)) fun x hx ↦ by
    have : (k : ℝ) + 1 < ∑ i, x i ^ 2 := lt_of_not_ge hx
    simp only [cutoff]
    rw [min_eq_right (by linarith), max_eq_left (by linarith), zero_mul]

private theorem cutoffMul_apply (k : ℕ) (p : MvPolynomial σ ℝ) (x : σ → ℝ) :
    cutoffMul k p x = cutoff k x * eval x p :=
  rfl

/-- `(1 - cₖ) p ≤ (1 + ‖x‖²) p / (k + 1)` where `p ≥ 0`. -/
private theorem sub_cutoff_mul_le (k : ℕ) {x : σ → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    t - cutoff k x * t ≤ (1 + ∑ i, x i ^ 2) * t / ((k : ℝ) + 1) := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  rw [le_div_iff₀ hk]
  by_cases hx : ∑ i, x i ^ 2 ≤ k
  · rw [cutoff_eq_one hx]
    have : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    nlinarith
  · have h2 : t - cutoff k x * t ≤ t := by nlinarith [cutoff_nonneg k x]
    have h3 : (k : ℝ) + 1 ≤ 1 + ∑ i, x i ^ 2 := by linarith [lt_of_not_ge hx]
    calc (t - cutoff k x * t) * ((k : ℝ) + 1) ≤ t * ((k : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right h2 hk.le
      _ ≤ (1 + ∑ i, x i ^ 2) * t := by nlinarith

/-! ### Integration -/

omit [Fintype σ]
variable [Finite σ]

/-- **Polynomials nonnegative on `K`**: such a `p` is integrable under the measure of the
extension, with integral `L p`, by monotone convergence along the cutoffs `cₖ p`. -/
private theorem integrable_and_integral_eq (hK : IsClosed K) {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    {g : dom K →ₗ[ℝ] ℝ} (hgL : ∀ p, g (poly K p) = L p)
    (hg : ∀ f : dom K, (∀ x ∈ K, 0 ≤ (f : (σ → ℝ) → ℝ) x) → 0 ≤ g f)
    {p : MvPolynomial σ ℝ} (hp : ∀ x ∈ K, 0 ≤ eval x p) :
    Integrable (fun x ↦ eval x p) (RealRMK.rieszMeasure (onCc g hg)) ∧
      ∫ x, eval x p ∂(RealRMK.rieszMeasure (onCc g hg)) = L p := by
  have := Fintype.ofFinite σ
  set μ := RealRMK.rieszMeasure (onCc g hg)
  have hae : ∀ᵐ x ∂μ, x ∈ K := by
    rw [ae_iff]
    simpa [compl_def] using rieszMeasure_compl_eq_zero hK hg
  obtain ⟨q, hq⟩ : ∃ q : MvPolynomial σ ℝ, ∀ x, eval x q = (1 + ∑ i, x i ^ 2) * eval x p :=
    ⟨(1 + ∑ i, X i ^ 2) * p, fun x ↦ by rw [eval_mul, eval_add, map_one, eval_sum]; simp⟩
  have hup : ∀ k, g (ofCc (cutoffMul k p)) ≤ L p := fun k ↦ by
    rw [← hgL]
    exact apply_le_apply hg fun x hx ↦ by
      rw [ofCc_apply, cutoffMul_apply, poly_apply]
      nlinarith [cutoff_le_one k x, hp x hx]
  have hlow : ∀ k : ℕ, L p - L q / ((k : ℝ) + 1) ≤ g (ofCc (cutoffMul k p)) := fun k ↦ by
    have h := apply_le_apply hg (f := poly K p - ofCc (cutoffMul k p))
      (f' := ((k : ℝ) + 1)⁻¹ • poly K q) fun x hx ↦ by
        change eval x p - cutoff k x * eval x p ≤ ((k : ℝ) + 1)⁻¹ * eval x q
        rw [hq, inv_mul_eq_div]
        exact sub_cutoff_mul_le k (hp x hx)
    rw [map_sub, map_smul, hgL, hgL, smul_eq_mul] at h
    rw [div_eq_inv_mul]
    linarith
  have htend : Tendsto (fun k : ℕ ↦ g (ofCc (cutoffMul k p))) atTop (𝓝 (L p)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hlow hup
    have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (L q)).const_sub (L p)
    rw [mul_zero, sub_zero] at this
    exact this.congr fun k ↦ by rw [mul_one_div]
  have hint : ∀ k, ∫⁻ x, ENNReal.ofReal (cutoffMul k p x) ∂μ =
      ENNReal.ofReal (g (ofCc (cutoffMul k p))) := fun k ↦ by
    have hi : Integrable (fun x ↦ cutoffMul k p x) μ :=
      (cutoffMul k p).continuous.integrable_of_hasCompactSupport (cutoffMul k p).hasCompactSupport
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (hae.mono fun x hx ↦ mul_nonneg (cutoff_nonneg k x) (hp x hx))]
    exact congrArg ENNReal.ofReal (RealRMK.integral_rieszMeasure (onCc g hg) (cutoffMul k p))
  have hmono : ∀ᵐ x ∂μ, Monotone fun k ↦ ENNReal.ofReal (cutoffMul k p x) :=
    hae.mono fun x hx _ _ hkl ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (cutoff_mono x hkl) (hp x hx))
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun k ↦ ENNReal.ofReal (cutoffMul k p x)) atTop
      (𝓝 (ENNReal.ofReal (eval x p))) :=
    Eventually.of_forall fun x ↦ tendsto_atTop_of_eventually_const (i₀ := ⌈∑ i, x i ^ 2⌉₊)
      fun k hk ↦ by
        rw [cutoffMul_apply, cutoff_eq_one ((Nat.le_ceil _).trans (Nat.cast_le.2 hk)), one_mul]
  have hmeas : ∀ k, AEMeasurable (fun x ↦ ENNReal.ofReal (cutoffMul k p x)) μ := fun k ↦
    (cutoffMul k p).continuous.measurable.ennreal_ofReal.aemeasurable
  have h₁ := lintegral_tendsto_of_tendsto_of_monotone hmeas hmono hlim
  rw [funext hint] at h₁
  have heq := tendsto_nhds_unique h₁ ((ENNReal.continuous_ofReal.tendsto _).comp htend)
  have hnn : 0 ≤ᵐ[μ] fun x ↦ eval x p := hae.mono fun x hx ↦ hp x hx
  have hLp : 0 ≤ L p := hgL p ▸ hg _ hp
  refine ⟨⟨(MvPolynomial.continuous_eval p).aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hnn, heq]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hnn
      (MvPolynomial.continuous_eval p).aestronglyMeasurable, heq, ENNReal.toReal_ofReal hLp]

end Haviland

/-- **Haviland's theorem**: for a closed set `K ⊆ ℝⁿ`, a linear functional `L` on the real
polynomials is nonnegative on every polynomial that is nonnegative on `K` if and only if it is
integration against a measure on `K`: a measure `μ` with `μ (ℝⁿ ∖ K) = 0`, under which every
polynomial is integrable, with `L p = ∫ p dμ` for every `p`.

Known; [Hav36] and, for `K = ℝⁿ`, [Hav35], as stated in [Dio23, Theorem 3.1.4]; see
[Lau09, Theorem 4.15] (proof in §4.6, by the M. Riesz extension theorem and the Riesz
representation theorem). -/
theorem haviland [Finite σ] {K : Set (σ → ℝ)} (hK : IsClosed K) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    (∀ p : MvPolynomial σ ℝ, (∀ x ∈ K, 0 ≤ eval x p) → 0 ≤ L p) ↔
      ∃ μ : Measure (σ → ℝ), μ Kᶜ = 0 ∧ ∀ p : MvPolynomial σ ℝ,
        Integrable (fun x ↦ eval x p) μ ∧ L p = ∫ x, eval x p ∂μ := by
  constructor
  · intro hL
    obtain ⟨g, hgL, hg⟩ := Haviland.exists_extension K L hL
    refine ⟨_, Haviland.rieszMeasure_compl_eq_zero hK hg, fun p ↦ ?_⟩
    have h₁ := Haviland.integrable_and_integral_eq hK hgL hg (p := (p + 1) ^ 2)
      fun x _ ↦ by simpa using sq_nonneg (eval x p + 1)
    have h₂ := Haviland.integrable_and_integral_eq hK hgL hg (p := (p - 1) ^ 2)
      fun x _ ↦ by simpa using sq_nonneg (eval x p - 1)
    have e : (fun x ↦ eval x p) =
        fun x ↦ (eval x ((p + 1) ^ 2) - eval x ((p - 1) ^ 2)) / 4 := funext fun x ↦ by
      simp only [map_pow, map_add, map_sub, map_one]
      ring
    have e4 : (p + 1) ^ 2 - (p - 1) ^ 2 = (4 : ℝ) • p := by
      rw [smul_eq_C_mul, show (C 4 : MvPolynomial σ ℝ) = 4 from map_ofNat C 4]
      ring
    have eL : L p = (L ((p + 1) ^ 2) - L ((p - 1) ^ 2)) / 4 := by
      rw [← map_sub, e4, map_smul, smul_eq_mul]
      ring
    rw [e, eL, ← h₁.2, ← h₂.2, integral_div, integral_sub h₁.1 h₂.1]
    exact ⟨(h₁.1.sub h₂.1).div_const 4, rfl⟩
  · rintro ⟨μ, hμ, h⟩ p hp
    rw [(h p).2]
    have hae : ∀ᵐ x ∂μ, x ∈ K := by
      rw [ae_iff]
      simpa [compl_def] using hμ
    exact integral_nonneg_of_ae (hae.mono fun x hx ↦ hp x hx)

end SoS
