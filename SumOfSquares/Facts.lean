module

public import SumOfSquares.PseudoExpectation

/-!
# Basic facts about pseudo-expectations

* `SoS.PseudoExpectation.sq_apply_mul_le`: the Cauchy–Schwarz inequality
  `Ẽ[f g]² ≤ Ẽ[f f] Ẽ[g g]` for `f`, `g` of degree at most `ℓ / 2`, and
  `SoS.PseudoExpectation.abs_apply_mul_le`: `|Ẽ[f g]| ≤ √Ẽ[f f] √Ẽ[g g]`.
* `SoS.PseudoExpectation.reweight`: reweighting by a sum of squares `p` of degree `t` with
  `Ẽ p ≠ 0`, `f ↦ Ẽ[p f] / Ẽ[p]`, a pseudo-expectation of degree `ℓ - t` that still satisfies every
  system `Ẽ` satisfies (`SoS.PseudoExpectation.Satisfies.reweight`).
-/

@[expose] public section

namespace SoS

namespace PseudoExpectation

open MvPolynomial

variable {σ : Type*} {ℓ : ℕ} (E : PseudoExpectation σ ℓ)

/-- **The Cauchy–Schwarz inequality** for pseudo-expectations: `Ẽ[f g]² ≤ Ẽ[f f] Ẽ[g g]` for
`f`, `g` of degree at most `ℓ / 2`. -/
theorem sq_apply_mul_le {f g : MvPolynomial σ ℝ} (hf : 2 * f.totalDegree ≤ ℓ)
    (hg : 2 * g.totalDegree ≤ ℓ) : E (f * g) ^ 2 ≤ E (f * f) * E (g * g) :=
  E.isPosSemidef.sq_apply_mul_le hf hg

/-- **The Cauchy–Schwarz inequality**, `|Ẽ[f g]| ≤ √Ẽ[f f] √Ẽ[g g]`, for `f`, `g` of degree at most
`ℓ / 2`. -/
theorem abs_apply_mul_le {f g : MvPolynomial σ ℝ} (hf : 2 * f.totalDegree ≤ ℓ)
    (hg : 2 * g.totalDegree ≤ ℓ) : |E (f * g)| ≤ √(E (f * f)) * √(E (g * g)) := by
  rw [← Real.sqrt_mul (E.map_mul_self_nonneg hf), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (E.sq_apply_mul_le hf hg)

/-- A sum of squares `p` of degree at most `ℓ` with `Ẽ p ≠ 0` has `Ẽ p > 0`. -/
theorem pos_of_isSumSq {p : MvPolynomial σ ℝ} (hp : IsSumSq p) (hdeg : p.totalDegree ≤ ℓ)
    (hE : E p ≠ 0) : 0 < E p :=
  (E.nonneg_of_isSumSq hp hdeg).lt_of_ne' hE

/-- **Reweighting**: for a sum of squares `p` of degree at most `t ≤ ℓ` with `Ẽ p ≠ 0`, the
functional `f ↦ Ẽ[p f] / Ẽ[p]` is a pseudo-expectation of degree `ℓ - t`. -/
noncomputable def reweight (t : ℕ) (p : MvPolynomial σ ℝ) (hp : IsSumSq p)
    (hdeg : p.totalDegree ≤ t) (htℓ : t ≤ ℓ) (hE : E p ≠ 0) : PseudoExpectation σ (ℓ - t) where
  toLinearMap := (E p)⁻¹ • (E.toLinearMap ∘ₗ LinearMap.mulLeft ℝ p)
  map_one' := by
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_one,
      smul_eq_mul, coe_toLinearMap]
    exact inv_mul_cancel₀ hE
  isPosSemidef := (E.isPosSemidef.comp_mulLeft hp hdeg (by omega)).smul
    (inv_nonneg.2 (E.pos_of_isSumSq hp (hdeg.trans htℓ) hE).le)

@[simp] theorem reweight_apply (t : ℕ) (p : MvPolynomial σ ℝ) (hp : IsSumSq p)
    (hdeg : p.totalDegree ≤ t) (htℓ : t ≤ ℓ) (hE : E p ≠ 0) (f : MvPolynomial σ ℝ) :
    E.reweight t p hp hdeg htℓ hE f = E (p * f) / E p := by
  change (E p)⁻¹ * E (p * f) = _
  rw [div_eq_inv_mul]

variable {E}

/-- The reweighting still satisfies every system that `Ẽ` satisfies. -/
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

end PseudoExpectation

end SoS
