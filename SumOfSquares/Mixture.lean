module

public import SumOfSquares.PseudoExpectation

/-!
# Mixtures of pseudo-expectations

The mixture `(1 - t) Ẽ + t Ẽ'` of two pseudo-expectations is one
(`SoS.PseudoExpectation.mix`). It satisfies every system both satisfy, and satisfies a system up to
the mixture of the errors (`SoS.PseudoExpectation.ApproxSatisfies.mix`). Arguments by approximate
optimality compare the output of the algorithm with such mixtures.
-/

@[expose] public section

namespace SoS.PseudoExpectation

open MvPolynomial

variable {σ : Type*} {ℓ : ℕ}

/-- The mixture `(1 - t) Ẽ + t Ẽ'`, for `0 ≤ t ≤ 1`. -/
noncomputable def mix (E E' : PseudoExpectation σ ℓ) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    PseudoExpectation σ ℓ where
  toLinearMap := (1 - t) • E.toLinearMap + t • E'.toLinearMap
  map_one' := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [E.map_one', E'.map_one']
    ring
  isPosSemidef :=
    (E.isPosSemidef.smul (sub_nonneg.2 h1)).add (E'.isPosSemidef.smul h0)

@[simp] theorem mix_apply (E E' : PseudoExpectation σ ℓ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (f : MvPolynomial σ ℝ) : mix E E' t h0 h1 f = (1 - t) * E f + t * E' f := rfl

/-- A mixture of pseudo-expectations satisfying a system satisfies it. -/
theorem Satisfies.mix {A : System σ} {E E' : PseudoExpectation σ ℓ} (hE : E.Satisfies A)
    (hE' : E'.Satisfies A) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (mix E E' t h0 h1).Satisfies A := by
  have h1t : 0 ≤ 1 - t := by linarith
  refine ⟨fun S hS s hs hd ↦ ?_, fun h hh r hd ↦ ?_⟩
  · rw [mix_apply]
    exact add_nonneg (mul_nonneg h1t (hE.1 S hS s hs hd)) (mul_nonneg h0 (hE'.1 S hS s hs hd))
  · rw [mix_apply, hE.2 h hh r hd, hE'.2 h hh r hd]
    ring

/-- A mixture satisfies a system up to the mixture of the errors. -/
theorem ApproxSatisfies.mix {A : System σ} {E E' : PseudoExpectation σ ℓ} {η η' : ℝ}
    (hE : E.ApproxSatisfies A η) (hE' : E'.ApproxSatisfies A η') {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : (mix E E' t h0 h1).ApproxSatisfies A ((1 - t) * η + t * η') := by
  have h1t : 0 ≤ 1 - t := by linarith
  refine ⟨fun S hS s hs hd ↦ ?_, fun h hh r hd ↦ ?_⟩
  · rw [mix_apply]
    have e1 := mul_le_mul_of_nonneg_left (hE.1 S hS s hs hd) h1t
    have e2 := mul_le_mul_of_nonneg_left (hE'.1 S hS s hs hd) h0
    nlinarith
  · rw [mix_apply]
    have e1 := mul_le_mul_of_nonneg_left (hE.2 h hh r hd) h1t
    have e2 := mul_le_mul_of_nonneg_left (hE'.2 h hh r hd) h0
    calc |(1 - t) * E (r * h) + t * E' (r * h)|
        ≤ (1 - t) * |E (r * h)| + t * |E' (r * h)| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg h1t, abs_of_nonneg h0]
      _ ≤ (1 - t) * (η * coeffNorm r * coeffNorm h) + t * (η' * coeffNorm r * coeffNorm h) :=
          add_le_add e1 e2
      _ = ((1 - t) * η + t * η') * coeffNorm r * coeffNorm h := by ring

end SoS.PseudoExpectation
