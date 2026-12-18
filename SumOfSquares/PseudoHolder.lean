module

public import SumOfSquares.PseudoExpectation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Hölder's inequality for pseudo-expectations

For a degree-`ℓ` pseudo-expectation `Ẽ`, `n ≥ 1`, and polynomials `f`, `g` with `deg f, deg g ≤ e`
and `2n e ≤ ℓ`, `Ẽ[f^(2n-1) g] ≤ Ẽ[f^(2n)]^((2n-1)/(2n)) Ẽ[g^(2n)]^(1/(2n))`, as for true
expectations. Applying `Ẽ` to the tangent line inequality for `y ↦ y^(2n)` at `c = s f`
(`SoS.isSumSq_pow_tangent`) gives `2n s^(2n-1) Ẽ[f^(2n-1) g] ≤ Ẽ[g^(2n)] + (2n-1) s^(2n) Ẽ[f^(2n)]`
for every real `s`. With `a = Ẽ[f^(2n)]^(1/(2n))` and `b = Ẽ[g^(2n)]^(1/(2n))`, the choice
`s = b / a` gives `Ẽ[f^(2n-1) g] ≤ a^(2n-1) b` when `a, b > 0`; when `a = 0` (`s → ∞`) or `b = 0`
(`s → 0`), it gives `Ẽ[f^(2n-1) g] ≤ 0`. Minkowski's inequality follows by splitting
`(f + g)^(2n) = (f + g)^(2n-1) f + (f + g)^(2n-1) g`.

* `SoS.PseudoExpectation.two_mul_pow_mul_apply_pow_mul_le`:
  `2n s^(2n-1) Ẽ[f^(2n-1) g] ≤ Ẽ[g^(2n)] + (2n-1) s^(2n) Ẽ[f^(2n)]` for every real `s`.
* **Hölder's inequality** (`SoS.PseudoExpectation.apply_pow_mul_le_rpow`):
  `Ẽ[f^(2n-1) g] ≤ Ẽ[f^(2n)]^((2n-1)/(2n)) Ẽ[g^(2n)]^(1/(2n))` for `n ≠ 0`.
* **Minkowski's inequality** (`SoS.PseudoExpectation.rpow_apply_add_pow_le`):
  `Ẽ[(f + g)^(2n)]^(1/(2n)) ≤ Ẽ[f^(2n)]^(1/(2n)) + Ẽ[g^(2n)]^(1/(2n))` for `n ≠ 0`; for `n = 2`,
  the triangle inequality for `f ↦ Ẽ[f⁴]^(1/4)`.

## References

* [A. Bakshi and P. K. Kothari, *Outlier-robust clustering of non-spherical mixtures*][BK20]
* [B. Barak, F. G. S. L. Brandão, A. W. Harrow, J. A. Kelner, D. Steurer, and Y. Zhou,
  *Hypercontractivity, sum-of-squares proofs, and their applications*][BBHKSZ12]
* [B. Barak and D. Steurer, *Sum-of-squares proofs and the quest toward optimal algorithms*][BS14]
-/

@[expose] public section

namespace SoS

open MvPolynomial

/-- Optimizing over `s`: if `a, b ≥ 0`, `m ≠ 0` and `(m + 1) s^m x ≤ b^(m+1) + m s^(m+1) a^(m+1)`
for every `s > 0`, then `x ≤ a^m b`. -/
private theorem le_pow_mul_of_forall_pos {x a b : ℝ} {m : ℕ} (hm : m ≠ 0) (ha : 0 ≤ a)
    (hb : 0 ≤ b)
    (h : ∀ s : ℝ, 0 < s → (m + 1) * s ^ m * x ≤ b ^ (m + 1) + m * s ^ (m + 1) * a ^ (m + 1)) :
    x ≤ a ^ m * b := by
  rcases ha.eq_or_lt with rfl | ha
  · -- `a = 0`: `x ≤ 0`, from `s = 1 + b^(m+1) / x` if `x > 0`.
    rw [zero_pow hm, zero_mul]
    by_contra! hx
    have hB := pow_nonneg hb (m + 1)
    have hs1 : 1 ≤ 1 + b ^ (m + 1) / x := le_add_of_nonneg_right (div_nonneg hB hx.le)
    have h1 := h _ (one_pos.trans_le hs1)
    rw [zero_pow (Nat.succ_ne_zero m), mul_zero, add_zero] at h1
    have hsx : (1 + b ^ (m + 1) / x) * x = x + b ^ (m + 1) := by
      rw [add_mul, one_mul, div_mul_cancel₀ _ hx.ne']
    have h2 := mul_le_mul_of_nonneg_right (le_self_pow₀ hs1 hm) hx.le
    have h3 : 0 ≤ (m : ℝ) * ((1 + b ^ (m + 1) / x) ^ m * x) := by positivity
    linarith
  rcases hb.eq_or_lt with rfl | hb
  · -- `b = 0`: `x ≤ 0`, from `s = x / a^(m+1)` if `x > 0`.
    rw [mul_zero]
    by_contra! hx
    obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ x = s * a ^ (m + 1) :=
      ⟨x / a ^ (m + 1), by positivity, (div_mul_cancel₀ _ (by positivity)).symm⟩
    have h1 := h s hs
    rw [zero_pow (Nat.succ_ne_zero m), zero_add, pow_succ s] at h1
    have h2 : 0 < s ^ m * s * a ^ (m + 1) := by positivity
    linarith
  · -- `a, b > 0`: `s = b / a`.
    obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ b = s * a :=
      ⟨b / a, by positivity, (div_mul_cancel₀ _ ha.ne').symm⟩
    have key : (m + 1) * s ^ m * x ≤ (m + 1) * s ^ m * (a ^ m * (s * a)) :=
      (h s hs).trans_eq (by ring)
    exact le_of_mul_le_mul_left key (by positivity)

namespace PseudoExpectation

variable {σ : Type*} {ℓ : ℕ} (E : PseudoExpectation σ ℓ)

/-- `Ẽ[f^(2n)] ≥ 0` when `deg f ≤ e` and `2 n e ≤ ℓ`. -/
private theorem apply_pow_two_mul_nonneg {f : MvPolynomial σ ℝ} {e n : ℕ}
    (hf : f.totalDegree ≤ e) (hℓ : 2 * n * e ≤ ℓ) : 0 ≤ E (f ^ (2 * n)) := by
  rw [two_mul, pow_add]
  have := totalDegree_pow_le_of_le n hf
  rw [Nat.mul_assoc] at hℓ
  exact E.map_mul_self_nonneg (by omega)

/-- `2n s^(2n-1) Ẽ[f^(2n-1) g] ≤ Ẽ[g^(2n)] + (2n-1) s^(2n) Ẽ[f^(2n)]` for every real `s`, when
`deg f, deg g ≤ e` and `2 n e ≤ ℓ`: `Ẽ` applied to the tangent line inequality
`g^(2n) - 2n (s f)^(2n-1) g + (2n-1) (s f)^(2n) ≥ 0`.

No SoS source found; for the tangent-line bound, `Ẽ` is nonnegative on the sum of squares `g^{2n} -
2n (sf)^{2n-1} g + (2n - 1) (sf)^{2n}`. -/
theorem two_mul_pow_mul_apply_pow_mul_le {f g : MvPolynomial σ ℝ} {e n : ℕ}
    (hf : f.totalDegree ≤ e) (hg : g.totalDegree ≤ e) (hℓ : 2 * n * e ≤ ℓ) (s : ℝ) :
    2 * n * s ^ (2 * n - 1) * E (f ^ (2 * n - 1) * g) ≤
      E (g ^ (2 * n)) + (2 * n - 1) * s ^ (2 * n) * E (f ^ (2 * n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hc : (C s * f).totalDegree ≤ e := (totalDegree_C_mul_le' s f).trans hf
  have hdeg : (g ^ (2 * n) - C (2 * n : ℝ) * (C s * f) ^ (2 * n - 1) * g +
      C (2 * n - 1 : ℝ) * (C s * f) ^ (2 * n)).totalDegree ≤ ℓ := by
    refine (totalDegree_add_le_of_le (totalDegree_sub_le_of_le (totalDegree_pow_le_of_le _ hg)
      (totalDegree_mul_le_of_le ((totalDegree_C_mul_le' _ _).trans
        (totalDegree_pow_le_of_le _ hc)) hg))
      ((totalDegree_C_mul_le' _ _).trans (totalDegree_pow_le_of_le _ hc))).trans ?_
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega), max_self, max_self]
    exact hℓ
  have h := E.nonneg_of_isSumSq (isSumSq_pow_tangent g (C s * f) hn) hdeg
  have e : g ^ (2 * n) - C (2 * n : ℝ) * (C s * f) ^ (2 * n - 1) * g +
      C (2 * n - 1 : ℝ) * (C s * f) ^ (2 * n) = g ^ (2 * n) -
        C (2 * n * s ^ (2 * n - 1)) * (f ^ (2 * n - 1) * g) +
          C ((2 * n - 1) * s ^ (2 * n)) * f ^ (2 * n) := by
    simp only [map_mul, map_pow, mul_pow]
    ring
  rw [e, map_add, map_sub, map_C_mul, map_C_mul] at h
  linarith

/-- `Ẽ[f^(2n-1) g] ≤ (Ẽ[f^(2n)]^(1/(2n)))^(2n-1) Ẽ[g^(2n)]^(1/(2n))`. -/
private theorem apply_pow_mul_le_pow_mul {f g : MvPolynomial σ ℝ} {e n : ℕ}
    (hf : f.totalDegree ≤ e) (hg : g.totalDegree ≤ e) (hℓ : 2 * n * e ≤ ℓ) (hn : n ≠ 0) :
    E (f ^ (2 * n - 1) * g) ≤
      (E (f ^ (2 * n)) ^ (1 / (2 * n) : ℝ)) ^ (2 * n - 1) *
        E (g ^ (2 * n)) ^ (1 / (2 * n) : ℝ) := by
  have hA := E.apply_pow_two_mul_nonneg hf hℓ
  have hB := E.apply_pow_two_mul_nonneg hg hℓ
  have h := E.two_mul_pow_mul_apply_pow_mul_le hf hg hℓ
  obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 1 := ⟨2 * n - 1, by omega⟩
  have hm' : (2 * n : ℝ) = m + 1 := by exact_mod_cast hm
  have hc : (1 / (2 * n : ℝ)) = ((m + 1 : ℕ) : ℝ)⁻¹ := by rw [hm', one_div, Nat.cast_succ]
  rw [show 2 * n - 1 = m by omega, hm] at h ⊢
  rw [hm] at hA hB
  rw [hc]
  refine le_pow_mul_of_forall_pos (by omega) (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _)
    fun s _ ↦ ?_
  rw [Real.rpow_inv_natCast_pow hA (Nat.succ_ne_zero m),
    Real.rpow_inv_natCast_pow hB (Nat.succ_ne_zero m)]
  have hs := h s
  rwa [hm', add_sub_cancel_right] at hs

/-- **Hölder's inequality**: `Ẽ[f^(2n-1) g] ≤ Ẽ[f^(2n)]^((2n-1)/(2n)) Ẽ[g^(2n)]^(1/(2n))` for
`n ≠ 0`, when `deg f, deg g ≤ e` and `2 n e ≤ ℓ`.

Extends [BK20, Fact 3.11] (stated without proof), [BBHKSZ12, Corollary A.5] (the exponent `4`, for
sequences), and [BS14, Lemma 4.4] (exponents that are powers of `2`, for sequences, proof
sketched): a proof for every even exponent. -/
theorem apply_pow_mul_le_rpow {f g : MvPolynomial σ ℝ} {e n : ℕ} (hf : f.totalDegree ≤ e)
    (hg : g.totalDegree ≤ e) (hℓ : 2 * n * e ≤ ℓ) (hn : n ≠ 0) :
    E (f ^ (2 * n - 1) * g) ≤
      E (f ^ (2 * n)) ^ ((2 * n - 1) / (2 * n) : ℝ) * E (g ^ (2 * n)) ^ (1 / (2 * n) : ℝ) := by
  refine (E.apply_pow_mul_le_pow_mul hf hg hℓ hn).trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (E.apply_pow_two_mul_nonneg hf hℓ),
    Nat.cast_sub (by omega)]
  push_cast
  ring_nf

/-- **Minkowski's inequality**:
`Ẽ[(f + g)^(2n)]^(1/(2n)) ≤ Ẽ[f^(2n)]^(1/(2n)) + Ẽ[g^(2n)]^(1/(2n))` for `n ≠ 0`, when
`deg f, deg g ≤ e` and `2 n e ≤ ℓ`. For `n = 2`, the triangle inequality for `f ↦ Ẽ[f⁴]^(1/4)`.

Extends, for Minkowski's inequality, [BS14, Lemma 4.5] (the exponent `4`, for the `ℓ₄` norm of
vectors, which contains the case of one polynomial): every even exponent. -/
theorem rpow_apply_add_pow_le {f g : MvPolynomial σ ℝ} {e n : ℕ} (hf : f.totalDegree ≤ e)
    (hg : g.totalDegree ≤ e) (hℓ : 2 * n * e ≤ ℓ) (hn : n ≠ 0) :
    E ((f + g) ^ (2 * n)) ^ (1 / (2 * n) : ℝ) ≤
      E (f ^ (2 * n)) ^ (1 / (2 * n) : ℝ) + E (g ^ (2 * n)) ^ (1 / (2 * n) : ℝ) := by
  have hfg : (f + g).totalDegree ≤ e := (totalDegree_add_le_of_le hf hg).trans (max_self e).le
  have hH := E.apply_pow_two_mul_nonneg hfg hℓ
  have hu := Real.rpow_nonneg (E.apply_pow_two_mul_nonneg hf hℓ) (1 / (2 * n) : ℝ)
  have hv := Real.rpow_nonneg (E.apply_pow_two_mul_nonneg hg hℓ) (1 / (2 * n) : ℝ)
  have h1 := E.apply_pow_mul_le_pow_mul hfg hf hℓ hn
  have h2 := E.apply_pow_mul_le_pow_mul hfg hg hℓ hn
  -- `Ẽ[(f + g)^(2n)] = Ẽ[(f + g)^(2n-1) f] + Ẽ[(f + g)^(2n-1) g]`.
  have hsplit : E ((f + g) ^ (2 * n)) =
      E ((f + g) ^ (2 * n - 1) * f) + E ((f + g) ^ (2 * n - 1) * g) := by
    rw [← map_add, ← mul_add, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hpow : (E ((f + g) ^ (2 * n)) ^ (1 / (2 * n) : ℝ)) ^ (2 * n) = E ((f + g) ^ (2 * n)) := by
    rw [show (1 / (2 * n) : ℝ) = ((2 * n : ℕ) : ℝ)⁻¹ by push_cast; rw [one_div]]
    exact Real.rpow_inv_natCast_pow hH (by omega)
  set a := E ((f + g) ^ (2 * n)) ^ (1 / (2 * n) : ℝ)
  rcases (show 0 ≤ a from Real.rpow_nonneg hH _).eq_or_lt with h0 | ha
  · rw [← h0]
    exact add_nonneg hu hv
  -- `a^(2n-1) a = a^(2n) ≤ a^(2n-1) (u + v)`.
  have key : a ^ (2 * n - 1) * a ≤ a ^ (2 * n - 1) *
      (E (f ^ (2 * n)) ^ (1 / (2 * n) : ℝ) + E (g ^ (2 * n)) ^ (1 / (2 * n) : ℝ)) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega), hpow, hsplit, mul_add]
    linarith
  exact le_of_mul_le_mul_left key (pow_pos ha _)

end PseudoExpectation

end SoS
