module

public import SumOfSquares.Facts
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Log-convexity of pseudo-moments

For a degree-`ℓ` pseudo-expectation `Ẽ` and a sum of squares `X` with `s deg X ≤ ℓ`, the
pseudo-moments `a r = Ẽ[X^r]`, `r ≤ s`, form a log-convex sequence with `a 0 = 1`, as for true
moments: by Cauchy–Schwarz on `X^k · X^(k+1)` for odd `r = 2k + 1`, and, for the localized
functional `h ↦ Ẽ[X h]`, on `X^(k-1) · X^k` for even `r = 2k`. So `Ẽ[X^r] ≤ Ẽ[X^s]^(r/s)`.

* `SoS.pow_le_pow_of_sq_le_mul`: a sequence of reals with `a 0 = 1`, `a r ≥ 0`, and
  `a r² ≤ a (r-1) a (r+1)` for `1 ≤ r < t` has `a r^s ≤ a s^r` for `r ≤ s ≤ t`.
* `SoS.PseudoExpectation.sq_apply_pow_le`: `Ẽ[X^r]² ≤ Ẽ[X^(r-1)] Ẽ[X^(r+1)]` for `1 ≤ r < s`.
* `SoS.PseudoExpectation.pow_apply_pow_le`: `Ẽ[X^r]^s ≤ Ẽ[X^s]^r` for `r ≤ s`, and
  `SoS.PseudoExpectation.apply_pow_le_rpow`: `Ẽ[X^r] ≤ Ẽ[X^s]^(r/s)`.
* For `X = Y²`, with any polynomial `Y`: `Ẽ[Y]^(2t) ≤ Ẽ[Y^(2t)]`
  (`SoS.PseudoExpectation.pow_apply_le`) and `Ẽ[Y] ≤ Ẽ[Y^(2t)]^(1/(2t))`
  (`SoS.PseudoExpectation.apply_le_rpow`).

## References

* [B. Barak, J. A. Kelner, and D. Steurer, *Rounding sum-of-squares relaxations*][BKS14]
* [J. B. Lasserre, *Convexity in semialgebraic geometry and polynomial optimization*][Las09]
-/

@[expose] public section

namespace SoS

open MvPolynomial

/-! ### Log-convex sequences -/

/-- One step of log-convexity: if `a 0 = 1`, `a r ≥ 0` for `r ≤ t` and `a r² ≤ a (r-1) a (r+1)`
for `1 ≤ r < t`, then `a r^(r+1) ≤ a (r+1)^r` for `r < t`. -/
private theorem pow_succ_le_pow_of_sq_le_mul {a : ℕ → ℝ} {t : ℕ} (h0 : a 0 = 1)
    (hnn : ∀ r ≤ t, 0 ≤ a r) (hlc : ∀ r, 1 ≤ r → r < t → a r ^ 2 ≤ a (r - 1) * a (r + 1)) :
    ∀ r < t, a r ^ (r + 1) ≤ a (r + 1) ^ r := by
  intro r
  induction r with
  | zero => intro _; simp [h0]
  | succ r ih =>
    intro hr
    have ih := ih (by omega)
    have h := hlc (r + 1) (by omega) hr
    rw [Nat.add_sub_cancel] at h
    have ha1 : 0 ≤ a (r + 1) := hnn _ hr.le
    have ha2 : 0 ≤ a (r + 1 + 1) := hnn _ hr
    -- `a (r+1)^r a (r+1)^(r+2) = (a (r+1)²)^(r+1) ≤ a r^(r+1) a (r+2)^(r+1)
    --   ≤ a (r+1)^r a (r+2)^(r+1)`.
    have key : a (r + 1) ^ r * a (r + 1) ^ (r + 1 + 1) ≤
        a (r + 1) ^ r * a (r + 1 + 1) ^ (r + 1) := by
      calc a (r + 1) ^ r * a (r + 1) ^ (r + 1 + 1) = (a (r + 1) ^ 2) ^ (r + 1) := by ring
        _ ≤ (a r * a (r + 1 + 1)) ^ (r + 1) := pow_le_pow_left₀ (sq_nonneg _) h _
        _ = a r ^ (r + 1) * a (r + 1 + 1) ^ (r + 1) := mul_pow _ _ _
        _ ≤ a (r + 1) ^ r * a (r + 1 + 1) ^ (r + 1) :=
          mul_le_mul_of_nonneg_right ih (pow_nonneg ha2 _)
    rcases ha1.eq_or_lt with h1 | h1
    · rw [← h1, zero_pow (by omega)]
      exact pow_nonneg ha2 _
    · exact le_of_mul_le_mul_left key (pow_pos h1 _)

/-- **Log-convexity**: if `a 0 = 1`, `a r ≥ 0` for `r ≤ t` and `a r² ≤ a (r-1) a (r+1)` for
`1 ≤ r < t`, then `a r^s ≤ a s^r` for `r ≤ s ≤ t`. -/
theorem pow_le_pow_of_sq_le_mul {a : ℕ → ℝ} {t : ℕ} (h0 : a 0 = 1)
    (hnn : ∀ r ≤ t, 0 ≤ a r) (hlc : ∀ r, 1 ≤ r → r < t → a r ^ 2 ≤ a (r - 1) * a (r + 1))
    {r s : ℕ} (hrs : r ≤ s) (hs : s ≤ t) : a r ^ s ≤ a s ^ r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [h0]
  have hstep := pow_succ_le_pow_of_sq_le_mul h0 hnn hlc
  induction s, hrs using Nat.le_induction with
  | base => exact le_rfl
  | succ s hrs ih =>
    have ih := ih (by omega)
    have hs' := hstep s (by omega)
    have har : 0 ≤ a r := hnn r (by omega)
    have has : 0 ≤ a s := hnn s (by omega)
    have has1 : 0 ≤ a (s + 1) := hnn (s + 1) hs
    -- Raise both sides to the power `s ≠ 0`.
    refine (pow_le_pow_iff_left₀ (pow_nonneg har _) (pow_nonneg has1 _)
      (show s ≠ 0 by omega)).1 ?_
    calc (a r ^ (s + 1)) ^ s = (a r ^ s) ^ (s + 1) := by ring
      _ ≤ (a s ^ r) ^ (s + 1) := pow_le_pow_left₀ (pow_nonneg har _) ih _
      _ = (a s ^ (s + 1)) ^ r := by ring
      _ ≤ (a (s + 1) ^ s) ^ r := pow_le_pow_left₀ (pow_nonneg has _) hs' _
      _ = (a (s + 1) ^ r) ^ s := by ring

namespace PseudoExpectation

variable {σ : Type*} {ℓ : ℕ} (E : PseudoExpectation σ ℓ)

/-- `Ẽ[X^r] ≥ 0` for a sum of squares `X` of degree at most `e` and `r e ≤ ℓ`. -/
private theorem apply_pow_nonneg {X : MvPolynomial σ ℝ} (hX : IsSumSq X) {e r : ℕ}
    (hXe : X.totalDegree ≤ e) (hℓ : r * e ≤ ℓ) : 0 ≤ E (X ^ r) :=
  E.nonneg_of_isSumSq (IsSumSq.pow hX r) ((totalDegree_pow_le_of_le r hXe).trans hℓ)

/-- Log-convexity of the pseudo-moments of a sum of squares `X`:
`Ẽ[X^r]² ≤ Ẽ[X^(r-1)] Ẽ[X^(r+1)]` for `1 ≤ r < s`, when `deg X ≤ e` and `s e ≤ ℓ`.

Extends [BKS14, Lemma A.4] (`Ẽ P^{r'} ≥ (Ẽ P^r)^{r'/r}` for a sum of squares `P` of degree `d`, `r =
ck` and `r' = (c + 1)k`, in degree at least `10dck`; for `k = 1`, chained, every `r ≤ s` in degree
at least `10d(s - 1)`): the degree `s deg X`. -/
theorem sq_apply_pow_le {X : MvPolynomial σ ℝ} (hX : IsSumSq X) {e s : ℕ}
    (hXe : X.totalDegree ≤ e) (hℓ : s * e ≤ ℓ) {r : ℕ} (hr : 1 ≤ r) (hrs : r < s) :
    E (X ^ r) ^ 2 ≤ E (X ^ (r - 1)) * E (X ^ (r + 1)) := by
  have hr1 : (r + 1) * e ≤ ℓ := (Nat.mul_le_mul_right e hrs).trans hℓ
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' r
  · -- `r = 2k`, `k = j + 1`: Cauchy–Schwarz for `h ↦ Ẽ[X h]` on `X^j · X^(j+1)`.
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hj : (2 * (j + 1) + 1) * e = 2 * (j * e) + 3 * e := by ring
    have hf := totalDegree_pow_le_of_le j hXe
    have hg := totalDegree_pow_le_of_le (j + 1) hXe
    rw [show (j + 1) * e = j * e + e by ring] at hg
    have hΛ := E.isPosSemidef.comp_mulLeft hX hXe (D' := ℓ - e) (by omega)
    have h := hΛ.sq_apply_mul_le (f := X ^ j) (g := X ^ (j + 1)) (by omega) (by omega)
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, coe_toLinearMap] at h
    rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
    rwa [show X * (X ^ j * X ^ (j + 1)) = X ^ (2 * (j + 1)) by ring,
      show X * (X ^ j * X ^ j) = X ^ (2 * j + 1) by ring,
      show X * (X ^ (j + 1) * X ^ (j + 1)) = X ^ (2 * (j + 1) + 1) by ring] at h
  · -- `r = 2k + 1`: Cauchy–Schwarz for `Ẽ` on `X^k · X^(k+1)`.
    have hk : (2 * k + 1 + 1) * e = 2 * (k * e) + 2 * e := by ring
    have hf := totalDegree_pow_le_of_le k hXe
    have hg := totalDegree_pow_le_of_le (k + 1) hXe
    rw [show (k + 1) * e = k * e + e by ring] at hg
    have h := E.sq_apply_mul_le (f := X ^ k) (g := X ^ (k + 1)) (by omega) (by omega)
    rw [Nat.add_sub_cancel]
    rwa [show X ^ k * X ^ (k + 1) = X ^ (2 * k + 1) by ring,
      show X ^ k * X ^ k = X ^ (2 * k) by ring,
      show X ^ (k + 1) * X ^ (k + 1) = X ^ (2 * k + 1 + 1) by ring] at h

/-- **Comparing pseudo-moments**: `Ẽ[X^r]^s ≤ Ẽ[X^s]^r` for `r ≤ s`, when `X` is a sum of squares,
`deg X ≤ e` and `s e ≤ ℓ`.

Extends [BKS14, Lemma A.4] (`Ẽ P^{r'} ≥ (Ẽ P^r)^{r'/r}` for a sum of squares `P` of degree `d`, `r =
ck` and `r' = (c + 1)k`, in degree at least `10dck`; for `k = 1`, chained, every `r ≤ s` in degree
at least `10d(s - 1)`): the degree `s deg X`. -/
theorem pow_apply_pow_le {X : MvPolynomial σ ℝ} (hX : IsSumSq X) {e s : ℕ}
    (hXe : X.totalDegree ≤ e) (hℓ : s * e ≤ ℓ) {r : ℕ} (hrs : r ≤ s) :
    E (X ^ r) ^ s ≤ E (X ^ s) ^ r :=
  pow_le_pow_of_sq_le_mul (a := fun k ↦ E (X ^ k)) (t := s) (by simp)
    (fun _ hk ↦ E.apply_pow_nonneg hX hXe ((Nat.mul_le_mul_right e hk).trans hℓ))
    (fun _ hk hks ↦ E.sq_apply_pow_le hX hXe hℓ hk hks) hrs le_rfl

/-- `Ẽ[X^r] ≤ Ẽ[X^s]^(r/s)` for `r ≤ s`, `s ≠ 0`, when `X` is a sum of squares, `deg X ≤ e` and
`s e ≤ ℓ`.

Extends [BKS14, Lemma A.4] (`Ẽ P^{r'} ≥ (Ẽ P^r)^{r'/r}` for a sum of squares `P` of degree `d`, `r =
ck` and `r' = (c + 1)k`, in degree at least `10dck`; for `k = 1`, chained, every `r ≤ s` in degree
at least `10d(s - 1)`): the degree `s deg X`. -/
theorem apply_pow_le_rpow {X : MvPolynomial σ ℝ} (hX : IsSumSq X) {e s : ℕ}
    (hXe : X.totalDegree ≤ e) (hℓ : s * e ≤ ℓ) (hs : s ≠ 0) {r : ℕ} (hrs : r ≤ s) :
    E (X ^ r) ≤ E (X ^ s) ^ ((r : ℝ) / s) := by
  have h := E.pow_apply_pow_le hX hXe hℓ hrs
  have h0r := E.apply_pow_nonneg hX hXe ((Nat.mul_le_mul_right e hrs).trans hℓ)
  have h0s := E.apply_pow_nonneg hX hXe hℓ
  calc E (X ^ r) = (E (X ^ r) ^ s) ^ ((s : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast h0r hs).symm
    _ ≤ (E (X ^ s) ^ r) ^ ((s : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg h0r _) h (by positivity)
    _ = E (X ^ s) ^ ((r : ℝ) / s) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h0s, div_eq_mul_inv]

/-- `Ẽ[Y]^(2t) ≤ Ẽ[Y^(2t)]` when `deg Y ≤ e` and `2 t e ≤ ℓ`.

Known; for `Ẽ[Y]^{2t} ≤ Ẽ[Y^{2t}]`, a case of [Las09, Theorem 2.6] (Jensen's inequality `L_y(f) ≥
f(L_y(X))` for an SOS-convex `f` of degree `2d` and `y` with `y₀ = 1` and `M_d(y) ⪰ 0`), for `f(y) =
y^{2t}` and the functional `q ↦ Ẽ q(Y)` on univariate polynomials of degree at most `2t`, which
needs `2t deg Y ≤ ℓ`. -/
theorem pow_apply_le {Y : MvPolynomial σ ℝ} {e t : ℕ} (hY : Y.totalDegree ≤ e)
    (hℓ : 2 * t * e ≤ ℓ) : E Y ^ (2 * t) ≤ E (Y ^ (2 * t)) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  -- `Ẽ[Y]² ≤ Ẽ[1] Ẽ[Y Y] = Ẽ[Y Y]` by Cauchy–Schwarz on `1 · Y`.
  have h2e : 2 * e ≤ 2 * t * e := Nat.mul_le_mul_right e (by omega)
  have h₁ : E Y ^ 2 ≤ E (Y * Y) := by
    have h := E.sq_apply_mul_le (f := 1) (g := Y) (by simp) (by omega)
    rwa [one_mul, one_mul, map_one, one_mul] at h
  -- `Ẽ[Y Y]^t ≤ Ẽ[(Y Y)^t]`, the case `r = 1` for the sum of squares `X = Y Y`.
  have h₂ := E.pow_apply_pow_le (IsSumSq.mul_self Y) (e := 2 * e)
    ((totalDegree_mul Y Y).trans (by omega)) (by rw [show t * (2 * e) = 2 * t * e by ring]; omega)
    (r := 1) (by omega)
  rw [pow_one, pow_one] at h₂
  calc E Y ^ (2 * t) = (E Y ^ 2) ^ t := pow_mul _ _ _
    _ ≤ E (Y * Y) ^ t := pow_le_pow_left₀ (sq_nonneg _) h₁ _
    _ ≤ E ((Y * Y) ^ t) := h₂
    _ = E (Y ^ (2 * t)) := by rw [← sq, ← pow_mul]

/-- `Ẽ[Y] ≤ Ẽ[Y^(2t)]^(1/(2t))` for `t ≠ 0`, when `deg Y ≤ e` and `2 t e ≤ ℓ`.

Known; for `Ẽ[Y]^{2t} ≤ Ẽ[Y^{2t}]`, a case of [Las09, Theorem 2.6] (Jensen's inequality `L_y(f) ≥
f(L_y(X))` for an SOS-convex `f` of degree `2d` and `y` with `y₀ = 1` and `M_d(y) ⪰ 0`), for `f(y) =
y^{2t}` and the functional `q ↦ Ẽ q(Y)` on univariate polynomials of degree at most `2t`, which
needs `2t deg Y ≤ ℓ`. -/
theorem apply_le_rpow {Y : MvPolynomial σ ℝ} {e t : ℕ} (hY : Y.totalDegree ≤ e)
    (hℓ : 2 * t * e ≤ ℓ) (ht : t ≠ 0) :
    E Y ≤ E (Y ^ (2 * t)) ^ (1 / (2 * t : ℝ)) := by
  have h := E.pow_apply_le hY hℓ
  have hn : 2 * t ≠ 0 := by omega
  have hc : (1 / (2 * t : ℝ)) = ((2 * t : ℕ) : ℝ)⁻¹ := by push_cast; rw [one_div]
  calc E Y ≤ |E Y| := le_abs_self _
    _ = (|E Y| ^ (2 * t)) ^ (((2 * t : ℕ) : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast (abs_nonneg _) hn).symm
    _ = (E Y ^ (2 * t)) ^ (((2 * t : ℕ) : ℝ)⁻¹) := by
        rw [pow_mul, sq_abs, ← pow_mul]
    _ ≤ E (Y ^ (2 * t)) ^ (((2 * t : ℕ) : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _) h (by positivity)
    _ = E (Y ^ (2 * t)) ^ (1 / (2 * t : ℝ)) := by rw [hc]

end PseudoExpectation

end SoS
