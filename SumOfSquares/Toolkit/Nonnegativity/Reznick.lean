module

public import SumOfSquares.Toolkit.Nonnegativity.Reznick.Positivity
public import SumOfSquares.Toolkit.Nonnegativity.Reznick.Moment

/-!
# Reznick's uniform denominators

Let `p` be a form of degree `d` in `n = |ι| ≥ 1` variables with `0 < λ ≤ p ≤ Λ` on the unit
sphere.

* **Reznick's theorem** (`SoS.Derives.reznick`): if `r ≥ n d (d - 1) Λ/(4 log 2 · λ) - (n + d)/2`,
  then `(∑ᵢ xᵢ²)^r p` is a sum of squares, so it is `≥ 0` from no hypotheses, in degree `2r + d`
  and size `n^r ‖p‖₁`.
* **With the coefficient norm** (`SoS.Derives.reznick_of_coeffNorm1`): the same if
  `r ≥ d (d - 1) ‖p‖₁/(4 log 2 · λ) - (n + d)/2`, with no upper bound `Λ`.

**Proof.** Reznick's inverse form `F = ∑_{ℓ ≤ d/2} (-1)^ℓ |x|^{2ℓ} Δ^ℓ p / (4^ℓ ℓ! (n/2 + r + d -
1)_ℓ)` (`SoS.Reznick.invForm`) has `E_g[F(g) ⟨g, x⟩^{2r + d}] = (2r + d)!/(2^r r!) |x|^{2r} p(x)`
for a standard Gaussian `g` (`SoS.Reznick.expect_invForm`, by Hobson's formula), and `F ≥ 0`
everywhere under either condition (`SoS.Reznick.eval_invForm_nonneg`, by Kellogg's inequality, and
`SoS.Reznick.eval_invForm_nonneg_of_coeffNorm1`). For `F ≥ 0` and `d` even,
`E_g[F(g) ⟨g, x⟩^{2r + d}]` is a sum of squares in `x` (`SoS.Reznick.isSumSq_expect_mul_sq`: a
positive semidefinite moment matrix). For odd `d`, `p(-u) = -p(u)` contradicts `p ≥ λ > 0`.

## References

* [B. Reznick, *Uniform denominators in Hilbert's seventeenth problem*][Rez95]
* [B. Reznick, *On the absence of uniform denominators in Hilbert's 17th problem*][Rez05]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

namespace Reznick

open scoped Nat

variable {ι : Type*} [Fintype ι]

/-- A form with `p ≥ λ > 0` on the unit sphere has even degree, since `p(-u) = (-1)^d p(u)`. -/
private theorem even_of_le_eval [Nonempty ι] {p : MvPolynomial ι ℝ} {d : ℕ}
    (hp : p.IsHomogeneous d) {lam : ℝ} (hlam : 0 < lam)
    (hlo : ∀ u : ι → ℝ, ∑ i, u i ^ 2 = 1 → lam ≤ eval u p) : Even d := by
  obtain ⟨u, hu⟩ := exists_sum_sq_eq_one (ι := ι)
  by_contra h
  have h1 := hlo u hu
  have h2 := hlo ((-1 : ℝ) • u) (by simpa using hu)
  rw [hp.eval_smul, (Nat.not_even_iff_odd.1 h).neg_one_pow] at h2
  linarith

/-- If Reznick's inverse form of a form `p` of even degree `d` is `≥ 0` everywhere, then
`(∑ᵢ xᵢ²)^r p` is a sum of squares, so it is `≥ 0` in degree `2r + d` and size `n^r ‖p‖₁`. -/
private theorem derives_of_eval_invForm_nonneg {p : MvPolynomial ι ℝ} {d : ℕ}
    (hp : p.IsHomogeneous d) (hd : Even d) {r : ℕ} (hF : ∀ y, 0 ≤ eval y (invForm p d r)) :
    Derives (∅ : System ι) (2 * r + d) 0 ((Fintype.card ι : ℝ) ^ r * coeffNorm1 p)
      ((∑ i, X i ^ 2) ^ r * p) := by
  obtain ⟨m, rfl⟩ := hd
  have hS := isSumSq_expect_mul_sq (σ := ι) hF (pairing ^ (r + m))
  rw [← pow_mul, show (r + m) * 2 = 2 * r + (m + m) by ring, expect_invForm hp r] at hS
  have hC : 0 < ((2 * r + (m + m))! : ℝ) / (2 ^ r * r !) := by positivity
  have hsos : IsSumSq ((∑ i, X i ^ 2) ^ r * p) := by
    have := IsSumSq.smul (Real.isSquare_iff.2 (inv_nonneg.2 hC.le)).isSumSq hS
    rwa [smul_smul, inv_mul_cancel₀ hC.ne', one_smul] at this
  exact Derives.of_isSumSq _ hsos ((isHomogeneous_sum_X_sq.pow r).mul hp).totalDegree_le
    (coeffNorm1_mul_le_of_le (coeffNorm1_pow_le_of_le coeffNorm1_sum_X_sq.le r) le_rfl)

end Reznick

namespace Derives

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Reznick's uniform denominators**: let `p` be a form of degree `d` with `0 < λ ≤ p ≤ Λ` on
the unit sphere. If `r ≥ n d (d - 1) Λ/(4 log 2 · λ) - (n + d)/2`, `n = |ι|`, then
`(∑ᵢ xᵢ²)^r p` is a sum of squares, so it is `≥ 0` from no hypotheses, in degree `2r + d` and size
`n^r ‖p‖₁`.

Known; for the condition with `n Λ`, SoS proof in [Rez95, Theorem 3.12] (there even a sum of even
powers of linear forms; the bound is restated in [Rez05, §2]). -/
theorem reznick {p : MvPolynomial ι ℝ} {d : ℕ} (hp : p.IsHomogeneous d) {lam Lam : ℝ}
    (hlam : 0 < lam) (hlo : ∀ u : ι → ℝ, ∑ i, u i ^ 2 = 1 → lam ≤ eval u p)
    (hhi : ∀ u : ι → ℝ, ∑ i, u i ^ 2 = 1 → eval u p ≤ Lam) {r : ℕ}
    (hr : (Fintype.card ι : ℝ) * ((d * (d - 1) : ℕ) : ℝ) * Lam ≤
      2 * Real.log 2 * lam * (Fintype.card ι + 2 * r + d)) :
    Derives (∅ : System ι) (2 * r + d) 0 ((Fintype.card ι : ℝ) ^ r * coeffNorm1 p)
      ((∑ i, X i ^ 2) ^ r * p) :=
  Reznick.derives_of_eval_invForm_nonneg hp (Reznick.even_of_le_eval hp hlam hlo)
    (Reznick.eval_invForm_nonneg hp hlam hlo hhi hr)

/-- **Reznick's uniform denominators with the coefficient norm**: let `p` be a form of degree `d`
with `p ≥ λ > 0` on the unit sphere. If `r ≥ d (d - 1) ‖p‖₁/(4 log 2 · λ) - (n + d)/2`,
`n = |ι|`, then `(∑ᵢ xᵢ²)^r p` is a sum of squares, so it is `≥ 0` from no hypotheses, in degree
`2r + d` and size `n^r ‖p‖₁`.

No SoS source found; for the condition with `‖p‖₁`, which is incomparable with that of [Rez95,
Theorem 3.12], a variant of its proof. -/
theorem reznick_of_coeffNorm1 {p : MvPolynomial ι ℝ} {d : ℕ} (hp : p.IsHomogeneous d) {lam : ℝ}
    (hlam : 0 < lam) (hlo : ∀ u : ι → ℝ, ∑ i, u i ^ 2 = 1 → lam ≤ eval u p) {r : ℕ}
    (hr : ((d * (d - 1) : ℕ) : ℝ) * coeffNorm1 p ≤
      2 * Real.log 2 * lam * (Fintype.card ι + 2 * r + d)) :
    Derives (∅ : System ι) (2 * r + d) 0 ((Fintype.card ι : ℝ) ^ r * coeffNorm1 p)
      ((∑ i, X i ^ 2) ^ r * p) :=
  Reznick.derives_of_eval_invForm_nonneg hp (Reznick.even_of_le_eval hp hlam hlo)
    (Reznick.eval_invForm_nonneg_of_coeffNorm1 hp hlam hlo hr)

end Derives

end SoS
