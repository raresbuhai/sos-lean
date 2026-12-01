module

public import SumOfSquares.Moments
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Sums of squares from positive semidefinite matrices

* `SoS.isSumSq_quad_form`: the quadratic form `xᵀ M x = ∑ᵢ ∑ⱼ Mᵢⱼ xᵢ xⱼ` of a positive
  semidefinite matrix `M` is a sum of squares, `∑ₖ λₖ (uₖᵀ x)²` for the eigenvalues `λₖ ≥ 0` and
  orthonormal eigenvectors `uₖ` of `M`.
* `SoS.exists_gram_of_nonneg`: a symmetric real kernel `K` with `∑ₐ ∑_b K a b xₐ x_b ≥ 0` for
  every real `x` has a Gram factorization `K a b = ∑ₖ B k a B k b`.
* `SoS.isSumSq_kernel`: so `∑ₐ ∑_b K a b uₐ u_b` is a sum of squares for polynomials `uₐ`, and so
  is `⟨u, u⟩ ⟨v, v⟩ - ⟨u, v⟩²` for its bilinear form (`SoS.isSumSq_kernel_mul_sub_sq`, by
  Lagrange's identity).
* **Moment functionals at polynomial coefficients.** For moments `M` with `E[p²] ≥ 0` for every
  real polynomial `p` of degree at most `t` (`SoS.momentExpect`), and `F` of degree at most `t` in
  `x` with coefficients in `ℝ[a]`, `E[F²]` is a sum of squares in `a`
  (`SoS.isSumSq_momentExpect_sq`), and so is `E[F²] E[G²] - E[F G]²`
  (`SoS.isSumSq_momentExpect_mul_sub_sq`): the kernel `E[x^β x^γ]` is nonnegative.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

variable {ι : Type*} [Fintype ι]

/-! ### Nonnegative kernels at polynomials -/

/-- **Gram factorization**: a symmetric real kernel with `∑ₐ ∑_b K a b xₐ x_b ≥ 0` for every
real `x` is `K a b = ∑ₖ B k a B k b`. -/
theorem exists_gram_of_nonneg {κ : Type*} [Fintype κ] {K : κ → κ → ℝ}
    (hK : ∀ a b, K a b = K b a) (hpos : ∀ x : κ → ℝ, 0 ≤ ∑ a, ∑ b, K a b * (x a * x b)) :
    ∃ B : κ → κ → ℝ, ∀ a b, K a b = ∑ k, B k a * B k b := by
  classical
  have hM : (Matrix.of K).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.IsHermitian.ext fun a b ↦ by simp [hK]) fun x ↦ ?_
    have e : dotProduct (star x) ((Matrix.of K).mulVec x) = ∑ a, ∑ b, K a b * (x a * x b) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, mul_sum]
      exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring
    rw [e]
    exact hpos x
  set U : Matrix κ κ ℝ := (hM.1.eigenvectorUnitary : Matrix κ κ ℝ)
  set l := hM.1.eigenvalues
  refine ⟨fun k a ↦ √(l k) * U a k, fun a b ↦ ?_⟩
  have hent : Matrix.of K a b = ∑ k, U a k * l k * U b k := by
    conv_lhs => rw [hM.1.spectral_theorem, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
    simp [U, l, Matrix.mul_diagonal, Matrix.star_apply]
  rw [Matrix.of_apply] at hent
  rw [hent]
  refine sum_congr rfl fun k _ ↦ ?_
  linear_combination (-(U a k * U b k)) * Real.mul_self_sqrt (hM.eigenvalues_nonneg k)

section Kernel

variable {κ σ : Type*} [Fintype κ]

/-- With a Gram factorization `K a b = ∑ₖ B k a B k b`, the bilinear form of `K` at polynomials
is `∑ₖ pₖ qₖ` for linear combinations `pₖ`, `qₖ`. -/
private theorem sum_kernel_eq {K B : κ → κ → ℝ} (hB : ∀ a b, K a b = ∑ k, B k a * B k b)
    (u v : κ → MvPolynomial σ ℝ) :
    ∑ a, ∑ b, C (K a b) * (u a * v b) =
      ∑ k, (∑ a, C (B k a) * u a) * ∑ b, C (B k b) * v b :=
  calc ∑ a, ∑ b, C (K a b) * (u a * v b)
      = ∑ a, ∑ b, ∑ k, C (B k a) * u a * (C (B k b) * v b) := by
        refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
        rw [hB, map_sum, sum_mul]
        exact sum_congr rfl fun k _ ↦ by rw [map_mul]; ring
    _ = ∑ a, ∑ k, ∑ b, C (B k a) * u a * (C (B k b) * v b) :=
        sum_congr rfl fun a _ ↦ sum_comm
    _ = ∑ k, ∑ a, ∑ b, C (B k a) * u a * (C (B k b) * v b) := sum_comm
    _ = _ := sum_congr rfl fun k _ ↦ by rw [sum_mul_sum]

/-- **A nonnegative kernel at polynomials is a sum of squares**: if a symmetric real kernel has
`∑ₐ ∑_b K a b xₐ x_b ≥ 0` for every real `x`, then `∑ₐ ∑_b K a b uₐ u_b` is a sum of squares for
polynomials `uₐ`. -/
theorem isSumSq_kernel {K : κ → κ → ℝ} (hK : ∀ a b, K a b = K b a)
    (hpos : ∀ x : κ → ℝ, 0 ≤ ∑ a, ∑ b, K a b * (x a * x b)) (u : κ → MvPolynomial σ ℝ) :
    IsSumSq (∑ a, ∑ b, C (K a b) * (u a * u b)) := by
  obtain ⟨B, hB⟩ := exists_gram_of_nonneg hK hpos
  rw [sum_kernel_eq hB]
  exact IsSumSq.sum_mul_self _ _

/-- **The Cauchy–Schwarz inequality for a nonnegative kernel at polynomials**: with
`⟨u, v⟩ = ∑ₐ ∑_b K a b uₐ v_b` for a kernel as in `SoS.isSumSq_kernel`,
`⟨u, u⟩ ⟨v, v⟩ - ⟨u, v⟩²` is a sum of squares. -/
theorem isSumSq_kernel_mul_sub_sq {K : κ → κ → ℝ} (hK : ∀ a b, K a b = K b a)
    (hpos : ∀ x : κ → ℝ, 0 ≤ ∑ a, ∑ b, K a b * (x a * x b)) (u v : κ → MvPolynomial σ ℝ) :
    IsSumSq ((∑ a, ∑ b, C (K a b) * (u a * u b)) * (∑ a, ∑ b, C (K a b) * (v a * v b)) -
      (∑ a, ∑ b, C (K a b) * (u a * v b)) ^ 2) := by
  obtain ⟨B, hB⟩ := exists_gram_of_nonneg hK hpos
  rw [sum_kernel_eq hB, sum_kernel_eq hB, sum_kernel_eq hB]
  simpa only [sq] using isSumSq_lagrange univ (fun k ↦ ∑ a, C (B k a) * u a)
    (fun k ↦ ∑ b, C (B k b) * v b)

end Kernel

/-- **A positive semidefinite quadratic form is a sum of squares**: `xᵀ M x` for a positive
semidefinite `M`. -/
theorem isSumSq_quad_form {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    IsSumSq (∑ i, ∑ j, C (M i j) * X i * X j : MvPolynomial ι ℝ) := by
  have hsymm : ∀ a b, M a b = M b a := fun a b ↦ by
    simpa using congrFun (congrFun hM.1.eq b) a
  have hpos : ∀ x : ι → ℝ, 0 ≤ ∑ a, ∑ b, M a b * (x a * x b) := fun x ↦ by
    have := hM.dotProduct_mulVec_nonneg x
    simp only [star_trivial, dotProduct, Matrix.mulVec, mul_sum] at this
    refine this.trans_eq (sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring)
  simpa only [mul_assoc] using isSumSq_kernel hsymm hpos X

/-! ### Moment functionals at polynomial coefficients -/

section MomentKernel

omit [Fintype ι]

variable {σ : Type*}

/-- `E[(∑ₐ uₐ fₐ)(∑_b v_b g_b)] = ∑ₐ ∑_b E[fₐ g_b] uₐ v_b` for real polynomials `fₐ`, `g_b` and
coefficients `uₐ`, `v_b`. -/
theorem momentExpect_sum_mul_sum {κ R : Type*} [Fintype κ] [CommRing R] [Algebra ℝ R]
    (M : (ι →₀ ℕ) → ℝ) (f g : κ → MvPolynomial ι ℝ) (u v : κ → R) :
    momentExpect M ((∑ a, C (u a) * (f a).map (algebraMap ℝ R)) *
      ∑ b, C (v b) * (g b).map (algebraMap ℝ R)) =
      ∑ a, ∑ b, algebraMap ℝ R (momentExpect M (f a * g b)) * (u a * v b) := by
  rw [sum_mul_sum, momentExpect_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [momentExpect_sum]
  refine sum_congr rfl fun b _ ↦ ?_
  have e : C (u a) * (f a).map (algebraMap ℝ R) * (C (v b) * (g b).map (algebraMap ℝ R)) =
      C (u a * v b) * (f a * g b).map (algebraMap ℝ R) := by
    simp only [map_mul]
    ring
  rw [e, momentExpect_C_mul, momentExpect_map, mul_comm]

variable {M : (ι →₀ ℕ) → ℝ} {t : ℕ}

/-- The kernel `E[x^β x^γ]` on monomials `β, γ ∈ S` of degree at most `t` is symmetric and
positive semidefinite, and `E[P Q] = ∑_{β, γ} E[x^β x^γ] P_β Q_γ` for `P`, `Q` supported in `S`. -/
private theorem exists_kernel
    (hpos : ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ t → 0 ≤ momentExpect M (p ^ 2))
    {S : Finset (ι →₀ ℕ)} (hS : ∀ β ∈ S, β.degree ≤ t) :
    ∃ K : S → S → ℝ, (∀ a b, K a b = K b a) ∧ (∀ x : S → ℝ, 0 ≤ ∑ a, ∑ b, K a b * (x a * x b)) ∧
      ∀ P Q : MvPolynomial ι (MvPolynomial σ ℝ), P.support ⊆ S → Q.support ⊆ S →
        momentExpect M (P * Q) = ∑ a, ∑ b, C (K a b) * (P.coeff a * Q.coeff b) := by
  refine ⟨fun a b ↦ momentExpect M (monomial (a : ι →₀ ℕ) (1 : ℝ) * monomial (b : ι →₀ ℕ) 1),
    fun a b ↦ by simp only [mul_comm], fun x ↦ ?_, fun P Q hP hQ ↦ ?_⟩
  · have e := momentExpect_sum_mul_sum M (fun β : S ↦ monomial (β : ι →₀ ℕ) (1 : ℝ))
      (fun β : S ↦ monomial (β : ι →₀ ℕ) (1 : ℝ)) x x
    simp only [Algebra.algebraMap_self, map_id, RingHom.id_apply] at e
    rw [← e, ← sq]
    exact hpos _ (totalDegree_sum_C_mul_monomial_le hS x)
  · conv_lhs => rw [eq_sum_C_coeff_mul_map_monomial (R := ℝ) hP,
      eq_sum_C_coeff_mul_map_monomial (R := ℝ) hQ]
    rw [momentExpect_sum_mul_sum, algebraMap_eq]

/-- **Positivity at polynomial coefficients**: for `F` of degree at most `t` in `x` with
coefficients that are polynomials in indeterminates `a`, `E[F²]` is a sum of squares in `a`. -/
theorem isSumSq_momentExpect_sq
    (hpos : ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ t → 0 ≤ momentExpect M (p ^ 2))
    {F : MvPolynomial ι (MvPolynomial σ ℝ)} (hF : F.totalDegree ≤ t) :
    IsSumSq (momentExpect M (F ^ 2)) := by
  obtain ⟨K, hK, hN, e⟩ := exists_kernel (σ := σ) hpos (S := F.support)
    fun _ hβ ↦ (le_totalDegree hβ).trans hF
  rw [sq, e F F subset_rfl subset_rfl]
  exact isSumSq_kernel hK hN _

/-- **The Cauchy–Schwarz inequality at polynomial coefficients**: for `F`, `G` of degree at most
`t` in `x` with coefficients that are polynomials in indeterminates `a`,
`E[F²] E[G²] - E[F G]²` is a sum of squares in `a`. -/
theorem isSumSq_momentExpect_mul_sub_sq
    (hpos : ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ t → 0 ≤ momentExpect M (p ^ 2))
    {F G : MvPolynomial ι (MvPolynomial σ ℝ)} (hF : F.totalDegree ≤ t) (hG : G.totalDegree ≤ t) :
    IsSumSq (momentExpect M (F ^ 2) * momentExpect M (G ^ 2) - momentExpect M (F * G) ^ 2) := by
  classical
  obtain ⟨K, hK, hN, e⟩ := exists_kernel (σ := σ) hpos (S := F.support ∪ G.support)
    fun _ hβ ↦ (mem_union.1 hβ).elim (fun h ↦ (le_totalDegree h).trans hF)
      fun h ↦ (le_totalDegree h).trans hG
  have hFS : F.support ⊆ F.support ∪ G.support := subset_union_left
  have hGS : G.support ⊆ F.support ∪ G.support := subset_union_right
  rw [sq F, sq G, e F F hFS hFS, e G G hGS hGS, e F G hFS hGS]
  exact isSumSq_kernel_mul_sub_sq hK hN _ _

end MomentKernel

end SoS
