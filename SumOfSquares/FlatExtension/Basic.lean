module

public import SumOfSquares.Facts
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Moment matrices of bounded degree: kernel and rank

Let `Ẽ` be a pseudo-expectation of degree `ℓ` on the polynomials in `x`, and `Pₛ` the polynomials of
degree at most `s` (`MvPolynomial.restrictTotalDegree`). The **moment matrix** `Mₛ` of `Ẽ` is the
form `(f, g) ↦ Ẽ (f g)` on `Pₛ`, with matrix `(Ẽ (x^α x^β))_{|α|, |β| ≤ s}` in the monomial basis.

* `SoS.PseudoExpectation.momentKernel E s`: the kernel of `Mₛ`, the `f ∈ Pₛ` with `Ẽ (f g) = 0` for
  every `g ∈ Pₛ`; for `2 s ≤ ℓ` these are the `f ∈ Pₛ` with `Ẽ (f²) = 0`
  (`SoS.PseudoExpectation.mem_momentKernel_iff`).
* `SoS.PseudoExpectation.momentRank E s`: the rank of `Mₛ`, the dimension of `Pₛ` modulo the
  kernel.
* For `s' ≤ s` and `2 s ≤ ℓ`, the inclusion `P_{s'} ⊆ Pₛ` induces an injective linear map of the
  quotients (`SoS.PseudoExpectation.quotMap`, `SoS.PseudoExpectation.quotMap_injective`), so the
  rank is monotone (`SoS.PseudoExpectation.momentRank_mono`); when the ranks are equal, the map is
  surjective: every `f ∈ Pₛ` is `f' + n` with `f' ∈ P_{s'}` and `n` in the kernel of `Mₛ`
  (`SoS.PseudoExpectation.quotMap_surjective`).
-/

@[expose] public section

namespace SoS.PseudoExpectation

open MvPolynomial Module

variable {σ : Type*} {ℓ : ℕ} (E : PseudoExpectation σ ℓ)

/-- The **kernel of the moment matrix** `Mₛ`: the polynomials `f` of degree at most `s` with
`Ẽ (f g) = 0` for every `g` of degree at most `s`. -/
def momentKernel (s : ℕ) : Submodule ℝ (restrictTotalDegree σ ℝ s) where
  carrier := {f | ∀ g : restrictTotalDegree σ ℝ s, E ((f : MvPolynomial σ ℝ) * g) = 0}
  add_mem' {f f'} hf hf' g := by
    rw [Submodule.coe_add, add_mul, map_add, hf g, hf' g, add_zero]
  zero_mem' g := by rw [ZeroMemClass.coe_zero, zero_mul, _root_.map_zero]
  smul_mem' c f hf g := by
    rw [Submodule.coe_smul, smul_mul_assoc, map_smul, hf g, smul_zero]

/-- The **rank of the moment matrix** `Mₛ = (Ẽ (x^α x^β))_{|α|, |β| ≤ s}`: the dimension of the
polynomials of degree at most `s` modulo the kernel of `Mₛ`. -/
noncomputable def momentRank (s : ℕ) : ℕ :=
  finrank ℝ (restrictTotalDegree σ ℝ s ⧸ E.momentKernel s)

variable {E}

theorem mem_momentKernel {s : ℕ} {f : restrictTotalDegree σ ℝ s} :
    f ∈ E.momentKernel s ↔ ∀ g : restrictTotalDegree σ ℝ s, E ((f : MvPolynomial σ ℝ) * g) = 0 :=
  Iff.rfl

theorem totalDegree_le_of_mem {s : ℕ} (f : restrictTotalDegree σ ℝ s) :
    (f : MvPolynomial σ ℝ).totalDegree ≤ s :=
  (mem_restrictTotalDegree _ _ _).1 f.property

/-- For `2 s ≤ ℓ`, the kernel of `Mₛ` is the set of `f ∈ Pₛ` with `Ẽ (f²) = 0`, by the
Cauchy–Schwarz inequality. -/
theorem mem_momentKernel_iff {s : ℕ} (hs : 2 * s ≤ ℓ) {f : restrictTotalDegree σ ℝ s} :
    f ∈ E.momentKernel s ↔ E ((f : MvPolynomial σ ℝ) * f) = 0 := by
  refine ⟨fun h ↦ h f, fun h g ↦ ?_⟩
  have hcs := E.sq_apply_mul_le (f := f) (g := g)
    (by have := totalDegree_le_of_mem f; omega) (by have := totalDegree_le_of_mem g; omega)
  rw [h, zero_mul] at hcs
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm hcs (sq_nonneg _))

/-- `P_{s'} ⊆ Pₛ` for `s' ≤ s`. -/
theorem restrictTotalDegree_mono {s' s : ℕ} (h : s' ≤ s) :
    restrictTotalDegree σ ℝ s' ≤ restrictTotalDegree σ ℝ s := fun _ hf ↦
  (mem_restrictTotalDegree _ _ _).2 (((mem_restrictTotalDegree _ _ _).1 hf).trans h)

/-- For `s' ≤ s` and `2 s ≤ ℓ`, a polynomial of degree at most `s'` is in the kernel of `M_{s'}`
if and only if it is in the kernel of `Mₛ`. -/
theorem comap_momentKernel {s' s : ℕ} (hs : 2 * s ≤ ℓ) (h : s' ≤ s) :
    (E.momentKernel s).comap (Submodule.inclusion (restrictTotalDegree_mono h)) =
      E.momentKernel s' := by
  ext f
  rw [Submodule.mem_comap, mem_momentKernel_iff hs, mem_momentKernel_iff (by omega)]
  rfl

/-- For `s' ≤ s` and `2 s ≤ ℓ`, the map of the quotients induced by `P_{s'} ⊆ Pₛ`. -/
noncomputable def quotMap {s' s : ℕ} (hs : 2 * s ≤ ℓ) (h : s' ≤ s) :
    (restrictTotalDegree σ ℝ s' ⧸ E.momentKernel s') →ₗ[ℝ]
      restrictTotalDegree σ ℝ s ⧸ E.momentKernel s :=
  (E.momentKernel s').mapQ (E.momentKernel s) (Submodule.inclusion (restrictTotalDegree_mono h))
    (comap_momentKernel hs h).ge

theorem quotMap_mk {s' s : ℕ} (hs : 2 * s ≤ ℓ) (h : s' ≤ s) (f : restrictTotalDegree σ ℝ s') :
    quotMap (E := E) hs h (Submodule.Quotient.mk (p := E.momentKernel s') f) =
      Submodule.Quotient.mk (p := E.momentKernel s)
        (Submodule.inclusion (restrictTotalDegree_mono h) f) :=
  rfl

theorem quotMap_injective {s' s : ℕ} (hs : 2 * s ≤ ℓ) (h : s' ≤ s) :
    Function.Injective (quotMap (E := E) hs h) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  induction x using Submodule.Quotient.induction_on with
  | H f =>
    rw [quotMap_mk, Submodule.Quotient.mk_eq_zero] at hx
    rw [Submodule.Quotient.mk_eq_zero, ← comap_momentKernel hs h]
    exact hx

variable [Finite σ]

/-- The rank of the moment matrix is monotone in the degree, for `2 s ≤ ℓ`. -/
theorem momentRank_mono {s' s : ℕ} (hs : 2 * s ≤ ℓ) (h : s' ≤ s) :
    E.momentRank s' ≤ E.momentRank s :=
  LinearMap.finrank_le_finrank_of_injective (quotMap_injective hs h)

/-- **Equal ranks**: if `rank M_{s'} = rank Mₛ`, the map of the quotients is surjective. -/
theorem quotMap_surjective {s' s : ℕ} (hs : 2 * s ≤ ℓ) (h : s' ≤ s)
    (hr : E.momentRank s' = E.momentRank s) : Function.Surjective (quotMap (E := E) hs h) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).1 (quotMap_injective hs h)

/-- If `rank M_{s'} = rank Mₛ`, every `f` of degree at most `s` is `f' + n` with `f'` of degree at
most `s'` and `n` in the kernel of `Mₛ`. -/
theorem exists_sub_mem_momentKernel {s' s : ℕ} (hs : 2 * s ≤ ℓ) (h : s' ≤ s)
    (hr : E.momentRank s' = E.momentRank s) (f : restrictTotalDegree σ ℝ s) :
    ∃ f' : restrictTotalDegree σ ℝ s',
      f - Submodule.inclusion (restrictTotalDegree_mono h) f' ∈ E.momentKernel s := by
  obtain ⟨x, hx⟩ := quotMap_surjective hs h hr (Submodule.Quotient.mk f)
  induction x using Submodule.Quotient.induction_on with
  | H f' =>
    refine ⟨f', ?_⟩
    rw [quotMap_mk, Submodule.Quotient.eq] at hx
    rw [← neg_mem_iff, neg_sub]
    exact hx

end SoS.PseudoExpectation
