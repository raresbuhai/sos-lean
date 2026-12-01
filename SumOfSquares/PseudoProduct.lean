module

public import SumOfSquares.Gram
public import SumOfSquares.PseudoExpectation

/-!
# Products of pseudo-expectations

Let `Ẽ` be a pseudo-expectation of degree `ℓ` in `x` (the indeterminates `σ`) and `Ẽ'` one of
degree `ℓ` in `y` (the indeterminates `τ`). Their **product** `Ẽ ⊗ Ẽ'`
(`SoS.PseudoExpectation.prod`), on the polynomials in `(x, y)` (the indeterminates `σ ⊕ τ`), is
the pseudo-expectation of degree `ℓ` with `(Ẽ ⊗ Ẽ') (f(x) g(y)) = Ẽ f · Ẽ' g`
(`SoS.PseudoExpectation.prod_apply_rename_mul`), so with marginals `Ẽ` and `Ẽ'`
(`SoS.PseudoExpectation.prod_apply_rename_inl`, `SoS.PseudoExpectation.prod_apply_rename_inr`).
If `Ẽ` satisfies a system `A` in `x` and `Ẽ'` a system `B` in `y`, the product satisfies `A ∪ B`
(`SoS.PseudoExpectation.Satisfies.prod`), on the terms with products of constraints of both.

**Proof.** A polynomial `F` in `(x, y)` is one in `x` whose coefficients `F_β` are polynomials in
`y` (`MvPolynomial.sumAlgEquiv`), and `(Ẽ ⊗ Ẽ') F = Ẽ' (∑_β Ẽ x^β · F_β)`. For polynomials `P` in
`x` and `Q` in `y`, `(Ẽ ⊗ Ẽ') (f² P Q) = Ẽ' (Q ∑_{β, γ} Ẽ (P x^β x^γ) f_β f_γ)`
(`SoS.momentExpect_map_mul`), and the inner sum is a sum of squares in `y` when `Ẽ (P g²) ≥ 0` for
every `g` of degree at most that of `f` in `x` (`SoS.isSumSq_momentExpect_sq`).

## References

* [B. Barak, J. A. Kelner, and D. Steurer, *Rounding sum-of-squares relaxations*][BKS14]
* [M. Bafna, J.-T. Hsieh, and P. K. Kothari, *Rounding large independent sets on expanders*][BHK25]
-/

@[expose] public section

namespace SoS

open MvPolynomial

variable {σ τ : Type*} {ℓ : ℕ}

/-- **Products of positive semidefinite functionals**: for functionals `Λ` on the polynomials in `x`
and `Λ'` on those in `y`, both positive semidefinite in degree `D`, the functional
`F ↦ Λ' (∑_β Λ x^β · F_β)` on the polynomials in `(x, y)` is nonnegative on the squares of degree
at most `D`. -/
theorem IsPosSemidef.apply_momentExpect_sumAlgEquiv_mul_self_nonneg
    {Λ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {Λ' : MvPolynomial τ ℝ →ₗ[ℝ] ℝ} {D : ℕ}
    (hΛ : IsPosSemidef Λ D) (hΛ' : IsPosSemidef Λ' D) {f : MvPolynomial (σ ⊕ τ) ℝ}
    (hf : 2 * f.totalDegree ≤ D) :
    0 ≤ Λ' (momentExpect (fun β ↦ Λ (monomial β 1)) (sumAlgEquiv ℝ σ τ (f * f))) := by
  have hpos : ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ f.totalDegree →
      0 ≤ momentExpect (fun β ↦ Λ (monomial β 1)) (p ^ 2) := fun p hp ↦ by
    rw [momentExpect_eq_riesz, riesz_moments, sq]
    exact hΛ p (by omega)
  rw [_root_.map_mul (sumAlgEquiv ℝ σ τ), ← sq]
  refine hΛ'.nonneg_of_isSumSq (isSumSq_momentExpect_sq hpos (totalDegree_sumAlgEquiv_le f))
    ((totalDegree_momentExpect_le fun α ↦ ?_).trans hf)
  rw [sq, two_mul]
  exact totalDegree_coeff_mul_le (totalDegree_coeff_sumAlgEquiv_le f)
    (totalDegree_coeff_sumAlgEquiv_le f) α

namespace PseudoExpectation

/-- `sumAlgEquiv` maps a polynomial in `x` to itself, with constant coefficients. -/
private theorem sumAlgEquiv_rename_inl (P : MvPolynomial σ ℝ) :
    sumAlgEquiv ℝ σ τ (rename Sum.inl P) = P.map (algebraMap ℝ (MvPolynomial τ ℝ)) :=
  DFunLike.congr_fun (sumAlgEquiv_comp_rename_inl ℝ σ τ) P

/-- `sumAlgEquiv` maps a polynomial in `y` to a constant. -/
private theorem sumAlgEquiv_rename_inr (Q : MvPolynomial τ ℝ) :
    sumAlgEquiv ℝ σ τ (rename Sum.inr Q) = C Q :=
  DFunLike.congr_fun (sumAlgEquiv_comp_rename_inr ℝ σ τ) Q

/-- The expectation from the moments of `Ẽ` is `Ẽ` on real polynomials, localized at `P`. -/
private theorem momentExpect_eq (E : PseudoExpectation σ ℓ) (P f : MvPolynomial σ ℝ) :
    momentExpect (fun β ↦ E (P * monomial β 1)) f = E (P * f) := by
  rw [momentExpect_eq_riesz]
  exact DFunLike.congr_fun (riesz_moments (E.toLinearMap ∘ₗ LinearMap.mulLeft ℝ P)) f

/-- **The product** `Ẽ ⊗ Ẽ'` of pseudo-expectations of degree `ℓ` in `x` and in `y`: the
pseudo-expectation of degree `ℓ` in `(x, y)` with `(Ẽ ⊗ Ẽ') (f(x) g(y)) = Ẽ f · Ẽ' g`. -/
noncomputable def prod (E : PseudoExpectation σ ℓ) (E' : PseudoExpectation τ ℓ) :
    PseudoExpectation (σ ⊕ τ) ℓ where
  toFun f :=
    E'.toLinearMap (momentExpect (fun β ↦ E.toLinearMap (monomial β 1)) (sumAlgEquiv ℝ σ τ f))
  map_add' f g := by rw [_root_.map_add, momentExpect_add, _root_.map_add]
  map_smul' c f := by
    rw [_root_.map_smul, momentExpect_smul, _root_.map_smul, RingHom.id_apply]
  map_one' := by
    change E'.toLinearMap (momentExpect _ (sumAlgEquiv ℝ σ τ 1)) = 1
    rw [_root_.map_one, momentExpect_one, monomial_zero', C_1, E.map_one', _root_.map_one,
      E'.map_one']
  isPosSemidef _ hf :=
    E.isPosSemidef.apply_momentExpect_sumAlgEquiv_mul_self_nonneg E'.isPosSemidef hf

variable {E : PseudoExpectation σ ℓ} {E' : PseudoExpectation τ ℓ}

/-- `(Ẽ ⊗ Ẽ') F = Ẽ' (∑_β Ẽ x^β · F_β)` for the coefficients `F_β ∈ ℝ[y]` of `F` as a polynomial in
`x`. -/
theorem prod_apply (f : MvPolynomial (σ ⊕ τ) ℝ) :
    E.prod E' f = E' (momentExpect (fun β ↦ E (monomial β 1)) (sumAlgEquiv ℝ σ τ f)) :=
  rfl

/-- `(Ẽ ⊗ Ẽ') (f P(x) Q(y)) = Ẽ' (Q E_P[f])`, where `E_P` has the moments `Ẽ (P x^β)`. -/
private theorem prod_apply_mul_rename_mul (f : MvPolynomial (σ ⊕ τ) ℝ) (P : MvPolynomial σ ℝ)
    (Q : MvPolynomial τ ℝ) :
    E.prod E' (f * rename Sum.inl P * rename Sum.inr Q) =
      E' (Q * momentExpect (fun β ↦ E (P * monomial β 1)) (sumAlgEquiv ℝ σ τ f)) := by
  rw [prod_apply, _root_.map_mul (sumAlgEquiv ℝ σ τ), _root_.map_mul (sumAlgEquiv ℝ σ τ),
    sumAlgEquiv_rename_inl, sumAlgEquiv_rename_inr,
    show sumAlgEquiv ℝ σ τ f * P.map (algebraMap ℝ (MvPolynomial τ ℝ)) * C Q =
      C Q * (P.map (algebraMap ℝ (MvPolynomial τ ℝ)) * sumAlgEquiv ℝ σ τ f) by ring,
    momentExpect_C_mul]
  exact congrArg (fun z ↦ E' (Q * z)) (momentExpect_map_mul E.toLinearMap P _)

/-- **The product on products**: `(Ẽ ⊗ Ẽ') (f(x) g(y)) = Ẽ f · Ẽ' g`. -/
theorem prod_apply_rename_mul (f : MvPolynomial σ ℝ) (g : MvPolynomial τ ℝ) :
    E.prod E' (rename Sum.inl f * rename Sum.inr g) = E f * E' g := by
  have h := prod_apply_mul_rename_mul (E := E) (E' := E') 1 f g
  rw [one_mul, _root_.map_one, momentExpect_one] at h
  rw [h, MvPolynomial.algebraMap_eq, monomial_zero', C_1, mul_one, mul_comm g, E'.map_C_mul]

/-- The marginal of `Ẽ ⊗ Ẽ'` on `x` is `Ẽ`. -/
theorem prod_apply_rename_inl (f : MvPolynomial σ ℝ) : E.prod E' (rename Sum.inl f) = E f := by
  simpa using prod_apply_rename_mul (E := E) (E' := E') f 1

/-- The marginal of `Ẽ ⊗ Ẽ'` on `y` is `Ẽ'`. -/
theorem prod_apply_rename_inr (g : MvPolynomial τ ℝ) : E.prod E' (rename Sum.inr g) = E' g := by
  simpa using prod_apply_rename_mul (E := E) (E' := E') 1 g

/-- **Positivity of the product on localized squares**: if `Ẽ (P g²) ≥ 0` for every `g` with
`2 deg g + dP ≤ ℓ`, and `Ẽ' (s Q) ≥ 0` for every sum of squares `s` with `deg s + dQ ≤ ℓ`, then
`(Ẽ ⊗ Ẽ') (f² P(x) Q(y)) ≥ 0` for `2 deg f + dP + dQ ≤ ℓ`. -/
private theorem prod_apply_mul_self_mul_nonneg {P : MvPolynomial σ ℝ} {Q : MvPolynomial τ ℝ}
    {dP dQ : ℕ} (hP : ∀ g, 2 * g.totalDegree + dP ≤ ℓ → 0 ≤ E (P * (g * g)))
    (hQ : ∀ s, IsSumSq s → s.totalDegree + dQ ≤ ℓ → 0 ≤ E' (s * Q))
    {f : MvPolynomial (σ ⊕ τ) ℝ} (hf : 2 * f.totalDegree + dP + dQ ≤ ℓ) :
    0 ≤ E.prod E' (f * f * rename Sum.inl P * rename Sum.inr Q) := by
  have hpos : ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ f.totalDegree →
      0 ≤ momentExpect (fun β ↦ E (P * monomial β 1)) (p ^ 2) := fun p hp ↦ by
    rw [momentExpect_eq, sq]
    exact hP p (by omega)
  rw [prod_apply_mul_rename_mul, _root_.map_mul (sumAlgEquiv ℝ σ τ), ← sq, mul_comm Q]
  refine hQ _ (isSumSq_momentExpect_sq hpos (totalDegree_sumAlgEquiv_le f)) ?_
  have : (momentExpect (fun β ↦ E (P * monomial β 1)) (sumAlgEquiv ℝ σ τ f ^ 2)).totalDegree ≤
      2 * f.totalDegree := totalDegree_momentExpect_le fun α ↦ by
    rw [sq, two_mul]
    exact totalDegree_coeff_mul_le (totalDegree_coeff_sumAlgEquiv_le f)
      (totalDegree_coeff_sumAlgEquiv_le f) α
  omega

/-- **Products**: if `Ẽ` satisfies a system `A` in `x` and `Ẽ'` a system `B` in `y`, then
`Ẽ ⊗ Ẽ'` satisfies `A ∪ B` in `(x, y)`.

Extends [BKS14, Lemma A.5] (two pseudo-distributions of level `ℓ` have a joint pseudo-expectation
of level `ℓ` with `Ẽ P(X) Q(Y) = Ẽ P(X) · Ẽ Q(Y)` for `P`, `Q` of degree at most `ℓ/2`, with no
constraints) and [BHK25, Fact 3.6] (stated without proof: the tensor powers of a pseudo-distribution
keep the SoS inequalities it satisfies): a proof that the product satisfies `𝒜 ∪ ℬ`, with products
of constraints of both. -/
theorem Satisfies.prod {A : System σ} {B : System τ} (hE : E.Satisfies A) (hE' : E'.Satisfies B) :
    (E.prod E').Satisfies
      (A.map (fun i ↦ X (Sum.inl i)) ∪ B.map (fun j ↦ X (Sum.inr j))) := by
  classical
  have hl : Function.Injective (rename (R := ℝ) (Sum.inl : σ → σ ⊕ τ)) :=
    rename_injective _ Sum.inl_injective
  have hr : Function.Injective (rename (R := ℝ) (Sum.inr : τ → σ ⊕ τ)) :=
    rename_injective _ Sum.inr_injective
  have el : (aeval fun i ↦ X (Sum.inl i) : MvPolynomial σ ℝ →ₐ[ℝ] MvPolynomial (σ ⊕ τ) ℝ) =
      rename Sum.inl := algHom_ext fun i ↦ by simp
  have er : (aeval fun j ↦ X (Sum.inr j) : MvPolynomial τ ℝ →ₐ[ℝ] MvPolynomial (σ ⊕ τ) ℝ) =
      rename Sum.inr := algHom_ext fun j ↦ by simp
  have hA : (A.map fun i ↦ X (Sum.inl i) : System (σ ⊕ τ)).ineq = rename Sum.inl '' A.ineq := by
    rw [System.ineq_map, el]
  have hB : (B.map fun j ↦ X (Sum.inr j) : System (σ ⊕ τ)).ineq = rename Sum.inr '' B.ineq := by
    rw [System.ineq_map, er]
  refine ⟨fun S hS s hs hd ↦ ?_, fun h hh r hd ↦ ?_⟩
  · -- Split `S` into the constraints of `A` and those of `B`.
    rw [System.ineq_union, hA, hB] at hS
    obtain ⟨T₁, hT₁, hS₁⟩ := Finset.subset_set_image_iff.1
      (show ((S.filter (· ∈ rename Sum.inl '' A.ineq) : Finset _) : Set (MvPolynomial (σ ⊕ τ) ℝ))
        ⊆ rename Sum.inl '' A.ineq from fun p hp ↦ (Finset.mem_filter.1 hp).2)
    obtain ⟨T₂, hT₂, hS₂⟩ := Finset.subset_set_image_iff.1
      (show ((S.filter (· ∉ rename Sum.inl '' A.ineq) : Finset _) : Set (MvPolynomial (σ ⊕ τ) ℝ))
        ⊆ rename Sum.inr '' B.ineq from fun p hp ↦ by
        obtain ⟨hpS, hpA⟩ := Finset.mem_filter.1 hp
        exact (hS hpS).resolve_left hpA)
    have hprod : ∏ p ∈ S, p = rename Sum.inl (∏ p ∈ T₁, p) * rename Sum.inr (∏ p ∈ T₂, p) := by
      rw [← Finset.prod_filter_mul_prod_filter_not S (· ∈ rename Sum.inl '' A.ineq), ← hS₁, ← hS₂,
        Finset.prod_image hl.injOn, Finset.prod_image hr.injOn, map_prod, map_prod]
    have hsum : ∑ p ∈ S, p.totalDegree =
        ∑ p ∈ T₁, p.totalDegree + ∑ p ∈ T₂, p.totalDegree := by
      rw [← Finset.sum_filter_add_sum_filter_not S (· ∈ rename Sum.inl '' A.ineq), ← hS₁, ← hS₂,
        Finset.sum_image hl.injOn, Finset.sum_image hr.injOn]
      simp only [totalDegree_rename_of_injective Sum.inl_injective,
        totalDegree_rename_of_injective Sum.inr_injective]
    obtain ⟨L, rfl, hL⟩ := IsSumSq.exists_list_of_totalDegree_le hs le_rfl
    rw [hprod, ← List.sum_map_mul_right, map_list_sum, List.map_map]
    refine List.sum_nonneg fun z hz ↦ ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hz
    simp only [Function.comp_apply]
    rw [← mul_assoc]
    refine prod_apply_mul_self_mul_nonneg (dP := ∑ p ∈ T₁, p.totalDegree)
      (dQ := ∑ p ∈ T₂, p.totalDegree) (fun g hg ↦ ?_) (fun s' hs' hd' ↦ hE'.1 T₂ hT₂ s' hs' hd')
      (by have := hL q hq; omega)
    rw [mul_comm]
    exact hE.1 T₁ hT₁ _ (IsSumSq.mul_self g) (by have := totalDegree_mul g g; omega)
  · rw [System.eq_union] at hh
    rcases hh with hh | hh
    · rw [System.eq_map, el] at hh
      obtain ⟨h', hh', rfl⟩ := hh
      rw [totalDegree_rename_of_injective Sum.inl_injective] at hd
      have e := prod_apply_mul_rename_mul (E := E) (E' := E') r h' 1
      rw [_root_.map_one, mul_one, one_mul] at e
      have h0 : momentExpect (fun β ↦ E (h' * monomial β 1)) (sumAlgEquiv ℝ σ τ r) = 0 := by
        refine Finset.sum_eq_zero fun β hβ ↦ ?_
        have h1 : β.degree ≤ (sumAlgEquiv ℝ σ τ r).totalDegree := le_totalDegree hβ
        have h2 := totalDegree_sumAlgEquiv_le r
        have hβd : (monomial β (1 : ℝ)).totalDegree + h'.totalDegree ≤ ℓ := by
          rw [totalDegree_monomial_one]
          omega
        change E (h' * monomial β 1) • _ = 0
        rw [mul_comm h', hE.2 h' hh' _ hβd, zero_smul]
      rw [e, h0, _root_.map_zero]
    · rw [System.eq_map, er] at hh
      obtain ⟨h', hh', rfl⟩ := hh
      rw [totalDegree_rename_of_injective Sum.inr_injective] at hd
      have e := prod_apply_mul_rename_mul (E := E) (E' := E') r 1 h'
      rw [_root_.map_one, mul_one, mul_comm h'] at e
      rw [e]
      refine hE'.2 h' hh' _ ?_
      have := totalDegree_momentExpect_le (M := fun β ↦ E (1 * monomial β 1))
        (totalDegree_coeff_sumAlgEquiv_le r)
      omega

end PseudoExpectation

end SoS
