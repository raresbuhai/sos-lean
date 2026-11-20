module

public import SumOfSquares.Proof
public import SumOfSquares.PseudoExpectation

/-!
# Soundness

A pseudo-expectation of degree `ℓ` that satisfies a system respects every proof from it of degree
at most `ℓ`; one that satisfies the system up to `η` respects it up to `η` times the size of the
proof.

* `SoS.Derives.apply_nonneg`: if `Ẽ` satisfies `A` and `A` proves `g ≥ 0` in degree `k ≤ ℓ`, then
  `Ẽ g ≥ 0`.
* `SoS.Derives.neg_le_apply`: if `Ẽ` satisfies `A` up to `η` and `A` proves `g ≥ 0` in degree
  `k ≤ ℓ` with size `Z`, then `Ẽ g ≥ -η Z`.
* `SoS.DerivesEq.apply_eq_zero`, `SoS.DerivesEq.abs_apply_le`: the same for derived equalities,
  `Ẽ b = 0` and `|Ẽ b| ≤ η Z`.
* `SoS.Derives.eval_nonneg`, `SoS.DerivesEq.eval_eq_zero`: soundness at a real point `y` where the
  constraints hold, `g(y) ≥ 0` and `b(y) = 0`, from the evaluation at `y`
  (`SoS.PseudoExpectation.ofPoint`).

Equality constraints are satisfied as equalities, `Ẽ (r h) = 0` for every `r` with
`deg r + deg h ≤ ℓ`, so there is no condition on the parity of their degrees.
-/

@[expose] public section

namespace SoS

open MvPolynomial

variable {σ : Type*} {A : System σ} {ℓ k q : ℕ} {Z η : ℝ} {E : PseudoExpectation σ ℓ}

private theorem list_neg_sum_le {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ x ∈ l, -f x ≤ g x) : -(l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h x List.mem_cons_self
    have := ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    linarith

private theorem list_abs_sum_le {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ x ∈ l, |f x| ≤ g x) : |(l.map f).sum| ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add (h x List.mem_cons_self)
      (ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)))

namespace IdealCertificate

theorem apply_value (hE : E.Satisfies A) (c : IdealCertificate A) (hc : c.DegreeLE k)
    (hk : k ≤ ℓ) : E c.value = 0 := by
  rw [value, map_list_sum E, List.map_map]
  refine List.sum_eq_zero fun x hx ↦ ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  exact hE.2 t.1 (c.mem_eq t ht) t.2 ((hc t ht).trans hk)

theorem abs_apply_value_le (hη : 0 ≤ η) (hE : E.ApproxSatisfies A η) (c : IdealCertificate A)
    (hc : c.DegreeLE k) (hk : k ≤ ℓ) : |E c.value| ≤ η * c.size := by
  rw [value, size, map_list_sum E, List.map_map, ← List.sum_map_mul_left]
  refine list_abs_sum_le _ _ _ fun t ht ↦ ?_
  refine (hE.2 t.1 (c.mem_eq t ht) t.2 ((hc t ht).trans hk)).trans ?_
  rw [mul_assoc]
  gcongr <;> exact coeffNorm_le_coeffNorm1 _

end IdealCertificate

namespace Certificate

theorem apply_posValue_nonneg (hE : E.Satisfies A) (c : Certificate A) (hc : c.DegreeLE k)
    (hk : k ≤ ℓ) : 0 ≤ E c.posValue := by
  rw [posValue, map_list_sum E, List.map_map]
  refine List.sum_nonneg fun x hx ↦ ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  exact hE.1 t.1 (c.subset_ineq t ht) t.2 (c.isSumSq_pos t ht) ((hc.1 t ht).trans hk)

theorem apply_value_nonneg (hE : E.Satisfies A) (c : Certificate A) (hc : c.DegreeLE k)
    (hk : k ≤ ℓ) : 0 ≤ E c.value := by
  rw [value, map_add, c.ideal.apply_value hE hc.2 hk, add_zero]
  exact c.apply_posValue_nonneg hE hc hk

theorem neg_le_apply_posValue (hη : 0 ≤ η) (hE : E.ApproxSatisfies A η) (c : Certificate A)
    (hc : c.DegreeLE k) (hk : k ≤ ℓ) : -(η * c.posSize) ≤ E c.posValue := by
  rw [posValue, posSize, map_list_sum E, List.map_map, ← List.sum_map_mul_left]
  refine list_neg_sum_le _ _ _ fun t ht ↦ ?_
  have h := hE.1 t.1 (c.subset_ineq t ht) t.2 (c.isSumSq_pos t ht) ((hc.1 t ht).trans hk)
  refine le_trans ?_ h
  rw [neg_le_neg_iff, mul_assoc]
  gcongr with p
  · exact coeffNorm_le_coeffNorm1 _
  · exact coeffNorm_le_coeffNorm1 _

theorem neg_le_apply_value (hη : 0 ≤ η) (hE : E.ApproxSatisfies A η) (c : Certificate A)
    (hc : c.DegreeLE k) (hk : k ≤ ℓ) : -(η * c.size) ≤ E c.value := by
  rw [value, map_add, size, mul_add, neg_add]
  exact add_le_add (c.neg_le_apply_posValue hη hE hc hk)
    (neg_le_of_abs_le (c.ideal.abs_apply_value_le hη hE hc.2 hk))

end Certificate

variable {g b : MvPolynomial σ ℝ}

/-- **Soundness**: if `Ẽ` satisfies `A` and `A` proves `g ≥ 0` in degree `k ≤ ℓ`, then
`Ẽ g ≥ 0`. -/
theorem Derives.apply_nonneg (hE : E.Satisfies A) (hk : k ≤ ℓ) (h : Derives A k q Z g) :
    0 ≤ E g := by
  obtain ⟨c, rfl, hc, -, -⟩ := h
  exact c.apply_value_nonneg hE hc hk

/-- **Approximate soundness**: if `Ẽ` satisfies `A` up to `η ≥ 0` and `A` proves `g ≥ 0` in
degree `k ≤ ℓ` with size `Z`, then `Ẽ g ≥ -η Z`. -/
theorem Derives.neg_le_apply (hη : 0 ≤ η) (hE : E.ApproxSatisfies A η) (hk : k ≤ ℓ)
    (h : Derives A k q Z g) : -(η * Z) ≤ E g := by
  obtain ⟨c, rfl, hc, -, hZ⟩ := h
  exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_left hZ hη)) (c.neg_le_apply_value hη hE hc hk)

/-- **Soundness for derived equalities**: `Ẽ b = 0`. -/
theorem DerivesEq.apply_eq_zero (hE : E.Satisfies A) (hk : k ≤ ℓ) (h : DerivesEq A k Z b) :
    E b = 0 := by
  obtain ⟨c, rfl, hc, -⟩ := h
  exact c.apply_value hE hc hk

/-- **Approximate soundness for derived equalities**: `|Ẽ b| ≤ η Z`. -/
theorem DerivesEq.abs_apply_le (hη : 0 ≤ η) (hE : E.ApproxSatisfies A η) (hk : k ≤ ℓ)
    (h : DerivesEq A k Z b) : |E b| ≤ η * Z := by
  obtain ⟨c, rfl, hc, hZ⟩ := h
  exact (c.abs_apply_value_le hη hE hc hk).trans (mul_le_mul_of_nonneg_left hZ hη)

/-- **Soundness at a point**: if the constraints of `A` hold at a real point `y` and `A` proves
`g ≥ 0`, then `g(y) ≥ 0`. -/
theorem Derives.eval_nonneg {y : σ → ℝ} (hy : ∀ p ∈ A.ineq, 0 ≤ eval y p)
    (hyH : ∀ h ∈ A.eq, eval y h = 0) (h : Derives A k q Z g) : 0 ≤ eval y g := by
  simpa using h.apply_nonneg (PseudoExpectation.satisfies_ofPoint (ℓ := k) hy hyH) le_rfl

/-- **Soundness at a point for derived equalities**: if the equality constraints of `A` hold at a
real point `y` and `A` proves `b = 0`, then `b(y) = 0`. -/
theorem DerivesEq.eval_eq_zero {y : σ → ℝ} (hyH : ∀ h ∈ A.eq, eval y h = 0)
    (h : DerivesEq A k Z b) : eval y b = 0 := by
  obtain ⟨c, rfl, -, -⟩ := h
  rw [IdealCertificate.value, map_list_sum, List.map_map]
  refine List.sum_eq_zero fun x hx ↦ ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  simp [hyH t.1 (c.mem_eq t ht)]

end SoS
