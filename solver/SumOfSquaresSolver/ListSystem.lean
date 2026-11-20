module

public import SumOfSquares.PseudoExpectation

/-!
# Lists of constraints

The sum-of-squares algorithm reads its inequalities as a list `f₀, …, fₘ₋₁`, and works with
products over sets of indices. This file gives that form and its approximate satisfaction, and
relates it to the systems of the rest of the library. (The equalities are a list too, but enter
only one at a time, through the equality part of `SoS.PseudoExpectation.ApproxSatisfies`.)

* `SoS.Solver.ListSystem σ`: a list of polynomials; `A.prod S` and `A.degree S` are the product and
  the sum of the degrees of the polynomials with indices in `S`.
* `SoS.Solver.ApproxSatisfiesList E A η`:
  `Ẽ (h ∏_{i ∈ S} fᵢ) ≥ -η ‖h‖₂ ∏_{i ∈ S} ‖fᵢ‖₂` for every set `S` of indices and sum of squares
  `h` with `deg h + ∑_{i ∈ S} deg fᵢ ≤ ℓ`.
* `SoS.Solver.ListSystem.toSystem A H`: the system of the inequalities `A` and the equalities `H`;
  `SoS.Solver.ApproxSatisfiesList.approxSatisfies`: approximate satisfaction of the list
  of inequalities, with that of the equalities, gives approximate satisfaction of the system, and
  conversely when no inequality is repeated
  (`SoS.Solver.ApproxSatisfiesList.of_approxSatisfies`).
-/

@[expose] public section

namespace SoS.Solver

open MvPolynomial

variable {σ : Type*}

/-- A list of polynomial constraints: the inequalities `f ≥ 0`, or the equalities `h = 0`, for the
polynomials in the list. -/
abbrev ListSystem (σ : Type*) := List (MvPolynomial σ ℝ)

namespace ListSystem

variable (A : ListSystem σ)

/-- The product `∏ i ∈ S, fᵢ` of the constraints in `S`. -/
noncomputable def prod (S : Finset (Fin A.length)) : MvPolynomial σ ℝ :=
  ∏ i ∈ S, A.get i

/-- The sum `∑ i ∈ S, deg fᵢ` of the degrees of the constraints in `S`. -/
def degree (S : Finset (Fin A.length)) : ℕ :=
  ∑ i ∈ S, (A.get i).totalDegree

@[simp] theorem prod_empty : A.prod ∅ = 1 := Finset.prod_empty

@[simp] theorem degree_empty : A.degree ∅ = 0 := Finset.sum_empty

theorem totalDegree_prod_le (S : Finset (Fin A.length)) : (A.prod S).totalDegree ≤ A.degree S :=
  totalDegree_finsetProd _ _

/-- The system of the inequalities `f ≥ 0`, `f ∈ A`, and the equalities `h = 0`, `h ∈ H`. -/
def toSystem (H : ListSystem σ) : System σ := ⟨{f | f ∈ A}, {h | h ∈ H}⟩

@[simp] theorem ineq_toSystem (H : ListSystem σ) : (A.toSystem H).ineq = {f | f ∈ A} := rfl

@[simp] theorem eq_toSystem (H : ListSystem σ) : (A.toSystem H).eq = {h | h ∈ H} := rfl

end ListSystem


variable {ℓ : ℕ}

/-- `Ẽ` satisfies the list of constraints `A` up to `η`, measured against the coefficient norms:
`Ẽ (h ∏_{i ∈ S} fᵢ) ≥ -η ‖h‖₂ ∏_{i ∈ S} ‖fᵢ‖₂` for every set `S` of indices and sum of squares `h`
with `deg h + ∑_{i ∈ S} deg fᵢ ≤ ℓ`. -/
def ApproxSatisfiesList (E : PseudoExpectation σ ℓ) (A : ListSystem σ) (η : ℝ) : Prop :=
  ∀ (S : Finset (Fin A.length)) (h : MvPolynomial σ ℝ), IsSumSq h →
    h.totalDegree + A.degree S ≤ ℓ →
      -(η * coeffNorm h * ∏ i ∈ S, coeffNorm (A.get i)) ≤ E (h * A.prod S)

/-- Approximate satisfaction of a list of inequalities, with that of the equalities `H`, gives
approximate satisfaction of the system: a finite set of the inequalities is the set of the
inequalities with some set of indices, one index for each. -/
theorem ApproxSatisfiesList.approxSatisfies {E : PseudoExpectation σ ℓ} {A H : ListSystem σ}
    {η : ℝ} (hE : ApproxSatisfiesList E A η)
    (hH : ∀ h ∈ H, ∀ r : MvPolynomial σ ℝ, r.totalDegree + h.totalDegree ≤ ℓ →
      |E (r * h)| ≤ η * coeffNorm r * coeffNorm h) :
    E.ApproxSatisfies (A.toSystem H) η := by
  classical
  refine ⟨fun S hS s hs hd ↦ ?_, hH⟩
  have hmem : ∀ p ∈ S, ∃ i : Fin A.length, A.get i = p := fun p hp ↦
    List.mem_iff_get.1 (hS (Finset.mem_coe.2 hp))
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simpa [ListSystem.prod] using hE ∅ s hs (by simpa [ListSystem.degree] using hd)
  have : Nonempty (Fin A.length) := ⟨(hmem p₀ hp₀).choose⟩
  choose! idx hidx using hmem
  have hinj : Set.InjOn idx S := fun p hp p' hp' h ↦ by rw [← hidx p hp, ← hidx p' hp', h]
  have hp₁ : ∏ i ∈ S.image idx, A.get i = ∏ p ∈ S, p := by
    rw [Finset.prod_image hinj]
    exact Finset.prod_congr rfl fun p hp ↦ by rw [hidx p hp]
  have hp₂ : ∏ i ∈ S.image idx, coeffNorm (A.get i) = ∏ p ∈ S, coeffNorm p := by
    rw [Finset.prod_image hinj]
    exact Finset.prod_congr rfl fun p hp ↦ by rw [hidx p hp]
  have hsum : A.degree (S.image idx) = ∑ p ∈ S, p.totalDegree := by
    rw [ListSystem.degree, Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [hidx p hp]
  have h := hE (S.image idx) s hs (by rw [hsum]; exact hd)
  rwa [ListSystem.prod, hp₁, hp₂] at h

/-- Approximate satisfaction of the system gives approximate satisfaction of its list of
inequalities, when none is repeated: a set of indices is then a set of inequalities. -/
theorem ApproxSatisfiesList.of_approxSatisfies {E : PseudoExpectation σ ℓ} {A H : ListSystem σ}
    {η : ℝ} (hA : A.Nodup) (hE : E.ApproxSatisfies (A.toSystem H) η) :
    ApproxSatisfiesList E A η := by
  classical
  intro T s hs hd
  have hinj : Set.InjOn A.get T := fun i _ j _ h ↦ (List.Nodup.get_inj_iff hA).1 h
  have h := hE.1 (T.image A.get) (by
    intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
    exact List.get_mem A i) s hs (by rwa [Finset.sum_image hinj])
  rwa [Finset.prod_image hinj, Finset.prod_image hinj] at h


end SoS.Solver
