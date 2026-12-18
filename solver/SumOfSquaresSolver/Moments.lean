module

public import SumOfSquares.PseudoBounds
public import SumOfSquaresSolver.ListSystem
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Moments

The moment formulation of approximate satisfaction, which the sum-of-squares algorithm
(`SumOfSquaresSolver/Spec.lean`) optimizes over. It builds on the core's moments
(`SumOfSquares/Moments.lean`): the Riesz functional `SoS.riesz y` of a moment sequence `y`,
positive semidefinite functionals (`SoS.IsPosSemidef`), and the pseudo-expectation with given
moments (`SoS.PseudoExpectation.ofMoments`).

* **Margins.** `SoS.Solver.MinEigGE Λ D κ` says the moment matrix has smallest eigenvalue at least
  `κ`, which also covers approximate positive semidefiniteness (`κ < 0`) and definiteness with a
  margin (`κ > 0`).
* **Approximate satisfaction as a distance.** For one set `S` of inequalities, approximate
  satisfaction (`SoS.Solver.ApproxSatisfiesList`, the list form of
  `SoS.PseudoExpectation.ApproxSatisfies`) says that the localized functional
  `h ↦ Ẽ (h * ∏ i ∈ S, fᵢ)` is nonnegative on sums of squares `h` of degree at most `D`, up to
  `t ‖h‖₂` (`SoS.Solver.ApproxNonneg`). By `SoS.Solver.approxNonneg_iff`, this holds exactly when
  the moments of degree at most `D` of the localized functional are within Euclidean distance `t` of
  those of a functional that is positive semidefinite in degree `D`. So approximate satisfaction is
  a semidefinite condition, with one auxiliary moment sequence for each set of inequalities
  (`SoS.Solver.approxSatisfiesList_iff`), and an algorithm can optimize over it. The proof is cone
  duality: the moment sequences of positive semidefinite functionals form the dual of the cone of
  sums of squares.
* **Equalities as a norm bound.** `SoS.Solver.abs_apply_le_iff`: `|Λ r| ≤ c ‖r‖₂` for every `r` of
  degree at most `D` exactly when `∑_m Λ (xᵐ)² ≤ c²` over the monomials of degree at most `D`, by
  Cauchy–Schwarz. Applied to `r ↦ Ẽ (r h)`, approximate satisfaction of an equality `h = 0` is
  one Euclidean-norm constraint on the moments, with no auxiliary sequence.
* **Constant inequalities.** `SoS.Solver.approxSatisfiesList_iff_of_nonneg_const`:
  when the constant inequalities are nonnegative, approximate satisfaction only needs checking on
  sets of nonconstant inequalities, which have at most `ℓ` elements.

The region the algorithm searches is bounded by the core's moment bound under an explicit ball
constraint (`SoS.PseudoExpectation.abs_apply_monomial_le`).
-/

@[expose] public section

namespace SoS.Solver

open MvPolynomial
open scoped RealInnerProductSpace

variable {σ : Type*}

/-- `Λ (g * g) ≥ κ ‖g‖₂²` for every polynomial `g` of degree at most `D / 2`: the moment matrix of
`Λ` in degree `D` has smallest eigenvalue at least `κ`. For `κ = 0` this is
`SoS.IsPosSemidef`. For `κ < 0` it is approximate positive semidefiniteness, which an
algorithm can check exactly; for `κ > 0`, positive definiteness with an explicit margin. -/
def MinEigGE (Λ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (D : ℕ) (κ : ℝ) : Prop :=
  ∀ g : MvPolynomial σ ℝ, 2 * g.totalDegree ≤ D → κ * coeffNorm g ^ 2 ≤ Λ (g * g)

namespace MinEigGE

variable {Λ Λ' : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {D : ℕ} {κ κ' : ℝ}

theorem isPosSemidef (h : MinEigGE Λ D κ) (hκ : 0 ≤ κ) : IsPosSemidef Λ D :=
  fun g hg ↦ (mul_nonneg hκ (sq_nonneg _)).trans (h g hg)

theorem of_isPosSemidef (h : IsPosSemidef Λ D) : MinEigGE Λ D 0 :=
  fun g hg ↦ by simpa using h g hg

theorem mono (h : MinEigGE Λ D κ) {D' : ℕ} (hD : D' ≤ D) (hκ : κ' ≤ κ) : MinEigGE Λ D' κ' :=
  fun g hg ↦ (mul_le_mul_of_nonneg_right hκ (sq_nonneg _)).trans (h g (hg.trans hD))

theorem add (h : MinEigGE Λ D κ) (h' : MinEigGE Λ' D κ') : MinEigGE (Λ + Λ') D (κ + κ') :=
  fun g hg ↦ by
    rw [LinearMap.add_apply, add_mul]
    exact add_le_add (h g hg) (h' g hg)

theorem smul (h : MinEigGE Λ D κ) {c : ℝ} (hc : 0 ≤ c) : MinEigGE (c • Λ) D (c * κ) :=
  fun g hg ↦ by
    rw [LinearMap.smul_apply, smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h g hg) hc

/-- Adding `τ / κ` times a functional whose moment matrix is at least `κ > 0` to one whose moment
matrix is at least `-τ` gives a positive semidefinite functional. -/
theorem isPosSemidef_add_smul {τ t : ℝ} (h : MinEigGE Λ D (-τ)) (h' : MinEigGE Λ' D κ) (ht : 0 ≤ t)
    (hτ : τ ≤ t * κ) : IsPosSemidef (Λ + t • Λ') D :=
  (h.add (h'.smul ht)).isPosSemidef (by linarith)

end MinEigGE


/-! ### Moment vectors -/

section Vectors

variable [Finite σ]

/-- The values of `y` on the monomials of degree at most `D`, as a vector in the Euclidean space
indexed by them. -/
noncomputable def vecLE (D : ℕ) (y : (σ →₀ ℕ) → ℝ) : EuclideanSpace ℝ (monomialsLE σ D) :=
  WithLp.toLp 2 fun m ↦ y m

@[simp] theorem vecLE_apply (D : ℕ) (y : (σ →₀ ℕ) → ℝ) (m : monomialsLE σ D) :
    vecLE D y m = y m := rfl

theorem inner_vecLE (D : ℕ) (y z : (σ →₀ ℕ) → ℝ) :
    ⟪vecLE D y, vecLE D z⟫ = ∑ m ∈ monomialsLE σ D, y m * z m := by
  rw [PiLp.inner_apply, ← Finset.sum_coe_sort (monomialsLE σ D)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [mul_comm]

theorem norm_vecLE_sq (D : ℕ) (y : (σ →₀ ℕ) → ℝ) :
    ‖vecLE D y‖ ^ 2 = ∑ m ∈ monomialsLE σ D, y m ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vecLE]
  simp [sq]

/-- On polynomials of degree at most `D`, a functional is the inner product of its moments with
the coefficients. -/
theorem apply_eq_inner_vecLE (Λ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) {D : ℕ} {h : MvPolynomial σ ℝ}
    (hh : h.totalDegree ≤ D) :
    Λ h = ⟪vecLE D fun m ↦ Λ (monomial m 1), vecLE D fun m ↦ h.coeff m⟫ := by
  rw [inner_vecLE, apply_eq_sum_coeff_mul, Finset.sum_subset (support_subset_monomialsLE hh)
    fun m _ hm ↦ by rw [notMem_support_iff.1 hm, zero_mul]]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem riesz_eq_inner_vecLE (y : (σ →₀ ℕ) → ℝ) {D : ℕ} {h : MvPolynomial σ ℝ}
    (hh : h.totalDegree ≤ D) : riesz y h = ⟪vecLE D y, vecLE D fun m ↦ h.coeff m⟫ := by
  rw [apply_eq_inner_vecLE _ hh]
  simp

theorem coeffNorm_eq_norm_vecLE {D : ℕ} {h : MvPolynomial σ ℝ} (hh : h.totalDegree ≤ D) :
    coeffNorm h = ‖vecLE D fun m ↦ h.coeff m‖ := by
  rw [coeffNorm_eq_of_support_subset (support_subset_monomialsLE hh), ← norm_vecLE_sq,
    Real.sqrt_sq (norm_nonneg _)]

/-- The polynomial with coefficients `y m` on the monomials of degree at most `D`. -/
noncomputable def polyLE (D : ℕ) (y : (σ →₀ ℕ) → ℝ) : MvPolynomial σ ℝ :=
  ∑ m ∈ monomialsLE σ D, monomial m (y m)

theorem coeff_polyLE_of_mem (D : ℕ) (y : (σ →₀ ℕ) → ℝ) {m : σ →₀ ℕ}
    (hm : m ∈ monomialsLE σ D) : (polyLE D y).coeff m = y m := by
  classical
  rw [polyLE, coeff_sum, Finset.sum_eq_single m]
  · simp
  · intro m' _ hm'
    simp [coeff_monomial, hm'.symm]
  · intro h
    exact absurd hm h

theorem totalDegree_polyLE_le (D : ℕ) (y : (σ →₀ ℕ) → ℝ) : (polyLE D y).totalDegree ≤ D :=
  totalDegree_finsetSum_le fun _ hm ↦ (totalDegree_monomial_le _ _).trans
    (mem_monomialsLE.1 hm)

theorem vecLE_coeff_polyLE (D : ℕ) (y : (σ →₀ ℕ) → ℝ) :
    (vecLE D fun m ↦ (polyLE D y).coeff m) = vecLE D y := by
  ext m
  exact coeff_polyLE_of_mem D y m.property

/-- **Bounded on all polynomials, by Cauchy–Schwarz.** A functional satisfies
`|Λ r| ≤ c ‖r‖₂` for every `r` of degree at most `D` if and only if its moments `Λ xᵐ`,
`deg m ≤ D`, have Euclidean norm at most `c`. -/
theorem abs_apply_le_iff (Λ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (D : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (∀ r : MvPolynomial σ ℝ, r.totalDegree ≤ D → |Λ r| ≤ c * coeffNorm r) ↔
      ∑ m ∈ monomialsLE σ D, Λ (monomial m 1) ^ 2 ≤ c ^ 2 := by
  set v := vecLE D fun m ↦ Λ (monomial m 1)
  rw [← norm_vecLE_sq]
  constructor
  · intro h
    have hr := h (polyLE D fun m ↦ Λ (monomial m 1)) (totalDegree_polyLE_le _ _)
    rw [apply_eq_inner_vecLE _ (totalDegree_polyLE_le _ _),
      coeffNorm_eq_norm_vecLE (totalDegree_polyLE_le _ _), vecLE_coeff_polyLE,
      real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at hr
    have hv : ‖v‖ ≤ c := by
      rcases (norm_nonneg v).eq_or_lt with h0 | hpos
      · rw [← h0]; exact hc
      · rw [sq] at hr
        exact le_of_mul_le_mul_right hr hpos
    exact pow_le_pow_left₀ (norm_nonneg _) hv 2
  · intro h r hr
    have hv : ‖v‖ ≤ c := (sq_le_sq₀ (norm_nonneg _) hc).1 h
    rw [apply_eq_inner_vecLE _ hr, coeffNorm_eq_norm_vecLE hr]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hv (norm_nonneg _))

end Vectors

/-! ### Approximate nonnegativity on sums of squares -/

/-- `Λ` is nonnegative on sums of squares of degree at most `D` up to `t`, measured against
coefficient norms: `Λ h ≥ -t ‖h‖₂`. For a localized functional `h ↦ Ẽ (h * ∏ i ∈ S, fᵢ)`, this
is approximate satisfaction of the constraints in `S`
(`SoS.Solver.approxSatisfiesList_iff_approxNonneg`). -/
def ApproxNonneg (Λ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (D : ℕ) (t : ℝ) : Prop :=
  ∀ h : MvPolynomial σ ℝ, IsSumSq h → h.totalDegree ≤ D → -(t * coeffNorm h) ≤ Λ h

/-- **Approximate nonnegativity is a distance.** For `t ≥ 0`, `Λ h ≥ -t ‖h‖₂` holds for every sum
of squares `h` of degree at most `D` if and only if the moments of `Λ` of degree at most `D` are
within Euclidean distance `t` of the moments of a functional that is positive semidefinite in
degree `D`.

One direction is the Cauchy–Schwarz inequality. For the other, let `w` be the closest point to
the moments `z` of `Λ` in the cone of moments of positive semidefinite functionals (the dual of
the cone of coefficient vectors of sums of squares). By cone duality, `w - z` is in the closure of
the cone of sums of squares, so the hypothesis applies to it, and gives `‖z - w‖² ≤ t ‖z - w‖`. -/
theorem approxNonneg_iff [Finite σ] (Λ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (D : ℕ) {t : ℝ}
    (ht : 0 ≤ t) :
    ApproxNonneg Λ D t ↔ ∃ w : (σ →₀ ℕ) → ℝ, IsPosSemidef (riesz w) D ∧
      ∑ m ∈ monomialsLE σ D, (Λ (monomial m 1) - w m) ^ 2 ≤ t ^ 2 := by
  classical
  -- Coefficient vectors and moment vectors, in the Euclidean space indexed by the monomials of
  -- degree at most `D`.
  let cv : MvPolynomial σ ℝ → EuclideanSpace ℝ (monomialsLE σ D) :=
    fun h ↦ vecLE D fun m ↦ h.coeff m
  set z := vecLE D fun m ↦ Λ (monomial m 1) with hz
  constructor
  · intro H
    -- The coefficient vectors of sums of squares of degree at most `D` form a convex cone `K`.
    let K : PointedCone ℝ (EuclideanSpace ℝ (monomialsLE σ D)) :=
      { carrier := cv '' {h | IsSumSq h ∧ h.totalDegree ≤ D}
        add_mem' := by
          rintro _ _ ⟨h₁, ⟨hh₁, hd₁⟩, rfl⟩ ⟨h₂, ⟨hh₂, hd₂⟩, rfl⟩
          exact ⟨h₁ + h₂, ⟨hh₁.add hh₂, (totalDegree_add _ _).trans (max_le hd₁ hd₂)⟩,
            by ext; simp [cv]⟩
        zero_mem' := ⟨0, ⟨IsSumSq.zero, by simp⟩, by ext; simp [cv]⟩
        smul_mem' := by
          rintro c _ ⟨h, ⟨hh, hd⟩, rfl⟩
          refine ⟨(c : ℝ) • h, ⟨?_, (totalDegree_smul_le _ _).trans hd⟩,
            by ext; simp [cv]⟩
          rw [smul_eq_C_mul, show C (c : ℝ) = C (Real.sqrt c) * C (Real.sqrt c) by
            rw [← map_mul, Real.mul_self_sqrt c.val_nonneg]]
          exact (IsSumSq.mul_self _).mul hh }
    -- The hypothesis extends to the closure of `K`.
    have Hc : ∀ v ∈ (Submodule.closure K : ProperCone ℝ _), -(t * ‖v‖) ≤ ⟪z, v⟫ := by
      have hclosed :
          IsClosed {v : EuclideanSpace ℝ (monomialsLE σ D) | -(t * ‖v‖) ≤ ⟪z, v⟫} :=
        isClosed_le (by fun_prop) (by fun_prop)
      have hK : (K : Set _) ⊆ {v | -(t * ‖v‖) ≤ ⟪z, v⟫} := by
        rintro _ ⟨h, ⟨hh, hd⟩, rfl⟩
        simp only [Set.mem_ofPred_eq, cv, hz]
        rw [← coeffNorm_eq_norm_vecLE hd, ← apply_eq_inner_vecLE Λ hd]
        exact H h hh hd
      intro v hv
      exact hclosed.closure_subset_iff.2 hK hv
    -- The moments of positive semidefinite functionals form the dual cone `Kd`. Let `w` be the
    -- closest point of `Kd` to `z`.
    let Kd := ProperCone.innerDual (K : Set (EuclideanSpace ℝ (monomialsLE σ D)))
    have hconv : Convex ℝ (Kd : Set (EuclideanSpace ℝ (monomialsLE σ D))) := Kd.convex
    obtain ⟨w, hw, hmin⟩ :=
      exists_norm_eq_iInf_of_complete_convex ⟨0, Kd.zero_mem⟩ Kd.isClosed.isComplete hconv z
    have hvar := (norm_eq_iInf_iff_real_inner_le_zero hconv hw).1 hmin
    have h2 : ∀ y ∈ Kd, ⟪z - w, y⟫ ≤ 0 := fun y hy ↦ by
      simpa using hvar (y + w) (Kd.add_mem hy hw)
    have h1 : ⟪z - w, w⟫ = 0 := by
      have := hvar 0 Kd.zero_mem
      rw [zero_sub, inner_neg_right] at this
      linarith [h2 w hw]
    -- `w - z` is in the closure of `K`: otherwise a hyperplane would separate it from `K`, and
    -- its normal would be a point of `Kd` on the wrong side.
    have hmem : -(z - w) ∈ (Submodule.closure K : ProperCone ℝ _) := by
      by_contra hn
      obtain ⟨y, hy, hlt⟩ := ProperCone.hyperplane_separation' _ hn
      have hyd : y ∈ Kd := fun x hx ↦ hy x (subset_closure hx)
      have := h2 y hyd
      rw [inner_neg_left] at hlt
      linarith
    -- So `-(t ‖z - w‖) ≤ ⟪z, w - z⟫ = -‖z - w‖²`, and `‖z - w‖ ≤ t`.
    have key := Hc _ hmem
    have hzd : ⟪z, -(z - w)⟫ = -‖z - w‖ ^ 2 := by
      have hzw : ⟪z, z - w⟫ = ⟪z - w, z - w⟫ + ⟪w, z - w⟫ := by
        rw [← inner_add_left, sub_add_cancel]
      rw [inner_neg_right, hzw, real_inner_self_eq_norm_sq, real_inner_comm, h1, add_zero]
    rw [norm_neg, hzd] at key
    have hdt : ‖z - w‖ ≤ t := by
      by_contra hlt
      push Not at hlt
      nlinarith [mul_pos (sub_pos.2 hlt) (ht.trans_lt hlt)]
    -- The sequence of `w`.
    let w' : (σ →₀ ℕ) → ℝ := fun m ↦ if hm : m ∈ monomialsLE σ D then w ⟨m, hm⟩ else 0
    have hwv : vecLE D w' = w := by
      ext m
      change w' m = w m
      simp only [w', dite_eq_left m.property]
    refine ⟨w', fun g hg ↦ ?_, ?_⟩
    · have hd : (g * g).totalDegree ≤ D := (totalDegree_mul g g).trans (by omega)
      rw [riesz_eq_inner_vecLE w' hd, hwv, real_inner_comm]
      exact hw ⟨g * g, ⟨IsSumSq.mul_self g, hd⟩, rfl⟩
    · have hsub : z - w = vecLE D fun m ↦ Λ (monomial m 1) - w' m := by
        rw [← hwv]
        ext m
        simp [hz]
      rw [← norm_vecLE_sq, ← hsub]
      exact pow_le_pow_left₀ (norm_nonneg _) hdt 2
  · rintro ⟨w, hw, hdist⟩ h hh hd
    have hn : ‖z - vecLE D w‖ ≤ t := by
      have hsub : z - vecLE D w = vecLE D fun m ↦ Λ (monomial m 1) - w m := by
        ext m
        simp [hz]
      refine (sq_le_sq₀ (norm_nonneg _) ht).1 ?_
      rw [hsub, norm_vecLE_sq]
      exact hdist
    have hpos : 0 ≤ riesz w h := hw.nonneg_of_isSumSq hh hd
    rw [riesz_eq_inner_vecLE w hd] at hpos
    have hcs := neg_le_of_abs_le (abs_real_inner_le_norm (z - vecLE D w) (cv h))
    rw [inner_sub_left] at hcs
    have hmul := mul_le_mul_of_nonneg_right hn (norm_nonneg (cv h))
    rw [coeffNorm_eq_norm_vecLE hd, apply_eq_inner_vecLE Λ hd, ← hz]
    simp only [cv] at hcs hmul
    linarith

/-! ### Approximate satisfaction -/


variable {ℓ : ℕ}

/-- Approximate satisfaction, one set of constraints at a time: for each set `S` of degree
`d_S = ∑ i ∈ S, deg fᵢ ≤ ℓ`, the localized functional `h ↦ Ẽ (h * ∏ i ∈ S, fᵢ)` is nonnegative on
sums of squares of degree at most `ℓ - d_S`, up to `η ∏ i ∈ S, ‖fᵢ‖₂`. -/
theorem approxSatisfiesList_iff_approxNonneg (E : PseudoExpectation σ ℓ) (A : ListSystem σ)
    (η : ℝ) :
    ApproxSatisfiesList E A η ↔ ∀ S : Finset (Fin A.length), A.degree S ≤ ℓ →
      ApproxNonneg (E.toLinearMap ∘ₗ LinearMap.mulRight ℝ (A.prod S)) (ℓ - A.degree S)
        (η * ∏ i ∈ S, coeffNorm (A.get i)) := by
  constructor
  · intro hE S _ h hh hd
    exact (le_of_eq (by ring)).trans (hE S h hh (by omega))
  · intro H S h hh hd
    exact (le_of_eq (by ring)).trans (H S (by omega) h hh (by omega))

/-- **Approximate satisfaction as a semidefinite condition.** `Ẽ` satisfies `A` up to `η` if and
only if, for each set `S` of constraints of degree `d_S = ∑ i ∈ S, deg fᵢ` at most `ℓ`, there is a
sequence `w` that is positive semidefinite in degree `ℓ - d_S` and within Euclidean distance
`η ∏ i ∈ S, ‖fᵢ‖₂` of the moments `Ẽ (xᵐ ∏ i ∈ S, fᵢ)`, `deg m ≤ ℓ - d_S`. -/
theorem approxSatisfiesList_iff [Finite σ] (E : PseudoExpectation σ ℓ) (A : ListSystem σ) {η : ℝ}
    (hη : 0 ≤ η) :
    ApproxSatisfiesList E A η ↔ ∀ S : Finset (Fin A.length), A.degree S ≤ ℓ →
        ∃ w : (σ →₀ ℕ) → ℝ, IsPosSemidef (riesz w) (ℓ - A.degree S) ∧
          ∑ m ∈ monomialsLE σ (ℓ - A.degree S), (E (monomial m 1 * A.prod S) - w m) ^ 2 ≤
            (η * ∏ i ∈ S, coeffNorm (A.get i)) ^ 2 := by
  rw [approxSatisfiesList_iff_approxNonneg]
  refine forall_congr' fun S ↦ forall_congr' fun _ ↦ ?_
  rw [approxNonneg_iff _ _ (mul_nonneg hη (Finset.prod_nonneg fun _ _ ↦ coeffNorm_nonneg _))]
  rfl

/-- **Constant constraints.** When every constraint of degree `0` (a constant) is nonnegative,
approximate satisfaction at degree `0` only needs checking on sets of nonconstant constraints:
multiplying by a constant `c ≥ 0` scales both sides of the inequality by `c`. So an algorithm
needs an auxiliary moment sequence only for each set of nonconstant constraints of degree at most
`ℓ`; such a set has at most `ℓ` elements. -/
theorem approxSatisfiesList_iff_of_nonneg_const (E : PseudoExpectation σ ℓ) (A : ListSystem σ)
    (η : ℝ) (hA : ∀ i, (A.get i).totalDegree = 0 → 0 ≤ ((A.get i).coeff 0)) :
    ApproxSatisfiesList E A η ↔
      ∀ S : Finset (Fin A.length), (∀ i ∈ S, (A.get i).totalDegree ≠ 0) →
      ∀ h : MvPolynomial σ ℝ, IsSumSq h → h.totalDegree + A.degree S ≤ ℓ →
        -(η * coeffNorm h * ∏ i ∈ S, coeffNorm (A.get i)) ≤
          E (h * (A.prod S)) := by
  classical
  refine ⟨fun hE S _ h hh hd ↦ hE S h hh hd, fun H S h hh hd ↦ ?_⟩
  let p : Fin A.length → Prop := fun i ↦ (A.get i).totalDegree = 0
  -- The constant constraints in `S`, and their product `a ≥ 0`.
  have hC : ∀ i ∈ S.filter p, (A.get i) = C ((A.get i).coeff 0) := by
    intro i hi
    conv_lhs => rw [totalDegree_eq_zero_iff_eq_C.1 (Finset.mem_filter.1 hi).2]
  set a := ∏ i ∈ S.filter p, ((A.get i).coeff 0) with ha_def
  have ha : 0 ≤ a := Finset.prod_nonneg fun i hi ↦ hA i (Finset.mem_filter.1 hi).2
  have hprod : (A.prod S) = C a * (A.prod (S.filter fun i ↦ ¬p i)) := by
    rw [ListSystem.prod, ListSystem.prod, ← Finset.prod_filter_mul_prod_filter_not S p, ha_def,
      map_prod]
    exact congrArg (· * _) (Finset.prod_congr rfl hC)
  have hnorm : ∏ i ∈ S, coeffNorm (A.get i) =
      a * ∏ i ∈ S.filter (fun i ↦ ¬p i), coeffNorm (A.get i) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S p, ha_def]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    conv_lhs => rw [hC i hi]
    rw [coeffNorm_C, abs_of_nonneg (hA i (Finset.mem_filter.1 hi).2)]
  have hdeg : A.degree (S.filter fun i ↦ ¬p i) = A.degree S := by
    rw [ListSystem.degree, ListSystem.degree, ← Finset.sum_filter_add_sum_filter_not S p,
      Finset.sum_eq_zero (s := S.filter p) (f := fun i ↦ (A.get i).totalDegree)
        fun i hi ↦ (Finset.mem_filter.1 hi).2, zero_add]
  have h₁ := H (S.filter fun i ↦ ¬p i) (fun i hi ↦ (Finset.mem_filter.1 hi).2) h hh
    (by rwa [hdeg])
  rw [hprod, mul_left_comm, PseudoExpectation.map_C_mul, hnorm]
  calc -(η * coeffNorm h * (a * ∏ i ∈ S.filter (fun i ↦ ¬p i), coeffNorm (A.get i)))
      = a * -(η * coeffNorm h * ∏ i ∈ S.filter (fun i ↦ ¬p i), coeffNorm (A.get i)) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₁ ha


end SoS.Solver
