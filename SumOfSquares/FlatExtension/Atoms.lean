module

public import SumOfSquares.FlatExtension.Basic
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import TauCeti.RingTheory.MvPolynomial.RestrictSupport

/-!
# Flat moment matrices are finitely atomic

Let `Ẽ` be a pseudo-expectation of degree `2t`, `Pₜ` the polynomials of degree at most `t`, and `V`
the quotient of `Pₜ` by the kernel of the moment matrix `Mₜ`, with the inner product
`⟨[f], [g]⟩ = Ẽ (f g)` (`SoS.FlatExtension.Quot`). If `Mₜ` is **flat**,
`rank Mₜ = rank Mₜ₋₁`, every class of `V` has a representative of degree at most `t - 1`, and
multiplication by `xᵢ` is a well-defined operator `Xᵢ` on `V`, symmetric, and the `Xᵢ` commute.
So `V` is the orthogonal direct sum of their joint eigenspaces. The joint eigenvalues `v` with a
nonzero component `uᵥ` of `[1]` are the atoms: `[f] = ∑ᵥ f(v) uᵥ` for every `f ∈ Pₜ`, so
`Ẽ (f g) = ∑ᵥ ‖uᵥ‖² f(v) g(v)`, and there are `rank Mₜ` of them. The commuting multiplication
operators are those of [LM09, Lemma 2.1]; here their joint eigenvectors give the atoms.

## References

* [M. Laurent, *Sums of squares, moment matrices and optimization over polynomials*][Lau09]
* [M. Laurent and B. Mourrain, *A generalized flat extension theorem for moment matrices*][LM09]
-/

@[expose] public noncomputable section

namespace SoS.FlatExtension

open MvPolynomial Module PseudoExpectation

variable {σ : Type*} {t : ℕ} (E : PseudoExpectation σ (2 * t))

/-! ### The quotient and its inner product -/

/-- The polynomials of degree at most `t` modulo the kernel of the moment matrix `Mₜ`. -/
def Quot : Type _ := restrictTotalDegree σ ℝ t ⧸ E.momentKernel t

instance : AddCommGroup (Quot E) := Submodule.Quotient.addCommGroup _

instance : Module ℝ (Quot E) := Submodule.Quotient.module _

/-- The class of a polynomial of degree at most `t`. -/
def mk : restrictTotalDegree σ ℝ t →ₗ[ℝ] Quot E := (E.momentKernel t).mkQ

theorem mk_surjective : Function.Surjective (mk E) := Submodule.mkQ_surjective _

theorem mk_eq_zero_iff {f : restrictTotalDegree σ ℝ t} :
    mk E f = 0 ↔ E ((f : MvPolynomial σ ℝ) * f) = 0 := by
  change Submodule.Quotient.mk f = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, mem_momentKernel_iff le_rfl]

/-- The form `(f, g) ↦ Ẽ (f g)` on the polynomials of degree at most `t`. -/
def form : restrictTotalDegree σ ℝ t →ₗ[ℝ] restrictTotalDegree σ ℝ t →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f g ↦ E ((f : MvPolynomial σ ℝ) * g))
    (fun f f' g ↦ by rw [Submodule.coe_add, add_mul, map_add])
    (fun c f g ↦ by rw [Submodule.coe_smul, smul_mul_assoc, map_smul, smul_eq_mul])
    (fun f g g' ↦ by rw [Submodule.coe_add, mul_add, map_add])
    (fun c f g ↦ by rw [Submodule.coe_smul, mul_smul_comm, map_smul, smul_eq_mul])

theorem form_apply (f g : restrictTotalDegree σ ℝ t) :
    form E f g = E ((f : MvPolynomial σ ℝ) * g) :=
  rfl

theorem le_ker_form_flip : E.momentKernel t ≤ LinearMap.ker (form E).flip := fun n hn ↦
  LinearMap.ext fun f ↦ by
    change E ((f : MvPolynomial σ ℝ) * n) = 0
    rw [mul_comm (f : MvPolynomial σ ℝ)]
    exact hn f

/-- The form with its second argument on the quotient. -/
def qform₂ : restrictTotalDegree σ ℝ t →ₗ[ℝ] Quot E →ₗ[ℝ] ℝ :=
  ((E.momentKernel t).liftQ (form E).flip (le_ker_form_flip E)).flip

theorem qform₂_mk (f g : restrictTotalDegree σ ℝ t) :
    qform₂ E f (mk E g) = E ((f : MvPolynomial σ ℝ) * g) :=
  rfl

theorem le_ker_qform₂ : E.momentKernel t ≤ LinearMap.ker (qform₂ E) := fun n hn ↦ by
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨g, rfl⟩ := mk_surjective E y
  rw [qform₂_mk, LinearMap.zero_apply]
  exact hn g

/-- The form on the quotient: `⟨[f], [g]⟩ = Ẽ (f g)`. -/
def qform : Quot E →ₗ[ℝ] Quot E →ₗ[ℝ] ℝ :=
  (E.momentKernel t).liftQ (qform₂ E) (le_ker_qform₂ E)

theorem qform_mk (f g : restrictTotalDegree σ ℝ t) :
    qform E (mk E f) (mk E g) = E ((f : MvPolynomial σ ℝ) * g) :=
  rfl

/-- The inner product `⟨[f], [g]⟩ = Ẽ (f g)`, positive definite by the definition of the kernel. -/
instance core : InnerProductSpace.Core ℝ (Quot E) where
  inner x y := qform E x y
  conj_inner_symm x y := by
    obtain ⟨f, rfl⟩ := mk_surjective E x
    obtain ⟨g, rfl⟩ := mk_surjective E y
    rw [starRingEnd_apply, star_trivial, qform_mk, qform_mk, mul_comm (g : MvPolynomial σ ℝ)]
  re_inner_nonneg x := by
    obtain ⟨f, rfl⟩ := mk_surjective E x
    rw [RCLike.re_to_real, qform_mk]
    exact E.map_mul_self_nonneg (by have := totalDegree_le_of_mem f; omega)
  add_left x y z := by rw [map_add, LinearMap.add_apply]
  smul_left x y r := by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, starRingEnd_apply,
    star_trivial]
  definite x hx := by
    obtain ⟨f, rfl⟩ := mk_surjective E x
    exact (mk_eq_zero_iff E).2 hx

noncomputable instance : NormedAddCommGroup (Quot E) :=
  @InnerProductSpace.Core.toNormedAddCommGroup _ _ _ _ _ (core E)

noncomputable instance : InnerProductSpace ℝ (Quot E) := InnerProductSpace.ofCore _

theorem inner_mk (f g : restrictTotalDegree σ ℝ t) :
    inner ℝ (mk E f) (mk E g) = E ((f : MvPolynomial σ ℝ) * g) :=
  rfl

instance [Finite σ] : FiniteDimensional ℝ (Quot E) :=
  inferInstanceAs (FiniteDimensional ℝ (restrictTotalDegree σ ℝ t ⧸ E.momentKernel t))

theorem finrank_quot : finrank ℝ (Quot E) = E.momentRank t :=
  rfl

/-! ### The multiplication operators of a flat moment matrix -/

section Flat

variable {s : ℕ} (E : PseudoExpectation σ (2 * (s + 1)))

/-- The quotient in degree `s`, `Pₛ` modulo the kernel of `Mₛ`. -/
abbrev Quot' : Type _ := restrictTotalDegree σ ℝ s ⧸ E.momentKernel s

/-- `xᵢ f` has degree at most `s + 1` for `f` of degree at most `s`. -/
def mulX (i : σ) : restrictTotalDegree σ ℝ s →ₗ[ℝ] restrictTotalDegree σ ℝ (s + 1) where
  toFun f := ⟨X i * (f : MvPolynomial σ ℝ), (mem_restrictTotalDegree _ _ _).2
    ((totalDegree_mul _ _).trans (by
    rw [totalDegree_X, add_comm]
    exact Nat.add_le_add_right (totalDegree_le_of_mem f) 1))⟩
  map_add' f g := Subtype.ext (mul_add _ _ _)
  map_smul' c f := Subtype.ext (mul_smul_comm _ _ _)

theorem coe_mulX (i : σ) (f : restrictTotalDegree σ ℝ s) :
    (mulX i f : MvPolynomial σ ℝ) = X i * (f : MvPolynomial σ ℝ) :=
  rfl

/-- `Ẽ (f g) = 0` for `f` of degree at most `s` with `Ẽ (f²) = 0` and `g` of degree at most
`s + 1`, by zero factors. -/
theorem apply_mul_eq_zero_of_low {f : MvPolynomial σ ℝ} (hf : f.totalDegree ≤ s)
    (h0 : E (f * f) = 0) {g : MvPolynomial σ ℝ} (hg : g.totalDegree ≤ s + 1) : E (f * g) = 0 := by
  have h2 : 2 * (s + 1) / 2 = s + 1 := Nat.mul_div_cancel_left _ two_pos
  exact E.apply_mul_eq_zero_of_apply_mul_self_eq_zero (by omega) h0 (by rw [h2]; omega)

variable [Finite σ]

/-- For a flat moment matrix, the classes of degree at most `s` are all the classes. -/
def lowEquiv (hflat : E.momentRank s = E.momentRank (s + 1)) : Quot' E ≃ₗ[ℝ] Quot E :=
  LinearEquiv.ofBijective (quotMap (E := E) le_rfl (Nat.le_succ s))
    ⟨quotMap_injective le_rfl (Nat.le_succ s), quotMap_surjective le_rfl (Nat.le_succ s) hflat⟩

theorem lowEquiv_mk (hflat : E.momentRank s = E.momentRank (s + 1))
    (f : restrictTotalDegree σ ℝ s) :
    lowEquiv E hflat (Submodule.Quotient.mk f) =
      mk E (Submodule.inclusion (restrictTotalDegree_mono (Nat.le_succ s)) f) :=
  rfl

/-- For a flat moment matrix, multiplication by `xᵢ` maps the kernel of `Mₛ` into that of
`Mₛ₊₁`: for `g = g' + n` with `g'` of degree at most `s` and `n` in the kernel,
`Ẽ (xᵢ f g') = 0` by zero factors and `Ẽ (xᵢ f n) = 0`. -/
theorem le_ker_mulX (hflat : E.momentRank s = E.momentRank (s + 1)) (i : σ) :
    E.momentKernel s ≤ LinearMap.ker (mk E ∘ₗ mulX i) := by
  intro f hf
  rw [LinearMap.mem_ker, LinearMap.comp_apply]
  change Submodule.Quotient.mk _ = 0
  rw [Submodule.Quotient.mk_eq_zero]
  intro g
  obtain ⟨g', hg'⟩ := exists_sub_mem_momentKernel (E := E) le_rfl (Nat.le_succ s) hflat g
  have hf0 : E ((f : MvPolynomial σ ℝ) * f) = 0 := hf f
  have h₁ : E ((f : MvPolynomial σ ℝ) * (X i * (g' : MvPolynomial σ ℝ))) = 0 :=
    apply_mul_eq_zero_of_low E (totalDegree_le_of_mem f) hf0 ((totalDegree_mul _ _).trans (by
      rw [totalDegree_X]
      have := totalDegree_le_of_mem g'
      omega))
  have h₂ := hg' (mulX i f)
  rw [coe_mulX] at h₂
  have e : (g : MvPolynomial σ ℝ) = g' + (g - Submodule.inclusion
      (restrictTotalDegree_mono (Nat.le_succ s)) g' : restrictTotalDegree σ ℝ (s + 1)) := by
    simp
  rw [coe_mulX, e, mul_add (X i * (f : MvPolynomial σ ℝ)), map_add,
    show X i * (f : MvPolynomial σ ℝ) * (g' : MvPolynomial σ ℝ) =
      (f : MvPolynomial σ ℝ) * (X i * (g' : MvPolynomial σ ℝ)) by ring, h₁, zero_add]
  convert h₂ using 2
  ring

/-- **The multiplication operator** `Xᵢ [f] = [xᵢ f']` on the quotient, for a representative `f'`
of degree at most `s`. -/
def mulOp (hflat : E.momentRank s = E.momentRank (s + 1)) (i : σ) : Quot E →ₗ[ℝ] Quot E :=
  (E.momentKernel s).liftQ (mk E ∘ₗ mulX i) (le_ker_mulX E hflat i) ∘ₗ
    (lowEquiv E hflat).symm.toLinearMap

theorem mulOp_mk (hflat : E.momentRank s = E.momentRank (s + 1)) (i : σ)
    (f : restrictTotalDegree σ ℝ s) :
    mulOp E hflat i (mk E (Submodule.inclusion (restrictTotalDegree_mono (Nat.le_succ s)) f)) =
      mk E (mulX i f) := by
  rw [mulOp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← lowEquiv_mk E hflat,
    LinearEquiv.symm_apply_apply]
  rfl

/-- Every class has a representative of degree at most `s`. -/
theorem exists_mk_low (hflat : E.momentRank s = E.momentRank (s + 1)) (x : Quot E) :
    ∃ f : restrictTotalDegree σ ℝ s,
      mk E (Submodule.inclusion (restrictTotalDegree_mono (Nat.le_succ s)) f) = x := by
  obtain ⟨y, rfl⟩ := (lowEquiv E hflat).surjective x
  induction y using Submodule.Quotient.induction_on with
  | H f => exact ⟨f, rfl⟩

/-- `⟨Xᵢ [f], [g]⟩ = Ẽ (xᵢ f g)` for `f`, `g` of degree at most `s`. -/
theorem inner_mulOp_mk (hflat : E.momentRank s = E.momentRank (s + 1)) (i : σ)
    (f g : restrictTotalDegree σ ℝ s) :
    inner ℝ (mulOp E hflat i
      (mk E (Submodule.inclusion (restrictTotalDegree_mono (Nat.le_succ s)) f)))
      (mk E (Submodule.inclusion (restrictTotalDegree_mono (Nat.le_succ s)) g)) =
        E (X i * (f : MvPolynomial σ ℝ) * (g : MvPolynomial σ ℝ)) := by
  rw [mulOp_mk, inner_mk, coe_mulX, Submodule.coe_inclusion]

/-- The multiplication operators are symmetric. -/
theorem isSymmetric_mulOp (hflat : E.momentRank s = E.momentRank (s + 1)) (i : σ) :
    (mulOp E hflat i).IsSymmetric := by
  intro x y
  obtain ⟨f, rfl⟩ := exists_mk_low E hflat x
  obtain ⟨g, rfl⟩ := exists_mk_low E hflat y
  rw [inner_mulOp_mk, real_inner_comm, inner_mulOp_mk]
  congr 1
  ring

/-- The multiplication operators commute: `⟨Xᵢ Xⱼ [f], [g]⟩ = Ẽ (xⱼ f · xᵢ g)` is symmetric in
`i`, `j`. -/
theorem commute_mulOp (hflat : E.momentRank s = E.momentRank (s + 1)) (i j : σ) :
    Commute (mulOp E hflat i) (mulOp E hflat j) := by
  refine LinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  obtain ⟨f, rfl⟩ := exists_mk_low E hflat x
  obtain ⟨g, rfl⟩ := exists_mk_low E hflat y
  have h₁ : ∀ a b : σ, inner ℝ (mulOp E hflat a (mulOp E hflat b
      (mk E (Submodule.inclusion (restrictTotalDegree_mono (Nat.le_succ s)) f))))
      (mk E (Submodule.inclusion (restrictTotalDegree_mono (Nat.le_succ s)) g)) =
        E (X b * (f : MvPolynomial σ ℝ) * (X a * (g : MvPolynomial σ ℝ))) := fun a b ↦ by
    rw [isSymmetric_mulOp E hflat a, mulOp_mk, mulOp_mk, inner_mk, coe_mulX, coe_mulX]
  rw [mul_apply_eq_comp, mul_apply_eq_comp, h₁, h₁]
  exact congrArg E (by ring)

end Flat

/-! ### Joint eigenspaces -/

section Eigen

variable {s : ℕ} (E : PseudoExpectation σ (2 * (s + 1))) [Finite σ]
  (hflat : E.momentRank s = E.momentRank (s + 1))

/-- The constant `1`, of degree at most `t`. -/
def oneP (t : ℕ) : restrictTotalDegree σ ℝ t :=
  ⟨1, (mem_restrictTotalDegree _ _ _).2 (by simp)⟩

/-- The joint eigenspace of the multiplication operators at `v`. -/
def eigen (v : σ → ℝ) : Submodule ℝ (Quot E) :=
  ⨅ i, Module.End.eigenspace (mulOp E hflat i) (v i)

theorem mem_eigen {v : σ → ℝ} {u : Quot E} :
    u ∈ eigen E hflat v ↔ ∀ i, mulOp E hflat i u = v i • u := by
  simp [eigen, Submodule.mem_iInf]

/-- Joint eigenvectors at different points are orthogonal. -/
theorem inner_eq_zero_of_mem_eigen {v w : σ → ℝ} (hvw : v ≠ w) {x u : Quot E}
    (hx : x ∈ eigen E hflat v) (hu : u ∈ eigen E hflat w) : inner ℝ x u = 0 :=
  LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces (isSymmetric_mulOp E hflat) hvw
    ⟨x, hx⟩ ⟨u, hu⟩

/-- For a joint eigenvector `u` at `v`, `⟨[xᵐ], u⟩ = vᵐ ⟨[1], u⟩` for `|m| ≤ s + 1`, by induction on
`|m|`: `[xᵢ xᵐ'] = Xᵢ [xᵐ']` and `Xᵢ` is symmetric. -/
private theorem inner_mk_monomial {v : σ → ℝ} {u : Quot E} (hu : u ∈ eigen E hflat v) :
    ∀ k : ℕ, k ≤ s + 1 → ∀ m : σ →₀ ℕ, m.degree = k → ∀ f : restrictTotalDegree σ ℝ (s + 1),
      (f : MvPolynomial σ ℝ) = monomial m 1 →
        inner ℝ (mk E f) u = eval v (f : MvPolynomial σ ℝ) * inner ℝ (mk E (oneP (s + 1))) u := by
  intro k
  induction k with
  | zero =>
    intro _ m hm f hf
    rw [(Finsupp.degree_eq_zero_iff m).1 hm, monomial_zero', C_1] at hf
    rw [show f = oneP (s + 1) from Subtype.ext hf, show ((oneP (s + 1) : restrictTotalDegree σ ℝ
      (s + 1)) : MvPolynomial σ ℝ) = 1 from rfl, _root_.map_one, one_mul]
  | succ k ih =>
    intro hk m hm f hf
    obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra! h
      rw [show m = 0 from Finsupp.ext h, _root_.map_zero] at hm
      omega
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + Finsupp.single i 1 :=
      ⟨m - Finsupp.single i 1,
        (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))).symm⟩
    have hm' : m'.degree = k := by
      rw [_root_.map_add, Finsupp.degree_single] at hm
      omega
    let f' : restrictTotalDegree σ ℝ s := ⟨monomial m' 1, (mem_restrictTotalDegree _ _ _).2 (by
      rw [totalDegree_monomial_one]
      omega)⟩
    have hfX : f = mulX i f' :=
      Subtype.ext (by rw [hf, coe_mulX, monomial_add_single, pow_one]; ring)
    have hih := ih (by omega) m' hm' (Submodule.inclusion (restrictTotalDegree_mono
      (Nat.le_succ s)) f') rfl
    rw [hfX, ← mulOp_mk E hflat, isSymmetric_mulOp E hflat i, (mem_eigen E hflat).1 hu i,
      real_inner_smul_right, hih, coe_mulX, eval_mul, eval_X, Submodule.coe_inclusion]
    ring

/-- For a joint eigenvector `u` at `v`, `⟨[f], u⟩ = f(v) ⟨[1], u⟩` for `f` of degree at most
`s + 1`. -/
theorem inner_mk_eq {v : σ → ℝ} {u : Quot E} (hu : u ∈ eigen E hflat v)
    (f : restrictTotalDegree σ ℝ (s + 1)) :
    inner ℝ (mk E f) u = eval v (f : MvPolynomial σ ℝ) * inner ℝ (mk E (oneP (s + 1))) u := by
  let Φ : restrictTotalDegree σ ℝ (s + 1) →ₗ[ℝ] ℝ :=
    { toFun f := inner ℝ (mk E f) u - eval v (f : MvPolynomial σ ℝ) *
        inner ℝ (mk E (oneP (s + 1))) u
      map_add' f g := by
        rw [map_add, inner_add_left, Submodule.coe_add, eval_add]
        ring
      map_smul' c f := by
        rw [map_smul, real_inner_smul_left, Submodule.coe_smul, smul_eval, RingHom.id_apply,
          smul_eq_mul]
        ring }
  let b : Basis _ ℝ (restrictTotalDegree σ ℝ (s + 1)) := basisRestrictSupport ℝ _
  have hΦ : Φ = 0 := b.ext fun c ↦ by
    have hc : (c : σ →₀ ℕ).degree ≤ s + 1 := c.property
    rw [LinearMap.zero_apply]
    change inner ℝ _ _ - _ = 0
    rw [sub_eq_zero]
    exact inner_mk_monomial E hflat hu _ hc c rfl _ (basisRestrictSupport_apply_coe c)
  exact sub_eq_zero.1 (LinearMap.congr_fun hΦ f)

end Eigen

/-! ### The atoms -/

section Atoms

variable {s : ℕ} (E : PseudoExpectation σ (2 * (s + 1))) [Finite σ]
  (hflat : E.momentRank s = E.momentRank (s + 1))

/-- `[1]` is a finite sum of joint eigenvectors. -/
theorem exists_sum_eigen : ∃ c : (σ → ℝ) →₀ Quot E, (∀ v, c v ∈ eigen E hflat v) ∧
    (c.sum fun _ x ↦ x) = mk E (oneP (s + 1)) := by
  have htop := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute (isSymmetric_mulOp E hflat)
    fun i j _ ↦ commute_mulOp E hflat i j
  exact (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (htop ▸ Submodule.mem_top)

variable {E hflat} {c : (σ → ℝ) →₀ Quot E} (hc : ∀ v, c v ∈ eigen E hflat v)
include hc

/-- Against a joint eigenvector `u` at `w`, a combination `∑ᵥ aᵥ cᵥ` gives `a_w ⟨c_w, u⟩`. -/
theorem inner_sum_smul (a : (σ → ℝ) → ℝ) {w : σ → ℝ} {u : Quot E} (hu : u ∈ eigen E hflat w) :
    inner ℝ (c.sum fun v x ↦ a v • x) u = a w * inner ℝ (c w) u := by
  rw [Finsupp.sum, sum_inner, Finset.sum_eq_single w (fun v _ hvw ↦ by
    rw [real_inner_smul_left, inner_eq_zero_of_mem_eigen E hflat hvw (hc v) hu, mul_zero])
    (fun hw ↦ by rw [Finsupp.notMem_support_iff.1 hw, smul_zero, inner_zero_left]),
    real_inner_smul_left]

variable (h1 : (c.sum fun _ x ↦ x) = mk E (oneP (s + 1)))
include h1

/-- **The representation**: `[f] = ∑ᵥ f(v) cᵥ` for `f` of degree at most `s + 1`: the difference
is orthogonal to every joint eigenspace, so to everything. -/
theorem mk_eq_sum (f : restrictTotalDegree σ ℝ (s + 1)) :
    mk E f = c.sum fun v x ↦ eval v (f : MvPolynomial σ ℝ) • x := by
  have hone : (c.sum fun v x ↦ (fun _ ↦ (1 : ℝ)) v • x) = mk E (oneP (s + 1)) := by
    simpa only [one_smul] using h1
  have horth : ∀ w, ∀ u ∈ eigen E hflat w,
      inner ℝ (mk E f - c.sum fun v x ↦ eval v (f : MvPolynomial σ ℝ) • x) u = 0 := by
    intro w u hu
    rw [inner_sub_left, inner_mk_eq E hflat hu, ← hone, inner_sum_smul hc _ hu,
      inner_sum_smul hc _ hu, one_mul, sub_self]
  have htop := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute (isSymmetric_mulOp E hflat)
    fun i j _ ↦ commute_mulOp E hflat i j
  set y := mk E f - c.sum fun v x ↦ eval v (f : MvPolynomial σ ℝ) • x
  have hy : ∀ z : Quot E, inner ℝ y z = 0 := fun z ↦ by
    have hz : z ∈ ⨆ v : σ → ℝ, ⨅ i, Module.End.eigenspace (mulOp E hflat i) (v i) :=
      htop ▸ Submodule.mem_top
    induction hz using Submodule.iSup_induction' with
    | mem w u hu => exact horth w u hu
    | zero => exact inner_zero_right _
    | add u u' _ _ hu hu' => rw [inner_add_right, hu, hu', add_zero]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 (hy y))

/-- `⟨[f], c_w⟩ = f(w) ‖c_w‖²`. -/
theorem inner_mk_apply (f : restrictTotalDegree σ ℝ (s + 1)) (w : σ → ℝ) :
    inner ℝ (mk E f) (c w) = eval w (f : MvPolynomial σ ℝ) * inner ℝ (c w) (c w) := by
  rw [mk_eq_sum hc h1, inner_sum_smul hc _ (hc w)]

/-- **The Gram formula**: `Ẽ (f g) = ∑ᵥ ‖cᵥ‖² f(v) g(v)` for `f`, `g` of degree at most `s + 1`. -/
theorem apply_mul_eq_sum (f g : restrictTotalDegree σ ℝ (s + 1)) :
    E ((f : MvPolynomial σ ℝ) * g) = ∑ v ∈ c.support, inner ℝ (c v) (c v) *
      (eval v (f : MvPolynomial σ ℝ) * eval v (g : MvPolynomial σ ℝ)) := by
  rw [← inner_mk, mk_eq_sum hc h1 g, Finsupp.sum, inner_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [real_inner_smul_right, inner_mk_apply hc h1]
  ring

/-- **The atoms**: `Ẽ f = ∑ᵥ ‖cᵥ‖² f(v)` for every `f` of degree at most `2 (s + 1)`, as every
monomial of that degree is a product of two of degree at most `s + 1`. -/
theorem apply_eq_sum (f : MvPolynomial σ ℝ) (hf : f.totalDegree ≤ 2 * (s + 1)) :
    E f = ∑ v ∈ c.support, inner ℝ (c v) (c v) * eval v f := by
  have hmon : ∀ m : σ →₀ ℕ, m.degree ≤ (s + 1) + (s + 1) → E (monomial m 1) =
      ∑ v ∈ c.support, inner ℝ (c v) (c v) * eval v (monomial m 1) := fun m hm ↦ by
    obtain ⟨a, b, rfl, ha, hb⟩ := Finsupp.exists_add_eq_of_degree_le_add hm
    have h := apply_mul_eq_sum hc h1
      ⟨monomial a 1, (mem_restrictTotalDegree _ _ _).2 (by rwa [totalDegree_monomial_one])⟩
      ⟨monomial b 1, (mem_restrictTotalDegree _ _ _).2 (by rwa [totalDegree_monomial_one])⟩
    rw [← mul_one (1 : ℝ), ← monomial_mul_monomial]
    simpa only [eval_mul] using h
  have hev : ∀ v, eval v f = ∑ m ∈ f.support, f.coeff m * eval v (monomial m 1) := fun v ↦ by
    conv_lhs => rw [f.as_sum, map_sum]
    simp only [eval_monomial, one_mul]
  rw [← coe_toLinearMap, apply_eq_sum_coeff_mul, coe_toLinearMap]
  simp_rw [hev, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [hmon m (by have : m.degree ≤ f.totalDegree := le_totalDegree hm; omega), Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by ring

omit [Finite σ] hc h1 in
/-- The weights `‖cᵥ‖²` of the atoms are positive. -/
theorem inner_self_pos {v : σ → ℝ} (hv : v ∈ c.support) : 0 < inner ℝ (c v) (c v) :=
  real_inner_self_pos.2 (Finsupp.mem_support_iff.1 hv)

/-- **The number of atoms is the rank**: the `cᵥ` are nonzero and orthogonal, and they span the
quotient. -/
theorem card_support : c.support.card = E.momentRank (s + 1) := by
  have hli : LinearIndependent ℝ (fun v : c.support ↦ c v) :=
    linearIndependent_of_ne_zero_of_inner_eq_zero (fun v ↦ Finsupp.mem_support_iff.1 v.property)
      fun v w hvw ↦ inner_eq_zero_of_mem_eigen E hflat (Subtype.coe_injective.ne hvw) (hc v) (hc w)
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range fun v : c.support ↦ c v) := fun x _ ↦ by
    obtain ⟨f, rfl⟩ := mk_surjective E x
    rw [mk_eq_sum hc h1 f, Finsupp.sum]
    exact Submodule.sum_mem _ fun v hv ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨v, hv⟩, rfl⟩)
  rw [← finrank_quot, finrank_eq_card_basis (Basis.mk hli hsp), Fintype.card_coe]

/-- **Interpolation on the atoms**: if `rank M_{s'} = rank M_{s+1}`, every function on the atoms is
the restriction of a polynomial of degree at most `s'`. -/
theorem exists_eval_eq {s' : ℕ} (hs' : s' ≤ s + 1) (hr : E.momentRank s' = E.momentRank (s + 1))
    (a : (σ → ℝ) → ℝ) :
    ∃ g : MvPolynomial σ ℝ, g.totalDegree ≤ s' ∧ ∀ v ∈ c.support, eval v g = a v := by
  obtain ⟨y, hy⟩ := quotMap_surjective (E := E) le_rfl hs' hr
    (show restrictTotalDegree σ ℝ (s + 1) ⧸ E.momentKernel (s + 1) from
      c.sum fun v x ↦ a v • x)
  induction y using Submodule.Quotient.induction_on with
  | H g =>
    refine ⟨g, totalDegree_le_of_mem g, fun v hv ↦ ?_⟩
    rw [quotMap_mk] at hy
    have h := congrArg (fun x : Quot E ↦ inner ℝ x (c v)) hy
    change inner ℝ (mk E _) (c v) = inner ℝ (c.sum fun v x ↦ a v • x) (c v) at h
    rw [inner_mk_apply hc h1, inner_sum_smul hc _ (hc v), Submodule.coe_inclusion] at h
    exact mul_right_cancel₀ (inner_self_pos hv).ne' h

end Atoms

/-- **Flat moment matrices are finitely atomic**: for a pseudo-expectation `Ẽ` of degree
`2 (s + 1)` with `rank Mₛ = rank Mₛ₊₁ = r`, there are `r` points and positive weights with
`Ẽ f = ∑ᵥ wᵥ f(v)` for every `f` of degree at most `2 (s + 1)`, and every function on the points is
the restriction of a polynomial of degree at most `s'` whenever `rank M_{s'} = r`. -/
theorem exists_atoms [Finite σ] {s : ℕ} (E : PseudoExpectation σ (2 * (s + 1)))
    (hflat : E.momentRank s = E.momentRank (s + 1)) :
    ∃ (S : Finset (σ → ℝ)) (w : (σ → ℝ) → ℝ), S.card = E.momentRank (s + 1) ∧
      (∀ v ∈ S, 0 < w v) ∧
      (∀ f : MvPolynomial σ ℝ, f.totalDegree ≤ 2 * (s + 1) → E f = ∑ v ∈ S, w v * eval v f) ∧
      ∀ s' ≤ s + 1, E.momentRank s' = E.momentRank (s + 1) → ∀ a : (σ → ℝ) → ℝ,
        ∃ g : MvPolynomial σ ℝ, g.totalDegree ≤ s' ∧ ∀ v ∈ S, eval v g = a v := by
  obtain ⟨c, hc, h1⟩ := exists_sum_eigen E hflat
  exact ⟨c.support, fun v ↦ inner ℝ (c v) (c v), card_support hc h1,
    fun v hv ↦ inner_self_pos hv, fun f hf ↦ apply_eq_sum hc h1 f hf,
    fun s' hs' hr a ↦ exists_eval_eq hc h1 hs' hr a⟩

end SoS.FlatExtension
