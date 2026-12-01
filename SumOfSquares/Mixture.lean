module

public import SumOfSquares.Covariance

/-!
# Mixtures of pseudo-expectations

* **Mixtures of two** (`SoS.PseudoExpectation.mix`): `(1 - t) Ẽ + t Ẽ'` for `0 ≤ t ≤ 1`, which
  satisfies every system both satisfy (`SoS.PseudoExpectation.Satisfies.mix`), and up to
  `(1 - t) η + t η'` a system they satisfy up to `η` and `η'`
  (`SoS.PseudoExpectation.ApproxSatisfies.mix`).
* **Symmetrization** (`SoS.PseudoExpectation.symmetrize`): for a finite group `G` acting on the
  polynomials by algebra automorphisms `ρ g` that map every indeterminate to a polynomial of degree
  at most `1`, such as the permutations and the sign changes of the indeterminates, the average
  `|G|⁻¹ ∑_{g ∈ G} Ẽ (ρ g f)`. It is invariant (`SoS.PseudoExpectation.symmetrize_apply_map`),
  agrees with `Ẽ` on invariant polynomials
  (`SoS.PseudoExpectation.symmetrize_apply_of_forall_map_eq`), and satisfies every system `A` that
  `Ẽ` satisfies with `A[ρ g] ⊆ A` for every `g` (`SoS.PseudoExpectation.Satisfies.symmetrize`).
* **Finite mixtures** (`SoS.PseudoExpectation.Mixture L A ℓ'`): weights `pᵢ ≥ 0` with `∑ pᵢ = 1`
  and pseudo-expectations `Lᵢ` of degree `ℓ'` that satisfy the system `A`, with
  `∑ pᵢ Lᵢ f = L f` for `deg f ≤ ℓ'`. They restrict to lower degrees (`Mixture.mono`), compose
  with product weights (`Mixture.exists_comp`), average the mean and the second moment
  (`Mixture.mean_eq`, `Mixture.secondMoment_eq`), split the covariance into within and between
  parts (`Mixture.cov_eq`), and do not increase the variance on average
  (`Mixture.sum_mul_var_le`).
* **Partitions** (`SoS.PseudoExpectation.exists_mixture_of_partition`): sums of squares `r_j` of
  degree `≤ a` with `∑ⱼ L (r_j g) = L g` for `deg g ≤ ℓ'`, whose zero weights `L r_j = 0` have
  `L (r_j g) = 0`, give a mixture of degree `ℓ'` for `a + ℓ' ≤ ℓ`, with weights `L r_j` and
  children `f ↦ L (r_j f) / L r_j`, over the `j` with `L r_j > 0`.

**Proof sketch.** Symmetrization: each `f ↦ Ẽ (ρ g f)` is a substitution of degree `1`
(`SoS.PseudoExpectation.subst`), which satisfies `A` as `Ẽ` satisfies `A[ρ g] ⊆ A`, and the
conditions of satisfaction are kept by averages. Partitions: the children
are reweightings (`SoS.PseudoExpectation.reweight`), which satisfy the systems `L` satisfies, and
the zero weights drop out. The moment identities are linearity, and
`∑ pᵢ yᵢ² - (∑ pᵢ yᵢ)² = ∑ pᵢ (yᵢ - ȳ)² ≥ 0`.

## References

* [B. Barak, F. G. S. L. Brandão, A. W. Harrow, J. A. Kelner, D. Steurer, and Y. Zhou,
  *Hypercontractivity, sum-of-squares proofs, and their applications*][BBHKSZ12]
* [K. Gatermann and P. A. Parrilo, *Symmetry groups, semidefinite programs, and sums of
  squares*][GP04]
* [S. B. Hopkins and J. Li, *Mixture models, robustness, and sum of squares proofs*][HL18]
* [M. Laurent, *Sums of squares, moment matrices and optimization over polynomials*][Lau09]
-/

@[expose] public section

namespace SoS.PseudoExpectation

open MvPolynomial Finset Matrix

variable {σ : Type*} {ℓ : ℕ}

/-! ### Two pseudo-expectations -/

/-- The mixture `(1 - t) Ẽ + t Ẽ'`, for `0 ≤ t ≤ 1`. -/
noncomputable def mix (E E' : PseudoExpectation σ ℓ) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    PseudoExpectation σ ℓ where
  toLinearMap := (1 - t) • E.toLinearMap + t • E'.toLinearMap
  map_one' := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [E.map_one', E'.map_one']
    ring
  isPosSemidef :=
    (E.isPosSemidef.smul (sub_nonneg.2 h1)).add (E'.isPosSemidef.smul h0)

@[simp] theorem mix_apply (E E' : PseudoExpectation σ ℓ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (f : MvPolynomial σ ℝ) : mix E E' t h0 h1 f = (1 - t) * E f + t * E' f := rfl

/-- A mixture of pseudo-expectations satisfying a system satisfies it.

Known; the pseudo-expectations of a given degree form a convex set [BBHKSZ12, §3, after Definition
3.2], and so do the pseudo-distributions that satisfy a system [HL18, §2.1]. -/
theorem Satisfies.mix {A : System σ} {E E' : PseudoExpectation σ ℓ} (hE : E.Satisfies A)
    (hE' : E'.Satisfies A) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (mix E E' t h0 h1).Satisfies A := by
  have h1t : 0 ≤ 1 - t := by linarith
  refine ⟨fun S hS s hs hd ↦ ?_, fun h hh r hd ↦ ?_⟩
  · rw [mix_apply]
    exact add_nonneg (mul_nonneg h1t (hE.1 S hS s hs hd)) (mul_nonneg h0 (hE'.1 S hS s hs hd))
  · rw [mix_apply, hE.2 h hh r hd, hE'.2 h hh r hd]
    ring

/-- A mixture satisfies a system up to the mixture of the errors.

No SoS source found; for satisfaction up to an error, the conditions are linear in `Ẽ` for a fixed
error, so the mixture satisfies the system up to the weighted average of the two errors. -/
theorem ApproxSatisfies.mix {A : System σ} {E E' : PseudoExpectation σ ℓ} {η η' : ℝ}
    (hE : E.ApproxSatisfies A η) (hE' : E'.ApproxSatisfies A η') {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : (mix E E' t h0 h1).ApproxSatisfies A ((1 - t) * η + t * η') := by
  have h1t : 0 ≤ 1 - t := by linarith
  refine ⟨fun S hS s hs hd ↦ ?_, fun h hh r hd ↦ ?_⟩
  · rw [mix_apply]
    have e1 := mul_le_mul_of_nonneg_left (hE.1 S hS s hs hd) h1t
    have e2 := mul_le_mul_of_nonneg_left (hE'.1 S hS s hs hd) h0
    nlinarith
  · rw [mix_apply]
    have e1 := mul_le_mul_of_nonneg_left (hE.2 h hh r hd) h1t
    have e2 := mul_le_mul_of_nonneg_left (hE'.2 h hh r hd) h0
    calc |(1 - t) * E (r * h) + t * E' (r * h)|
        ≤ (1 - t) * |E (r * h)| + t * |E' (r * h)| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg h1t, abs_of_nonneg h0]
      _ ≤ (1 - t) * (η * coeffNorm r * coeffNorm h) + t * (η' * coeffNorm r * coeffNorm h) :=
          add_le_add e1 e2
      _ = ((1 - t) * η + t * η') * coeffNorm r * coeffNorm h := by ring

/-! ### Symmetrization -/

section Symmetrize

variable {G : Type*} [Group G] [Fintype G]

variable (E : PseudoExpectation σ ℓ)

/-- **Symmetrization** over a finite group `G` that acts on the polynomials by algebra
automorphisms `ρ g`, each mapping every indeterminate to a polynomial of degree at most `1`, such
as the permutations and the sign changes of the indeterminates: `f ↦ |G|⁻¹ ∑_{g ∈ G} Ẽ (ρ g f)`,
a pseudo-expectation of degree `ℓ`. -/
noncomputable def symmetrize (ρ : G →* (MvPolynomial σ ℝ ≃ₐ[ℝ] MvPolynomial σ ℝ))
    (hρ : ∀ g i, (ρ g (X i)).totalDegree ≤ 1) : PseudoExpectation σ ℓ where
  toLinearMap := (Fintype.card G : ℝ)⁻¹ • ∑ g, E.toLinearMap ∘ₗ (ρ g).toLinearMap
  map_one' := by
    rw [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, _root_.map_one, E.map_one',
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  isPosSemidef f hf := by
    rw [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun g _ ↦ ?_)
    rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, _root_.map_mul]
    exact E.isPosSemidef _ ((Nat.mul_le_mul_left 2
      ((totalDegree_algHom_apply_le (ρ g).toAlgHom (hρ g) f).trans_eq (mul_one _))).trans hf)

variable {ρ : G →* (MvPolynomial σ ℝ ≃ₐ[ℝ] MvPolynomial σ ℝ)}
  {hρ : ∀ g i, (ρ g (X i)).totalDegree ≤ 1}

/-- The symmetrization is the average `|G|⁻¹ ∑_{g ∈ G} Ẽ (ρ g f)`. -/
theorem symmetrize_apply (f : MvPolynomial σ ℝ) :
    E.symmetrize ρ hρ f = (Fintype.card G : ℝ)⁻¹ * ∑ g, E (ρ g f) := by
  change ((Fintype.card G : ℝ)⁻¹ • ∑ g, E.toLinearMap ∘ₗ (ρ g).toLinearMap) f = _
  rw [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  rfl

/-- The symmetrization is invariant: `Ẽ_G (ρ h f) = Ẽ_G f`. -/
theorem symmetrize_apply_map (h : G) (f : MvPolynomial σ ℝ) :
    E.symmetrize ρ hρ (ρ h f) = E.symmetrize ρ hρ f := by
  rw [symmetrize_apply, symmetrize_apply]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g ↦ by
    rw [Equiv.coe_mulRight, map_mul, AlgEquiv.mul_apply]

/-- The symmetrization agrees with `Ẽ` on invariant polynomials. -/
theorem symmetrize_apply_of_forall_map_eq {f : MvPolynomial σ ℝ} (hf : ∀ g, ρ g f = f) :
    E.symmetrize ρ hρ f = E f := by
  simp [symmetrize_apply, hf, Finset.card_univ]

variable {E}

/-- **Symmetrization**: if `Ẽ` satisfies a system `A` that the substitutions `ρ g` map into itself,
`A[ρ g] ⊆ A`, then so does its symmetrization.

Known; for the permutations and the sign changes of the coordinates, as a case of [GP04, proof of
Theorem 3.3] and [Lau09, §8.3] (the average, over a finite group of orthogonal maps that leaves a
semidefinite program invariant, of a feasible solution is feasible, invariant, and of the same
value); here for every finite group of changes of variables of degree at most `1`. -/
theorem Satisfies.symmetrize {A : System σ} (hE : E.Satisfies A)
    (hA : ∀ g, A.map (fun i ↦ ρ g (X i)) ⊆ A) : (E.symmetrize ρ hρ).Satisfies A := by
  have hsub : ∀ g, (E.subst (fun i ↦ ρ g (X i)) (hρ g) (one_mul ℓ).le).Satisfies A := fun g ↦
    (hE.of_subset (hA g)).subst
  have happ : ∀ g f, E (ρ g f) =
      E.subst (fun i ↦ ρ g (X i)) (hρ g) (one_mul ℓ).le f := fun g f ↦ by
    rw [subst_apply]
    exact congrArg E (DFunLike.congr_fun (aeval_unique (ρ g).toAlgHom) f)
  refine ⟨fun S hS s hs hd ↦ ?_, fun h hh r hd ↦ ?_⟩
  · rw [symmetrize_apply]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun g _ ↦ by
      rw [happ]; exact (hsub g).1 S hS s hs hd)
  · rw [symmetrize_apply, Finset.sum_eq_zero fun g _ ↦ by rw [happ]; exact (hsub g).2 h hh r hd,
      mul_zero]

end Symmetrize

/-! ### Finite mixtures -/

variable (L : PseudoExpectation σ ℓ)

/-- A **mixture decomposition** of `L` at degree `ℓ'` with children satisfying the system `A`:
weights `p i ≥ 0` with `∑ p i = 1` and pseudo-expectations `child i` of degree `ℓ'` that satisfy
`A`, with `∑ p i (child i) f = L f` for every `f` of degree at most `ℓ'`. -/
structure Mixture (A : System σ) (ℓ' : ℕ) where
  /-- The number of children. -/
  n : ℕ
  /-- The weights. -/
  p : Fin n → ℝ
  /-- The children. -/
  child : Fin n → PseudoExpectation σ ℓ'
  /-- The weights are nonnegative. -/
  p_nonneg : ∀ i, 0 ≤ p i
  /-- The weights sum to one. -/
  sum_p : ∑ i, p i = 1
  /-- The children satisfy the system. -/
  satisfies : ∀ i, (child i).Satisfies A
  /-- The children average to `L` in degree at most `ℓ'`. -/
  sum_mul_apply : ∀ f : MvPolynomial σ ℝ, f.totalDegree ≤ ℓ' → ∑ i, p i * child i f = L f

namespace Mixture

variable {L} {A : System σ} {ℓ' ℓ'' : ℕ}

/-- The trivial mixture: `L` itself, restricted to degree `ℓ' ≤ ℓ`. -/
def single (hL : L.Satisfies A) (h : ℓ' ≤ ℓ) : L.Mixture A ℓ' where
  n := 1
  p _ := 1
  child _ := L.mono h
  p_nonneg _ := zero_le_one
  sum_p := by simp
  satisfies _ := hL.mono h
  sum_mul_apply f _ := by simp

/-- A mixture at degree `ℓ'` is one at every lower degree. -/
def mono (Q : L.Mixture A ℓ') (h : ℓ'' ≤ ℓ') : L.Mixture A ℓ'' where
  n := Q.n
  p := Q.p
  child i := (Q.child i).mono h
  p_nonneg := Q.p_nonneg
  sum_p := Q.sum_p
  satisfies i := (Q.satisfies i).mono h
  sum_mul_apply f hf := Q.sum_mul_apply f (hf.trans h)

@[simp] theorem single_n (hL : L.Satisfies A) (h : ℓ' ≤ ℓ) : (single hL h).n = 1 := rfl

@[simp] theorem single_p (hL : L.Satisfies A) (h : ℓ' ≤ ℓ) (i : Fin 1) :
    (single hL h).p i = 1 := rfl

@[simp] theorem single_child (hL : L.Satisfies A) (h : ℓ' ≤ ℓ) (i : Fin 1) :
    (single hL h).child i = L.mono h := rfl

@[simp] theorem mono_n (Q : L.Mixture A ℓ') (h : ℓ'' ≤ ℓ') : (Q.mono h).n = Q.n := rfl

@[simp] theorem mono_p (Q : L.Mixture A ℓ') (h : ℓ'' ≤ ℓ') : (Q.mono h).p = Q.p := rfl

@[simp] theorem mono_child (Q : L.Mixture A ℓ') (h : ℓ'' ≤ ℓ') (i : Fin Q.n) :
    (Q.mono h).child i = (Q.child i).mono h := rfl

/-- **Composition**: mixtures `R i` of the children of `Q` give a mixture of `L`, whose children
are those of the `R i` with the product weights. -/
theorem exists_comp (Q : L.Mixture A ℓ') (R : ∀ i, (Q.child i).Mixture A ℓ'') (h : ℓ'' ≤ ℓ') :
    ∃ (T : L.Mixture A ℓ'') (e : Fin T.n ≃ (i : Fin Q.n) × Fin (R i).n), ∀ x,
      T.p x = Q.p (e x).1 * (R (e x).1).p (e x).2 ∧ T.child x = (R (e x).1).child (e x).2 := by
  let e : Fin (∑ i, (R i).n) ≃ (i : Fin Q.n) × Fin (R i).n := finSigmaFinEquiv.symm
  have hsum : ∀ g : (i : Fin Q.n) × Fin (R i).n → ℝ, ∑ x, g (e x) = ∑ i, ∑ j, g ⟨i, j⟩ :=
    fun g ↦ by rw [e.sum_comp g, Fintype.sum_sigma]
  refine ⟨⟨∑ i, (R i).n, fun x ↦ Q.p (e x).1 * (R (e x).1).p (e x).2,
    fun x ↦ (R (e x).1).child (e x).2, fun x ↦ mul_nonneg (Q.p_nonneg _) ((R _).p_nonneg _), ?_,
    fun x ↦ (R _).satisfies _, fun f hf ↦ ?_⟩, e, fun x ↦ ⟨rfl, rfl⟩⟩
  · refine (hsum fun y ↦ Q.p y.1 * (R y.1).p y.2).trans ?_
    simp only [← mul_sum, Mixture.sum_p, mul_one]
  · refine (hsum fun y ↦ Q.p y.1 * (R y.1).p y.2 * (R y.1).child y.2 f).trans ?_
    simp only [mul_assoc, ← mul_sum]
    rw [← Q.sum_mul_apply f (hf.trans h)]
    exact sum_congr rfl fun i _ ↦ by rw [(R i).sum_mul_apply f hf]

/-- The mean of `L` is the average of the means of the children. -/
theorem mean_eq (Q : L.Mixture A ℓ') (h : 1 ≤ ℓ') :
    L.mean = ∑ i, Q.p i • (Q.child i).mean := by
  funext a
  rw [Finset.sum_apply]
  exact (Q.sum_mul_apply (X a) ((totalDegree_X a).le.trans h)).symm

/-- The second moment of `L` is the average of those of the children. -/
theorem secondMoment_eq (Q : L.Mixture A ℓ') (h : 2 ≤ ℓ') :
    L.secondMoment = ∑ i, Q.p i • (Q.child i).secondMoment := by
  ext a b
  rw [Matrix.sum_apply]
  exact (Q.sum_mul_apply (X a * X b)
    ((totalDegree_mul_le_of_le (totalDegree_X a).le (totalDegree_X b).le).trans h)).symm

/-- **Total covariance**: `Σ = ∑ pᵢ Σᵢ + ∑ pᵢ (μᵢ - μ)(μᵢ - μ)ᵀ`. -/
theorem cov_eq (Q : L.Mixture A ℓ') (h : 2 ≤ ℓ') :
    L.cov = ∑ i, Q.p i • ((Q.child i).cov +
      vecMulVec ((Q.child i).mean - L.mean) ((Q.child i).mean - L.mean)) := by
  ext a b
  have hM := congrFun (congrFun (Q.secondMoment_eq h) a) b
  have hμa := congrFun (Q.mean_eq (by omega)) a
  have hμb := congrFun (Q.mean_eq (by omega)) b
  simp only [Matrix.sum_apply, Finset.sum_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    at hM hμa hμb
  simp only [cov, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.vecMulVec_apply,
    Pi.sub_apply, smul_eq_mul]
  have e : ∀ i, Q.p i * ((Q.child i).secondMoment a b - (Q.child i).mean a * (Q.child i).mean b
      + ((Q.child i).mean a - L.mean a) * ((Q.child i).mean b - L.mean b)) =
      Q.p i * (Q.child i).secondMoment a b - Q.p i * (Q.child i).mean a * L.mean b -
        L.mean a * (Q.p i * (Q.child i).mean b) + Q.p i * (L.mean a * L.mean b) :=
    fun i ↦ by ring
  rw [sum_congr rfl fun i _ ↦ e i, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
    ← sum_mul, ← mul_sum, ← sum_mul, ← hM, ← hμa, ← hμb, Q.sum_p]
  ring

/-- **Total variance**: `∑ pᵢ Var_{Lᵢ} f ≤ Var_L f` for `2 deg f ≤ ℓ'`. -/
theorem sum_mul_var_le (Q : L.Mixture A ℓ') {f : MvPolynomial σ ℝ}
    (hf : 2 * f.totalDegree ≤ ℓ') : ∑ i, Q.p i * (Q.child i).var f ≤ L.var f := by
  have h1 := Q.sum_mul_apply (f ^ 2) ((totalDegree_pow_le_of_le 2 le_rfl).trans hf)
  have h2 := Q.sum_mul_apply f (by omega)
  have h3 : 0 ≤ ∑ i, Q.p i * ((Q.child i) f - L f) ^ 2 :=
    sum_nonneg fun i _ ↦ mul_nonneg (Q.p_nonneg i) (sq_nonneg _)
  have h4 : ∑ i, Q.p i * ((Q.child i) f - L f) ^ 2 = ∑ i, Q.p i * (Q.child i) f ^ 2 -
      2 * L f * ∑ i, Q.p i * (Q.child i) f + L f ^ 2 * ∑ i, Q.p i := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  have h5 : ∑ i, Q.p i * (Q.child i).var f =
      ∑ i, Q.p i * (Q.child i) (f ^ 2) - ∑ i, Q.p i * (Q.child i) f ^ 2 := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by rw [var]; ring
  rw [h5, h1, var]
  rw [h4, h2, Q.sum_p] at h3
  linarith

end Mixture

variable {L}

/-! ### Partitions -/

/-- **Partitions**: sums of squares `r j` of degree at most `a` that partition `L` in degree `ℓ'`,
`∑ⱼ L (r j g) = L g` for `deg g ≤ ℓ'`, and whose zero weights `L (r j) = 0` have `L (r j g) = 0`
for `deg g ≤ ℓ'`, give a mixture of degree `ℓ'` for `a + ℓ' ≤ ℓ`, with children satisfying every
system `L` satisfies, indexed by the `j` with `L (r j) > 0`, with weights `L (r j)` and children
`f ↦ L (r j f) / L (r j)`. -/
theorem exists_mixture_of_partition {A : System σ} (hL : L.Satisfies A) {κ : Type*} [Fintype κ]
    {r : κ → MvPolynomial σ ℝ} (hr : ∀ j, IsSumSq (r j)) {a ℓ' : ℕ}
    (hra : ∀ j, (r j).totalDegree ≤ a) (hℓ : a + ℓ' ≤ ℓ)
    (hsum : ∀ g : MvPolynomial σ ℝ, g.totalDegree ≤ ℓ' → ∑ j, L (r j * g) = L g)
    (h0 : ∀ j, L (r j) = 0 → ∀ g : MvPolynomial σ ℝ, g.totalDegree ≤ ℓ' → L (r j * g) = 0) :
    ∃ (Q : L.Mixture A ℓ') (e : Fin Q.n ≃ {j // 0 < L (r j)}), ∀ x,
      Q.p x = L (r (e x)) ∧ ∀ f, Q.child x f = L (r (e x) * f) / L (r (e x)) := by
  classical
  have haℓ : a ≤ ℓ := by omega
  let e : Fin (Fintype.card {j // 0 < L (r j)}) ≃ {j // 0 < L (r j)} :=
    (Fintype.equivFin _).symm
  have hsub : ∀ g, g.totalDegree ≤ ℓ' → ∑ x, L (r (e x) * g) = L g := by
    intro g hg
    rw [e.sum_comp (fun j ↦ L (r j * g)), ← hsum g hg,
      ← Fintype.sum_subtype_add_sum_subtype (fun j ↦ 0 < L (r j)) (fun j ↦ L (r j * g)),
      left_eq_add]
    exact sum_eq_zero fun j _ ↦ h0 j
      (le_antisymm (not_lt.1 j.property) (L.nonneg_of_isSumSq (hr j) ((hra j).trans haℓ))) g hg
  refine ⟨⟨Fintype.card {j // 0 < L (r j)}, fun x ↦ L (r (e x)),
    fun x ↦
      (L.reweight a (r (e x)) (hr _) (hra _) haℓ (e x).property.ne').mono (by omega : ℓ' ≤ ℓ - a),
    fun x ↦ (e x).property.le, ?_, fun x ↦ hL.reweight.mono _, fun f hf ↦ ?_⟩, e,
    fun x ↦ ⟨rfl, fun f ↦ by simp⟩⟩
  · simpa using hsub 1 (by simp)
  · simp only [mono_apply, reweight_apply]
    rw [← hsub f hf]
    exact sum_congr rfl fun x _ ↦ mul_div_cancel₀ _ (e x).property.ne'

end SoS.PseudoExpectation
