module

public import SumOfSquares.FlatExtension.Atoms
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# The flat extension theorem

Let `Ẽ` be a pseudo-expectation of degree `ℓ ≥ 2t` in finitely many indeterminates, and `Mₛ` its
moment matrix in degree `s` (`SoS.PseudoExpectation.momentRank`).

* **The flat extension theorem** (`SoS.PseudoExpectation.exists_atoms_of_momentRank_eq`): if
  `rank Mₜ₋₁ = rank Mₜ = r`, `t ≥ 1`, then there are `r` points `v` and positive weights `wᵥ`
  summing to `1` with `Ẽ f = ∑ᵥ wᵥ f(v)` for every `f` of degree at most `2t`; the points are the
  common real zeros of the `f` of degree at most `t` with `Ẽ (f²) = 0`, and every measure that
  agrees with `Ẽ` in degree `2t` is concentrated on them, with the weights `wᵥ`. Conversely, a
  distribution on `r ≤ s + 1` points has `rank Mₛ = r` (`SoS.PseudoExpectation.momentRank_eq_card`),
  by Lagrange interpolation in degree `r - 1` (`MvPolynomial.exists_eval_eq_ite`).
* **With constraints** (`SoS.PseudoExpectation.exists_solutions_of_momentRank_eq`): for a system `A`
  with constraints of degree at most `2d`, if `Ẽ (p f²) ≥ 0` and `Ẽ (r h) = 0` in degree `2s` and
  `rank Mₛ₋d = rank Mₛ`, the points are solutions of `A`: `Ẽ (p gᵥ²) = wᵥ p(v)` for the indicator
  `gᵥ` of `v` on the points, of degree at most `s - d`.
* **The optimality certificate** (`SoS.PseudoExpectation.exists_minimizers_of_momentRank_eq`): if
  moreover `Ẽ g ≤ g(x)` for every solution `x`, every point minimizes `g` over the solutions, with
  `g(v) = Ẽ g`.

**Proof.** `SoS.FlatExtension.exists_atoms`: the multiplication operators on the quotient of the
polynomials of degree at most `t` by the kernel of `Mₜ` are symmetric and commute, and the joint
eigenvalues of the components of `[1]` are the points. For a point `x` outside, a polynomial of
degree at most `t` that vanishes at the points and not at `x` is
`1 - ∑ᵥ gᵥ (xᵢᵥ - x_{iᵥ})/(v_{iᵥ} - x_{iᵥ})`, with `gᵥ` of degree at most `t - 1` the indicator of
`v` on the points (interpolation in degree `t - 1`, by flatness) and `v_{iᵥ} ≠ x_{iᵥ}`.

## References

* [R. E. Curto and L. A. Fialkow, *Solution of the truncated complex moment problem for flat
  data*][CF96]
* [R. E. Curto and L. A. Fialkow, *Truncated `K`-moment problems in several variables*][CF05]
* [D. Henrion and J.-B. Lasserre, *Detecting global optimality and extracting solutions in
  GloptiPoly*][HL05]
* [M. Laurent, *Sums of squares, moment matrices and optimization over polynomials*][Lau09]
* [M. Laurent and B. Mourrain, *A generalized flat extension theorem for moment matrices*][LM09]
* [J. Nie, *Certifying convergence of Lasserre's hierarchy via flat truncation*][Nie13]
-/

@[expose] public section

namespace SoS.PseudoExpectation

open MvPolynomial MeasureTheory

variable {σ : Type*} [Finite σ] {ℓ : ℕ}

/-- The atoms of a flat moment matrix, with interpolation on them in every degree of the same
rank. -/
private theorem exists_atoms_aux (E : PseudoExpectation σ ℓ) {t : ℕ} (ht : 1 ≤ t)
    (hℓ : 2 * t ≤ ℓ) (hflat : E.momentRank (t - 1) = E.momentRank t) :
    ∃ (S : Finset (σ → ℝ)) (w : (σ → ℝ) → ℝ), S.card = E.momentRank t ∧ (∀ v ∈ S, 0 < w v) ∧
      (∀ f : MvPolynomial σ ℝ, f.totalDegree ≤ 2 * t → E f = ∑ v ∈ S, w v * eval v f) ∧
      ∀ s' ≤ t, E.momentRank s' = E.momentRank t → ∀ a : (σ → ℝ) → ℝ,
        ∃ g : MvPolynomial σ ℝ, g.totalDegree ≤ s' ∧ ∀ v ∈ S, eval v g = a v := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hflat
  exact FlatExtension.exists_atoms (E.mono hℓ) hflat

omit [Finite σ] in
/-- **Extraction**: for atoms `S` with positive weights representing `Ẽ` in degree `2t`, on which
every function is the restriction of a polynomial of degree at most `t - 1`, the points of `S` are
the common real zeros of the `f` of degree at most `t` with `Ẽ (f²) = 0`. -/
private theorem mem_iff_of_atoms (E : PseudoExpectation σ ℓ) {t : ℕ} (ht : 1 ≤ t)
    {S : Finset (σ → ℝ)} {w : (σ → ℝ) → ℝ} (hw : ∀ v ∈ S, 0 < w v)
    (hE : ∀ f : MvPolynomial σ ℝ, f.totalDegree ≤ 2 * t → E f = ∑ v ∈ S, w v * eval v f)
    (hint : ∀ a : (σ → ℝ) → ℝ, ∃ g : MvPolynomial σ ℝ, g.totalDegree ≤ t - 1 ∧
      ∀ v ∈ S, eval v g = a v) (x : σ → ℝ) :
    x ∈ S ↔ ∀ f : MvPolynomial σ ℝ, f.totalDegree ≤ t → E (f * f) = 0 → eval x f = 0 := by
  classical
  have hsum : ∑ v ∈ S, w v = 1 := by simpa using (hE 1 (by simp)).symm
  refine ⟨fun hx f hf h0 ↦ ?_, fun h ↦ ?_⟩
  · rw [hE _ ((totalDegree_mul _ _).trans (by omega))] at h0
    have := (Finset.sum_eq_zero_iff_of_nonneg fun u hu ↦ mul_nonneg (hw u hu).le
      (by rw [eval_mul]; exact mul_self_nonneg _)).1 h0 x hx
    rw [eval_mul] at this
    exact mul_self_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (hw x hx).ne')
  by_contra hx
  -- A polynomial of degree at most `t` that vanishes at the points and not at `x`.
  have hne : ∀ v ∈ S, ∃ i, v i ≠ x i := fun v hv ↦
    Function.ne_iff.1 fun hvx ↦ hx (hvx ▸ hv)
  have : Nonempty σ := by
    obtain ⟨v, hv⟩ : S.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [hsum]; exact one_ne_zero)
    exact ⟨(hne v hv).choose⟩
  choose! i hi using hne
  choose! g hg using fun v : σ → ℝ ↦ hint fun u ↦ if u = v then 1 else 0
  set f : MvPolynomial σ ℝ :=
    1 - ∑ v ∈ S, g v * (C (v (i v) - x (i v))⁻¹ * (X (i v) - C (x (i v))))
  have hdeg : f.totalDegree ≤ t := by
    refine (totalDegree_sub_le_of_le (m := t) (by simp) (totalDegree_finsetSum_le fun v _ ↦
      (totalDegree_mul _ _).trans ?_)).trans (max_self t).le
    have h₁ := (hg v).1
    have h₂ : (C (v (i v) - x (i v))⁻¹ * (X (i v) - C (x (i v))) : MvPolynomial σ ℝ).totalDegree
        ≤ 1 := (totalDegree_C_mul_le' _ _).trans ((totalDegree_sub_le_of_le
          (totalDegree_X (i v)).le ((totalDegree_C _).le.trans zero_le_one)).trans (max_self 1).le)
    omega
  have hf0 : ∀ u ∈ S, eval u f = 0 := fun u hu ↦ by
    simp only [f, eval_sub, _root_.map_one, map_sum, eval_mul, eval_C, eval_X, (hg _).2 u hu]
    rw [Finset.sum_eq_single u (fun v _ hvu ↦ by simp [Ne.symm hvu]) (fun h ↦ absurd hu h)]
    simp [inv_mul_cancel₀ (sub_ne_zero.2 (hi u hu))]
  have hfx : eval x f = 1 := by
    simp [f]
  have hff : E (f * f) = 0 := by
    rw [hE _ ((totalDegree_mul _ _).trans (by omega))]
    exact Finset.sum_eq_zero fun u hu ↦ by rw [eval_mul, hf0 u hu, zero_mul, mul_zero]
  exact one_ne_zero (hfx ▸ h f hdeg hff)

/-- **Uniqueness**: a measure representing `Ẽ` in degree `2t` is concentrated on the atoms, with
the same weights. It is concentrated on the common zeros of a basis of the kernel of `Mₜ`, as
`∫ q² = Ẽ (q²) = 0` for `q` in the kernel; the weight of `v` is `∫ gᵥ = Ẽ gᵥ = wᵥ` for the indicator
`gᵥ` of `v` on the atoms. -/
private theorem measure_eq_of_atoms (E : PseudoExpectation σ ℓ) {t : ℕ} (hℓ : 2 * t ≤ ℓ)
    {S : Finset (σ → ℝ)} {w : (σ → ℝ) → ℝ}
    (hE : ∀ f : MvPolynomial σ ℝ, f.totalDegree ≤ 2 * t → E f = ∑ v ∈ S, w v * eval v f)
    (hint : ∀ a : (σ → ℝ) → ℝ, ∃ g : MvPolynomial σ ℝ, g.totalDegree ≤ t ∧
      ∀ v ∈ S, eval v g = a v)
    (hext : ∀ x : σ → ℝ, x ∈ S ↔
      ∀ f : MvPolynomial σ ℝ, f.totalDegree ≤ t → E (f * f) = 0 → eval x f = 0)
    {ν : Measure (σ → ℝ)} (hν : ∀ f : MvPolynomial σ ℝ, f.totalDegree ≤ 2 * t →
      Integrable (fun x ↦ eval x f) ν ∧ E f = ∫ x, eval x f ∂ν) :
    ν (↑S)ᶜ = 0 ∧ ∀ v ∈ S, ν.real {v} = w v := by
  classical
  let b := Module.finBasis ℝ (E.momentKernel t)
  let q : Fin _ → MvPolynomial σ ℝ := fun j ↦ ((b j : restrictTotalDegree σ ℝ t) : MvPolynomial σ ℝ)
  have hq : ∀ j, ν {x | eval x (q j) ≠ 0} = 0 := fun j ↦ by
    have hqj : (q j).totalDegree ≤ t := totalDegree_le_of_mem (b j : restrictTotalDegree σ ℝ t)
    have hdeg : (q j * q j).totalDegree ≤ 2 * t := (totalDegree_mul _ _).trans (by omega)
    obtain ⟨hi, he⟩ := hν _ hdeg
    have h0 : ∫ x, eval x (q j * q j) ∂ν = 0 := by
      rw [← he]
      exact (b j).property (b j : restrictTotalDegree σ ℝ t)
    have hae := (integral_eq_zero_iff_of_nonneg
      (fun x ↦ by simp only [Pi.zero_apply, eval_mul]; exact mul_self_nonneg _) hi).1 h0
    rw [Filter.EventuallyEq, ae_iff] at hae
    simpa [eval_mul] using hae
  have hcompl : ν (↑S)ᶜ = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null hq)
    by_contra hxu
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hxu
    refine hx ((hext x).2 fun f hf h0 ↦ ?_)
    have hF : (⟨f, (mem_restrictTotalDegree _ _ _).2 hf⟩ : restrictTotalDegree σ ℝ t) ∈
        E.momentKernel t := (mem_momentKernel_iff hℓ).2 h0
    have := congrArg (fun y : E.momentKernel t ↦
      eval x ((y : restrictTotalDegree σ ℝ t) : MvPolynomial σ ℝ)) (b.sum_repr ⟨_, hF⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, smul_eval] at this
    rw [← this]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [show eval x _ = eval x (q j) from rfl, hxu j, mul_zero]
  refine ⟨hcompl, fun v hv ↦ ?_⟩
  obtain ⟨g, hg, hgv⟩ := hint fun u ↦ if u = v then 1 else 0
  obtain ⟨hi, he⟩ := hν g (by omega)
  have hS : ∀ᵐ x ∂ν, x ∉ (↑S : Set (σ → ℝ)) → eval x g = 0 := by
    rw [ae_iff]
    exact measure_mono_null (fun x hx ↦ (not_imp.1 hx).1) hcompl
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hS,
    setIntegral_finset S hi.integrableOn, hE g (by omega),
    Finset.sum_eq_single v (fun u hu huv ↦ by simp [hgv u hu, huv]) (fun h ↦ absurd hv h),
    Finset.sum_eq_single v (fun u hu huv ↦ by simp [hgv u hu, huv]) (fun h ↦ absurd hv h)] at he
  simpa [hgv v hv] using he.symm

/-- **The flat extension theorem**: if `rank Mₜ₋₁ = rank Mₜ = r` for a pseudo-expectation `Ẽ` of
degree at least `2t`, `t ≥ 1`, then there are `r` points `v` and positive weights `wᵥ` summing to
`1` with `Ẽ f = ∑ᵥ wᵥ f(v)` for every `f` of degree at most `2t`. The points are the common real
zeros of the polynomials `f` of degree at most `t` with `Ẽ (f²) = 0`, and every measure `ν` under
which the polynomials of degree at most `2t` are integrable, with `Ẽ f = ∫ f dν`, is concentrated
on the points, with `ν {v} = wᵥ`.

Known; [CF05, Theorems 1.2 and 2.19] (a positive semidefinite `M(n)` with a flat extension
`M(n + 1)` has a unique representing measure, whose atoms, as many as the rank of `M(n)`, are the
common real zeros of the polynomials of degree at most `n + 1` in the kernel of `M(n + 1)`), after
the complex case [CF96, Theorem 7.8], see [Lau09, Theorem 5.29]; the proof here diagonalizes the
commuting multiplication operators of [LM09, Lemma 2.1]. -/
theorem exists_atoms_of_momentRank_eq (E : PseudoExpectation σ ℓ) {t : ℕ} (ht : 1 ≤ t)
    (hℓ : 2 * t ≤ ℓ) (hflat : E.momentRank (t - 1) = E.momentRank t) :
    ∃ (S : Finset (σ → ℝ)) (w : (σ → ℝ) → ℝ), S.card = E.momentRank t ∧ (∀ v ∈ S, 0 < w v) ∧
      ∑ v ∈ S, w v = 1 ∧
      (∀ f : MvPolynomial σ ℝ, f.totalDegree ≤ 2 * t → E f = ∑ v ∈ S, w v * eval v f) ∧
      (∀ x : σ → ℝ, x ∈ S ↔
        ∀ f : MvPolynomial σ ℝ, f.totalDegree ≤ t → E (f * f) = 0 → eval x f = 0) ∧
      ∀ ν : Measure (σ → ℝ), (∀ f : MvPolynomial σ ℝ, f.totalDegree ≤ 2 * t →
        Integrable (fun x ↦ eval x f) ν ∧ E f = ∫ x, eval x f ∂ν) →
        ν (↑S)ᶜ = 0 ∧ ∀ v ∈ S, ν.real {v} = w v := by
  obtain ⟨S, w, hcard, hw, hE, hint⟩ := exists_atoms_aux E ht hℓ hflat
  have hext := mem_iff_of_atoms E ht hw hE (hint (t - 1) (Nat.sub_le t 1) hflat)
  refine ⟨S, w, hcard, hw, by simpa using (hE 1 (by simp)).symm, hE, hext, fun ν hν ↦
    measure_eq_of_atoms E hℓ hE (fun a ↦ ?_) hext hν⟩
  obtain ⟨g, hg, hgv⟩ := hint (t - 1) (Nat.sub_le t 1) hflat a
  exact ⟨g, hg.trans (Nat.sub_le t 1), hgv⟩

/-- **Flat extension with constraints**: let `Ẽ` be a pseudo-expectation of degree at least `2s`,
and `A` a system whose constraints have degree at most `2d`, `1 ≤ d ≤ s`, with `Ẽ (p f²) ≥ 0` for
every inequality constraint `p` and `Ẽ (r h) = 0` for every equality constraint `h` in degree at
most `2s` (for example if `Ẽ` satisfies `A`). If `rank Mₛ₋d = rank Mₛ = r`, there are `r` points
`v`, solutions of `A`, and positive weights `wᵥ` summing to `1` with `Ẽ f = ∑ᵥ wᵥ f(v)` for every
`f` of degree at most `2s`.

Known; [CF05, Theorem 1.1] (a positive semidefinite `M(n)` with a flat extension `M(n + 1)` and
positive semidefinite localizing matrices `M_{qᵢ}(n + kᵢ)` has a representing measure in `K` with
as many atoms as the rank of `M(n)`), see [Lau09, Theorem 5.33], in the form with `M_{s-d}` and
`M_s` of equal rank of [Lau09, proof of Theorem 6.18]. -/
theorem exists_solutions_of_momentRank_eq (E : PseudoExpectation σ ℓ) {A : System σ} {s d : ℕ}
    (hd : 1 ≤ d) (hds : d ≤ s) (hℓ : 2 * s ≤ ℓ) (hA : ∀ p ∈ A.ineq, p.totalDegree ≤ 2 * d)
    (hA' : ∀ h ∈ A.eq, h.totalDegree ≤ 2 * d)
    (hineq : ∀ p ∈ A.ineq, ∀ f : MvPolynomial σ ℝ, 2 * f.totalDegree + p.totalDegree ≤ 2 * s →
      0 ≤ E (p * (f * f)))
    (heq : ∀ h ∈ A.eq, ∀ r : MvPolynomial σ ℝ, r.totalDegree + h.totalDegree ≤ 2 * s →
      E (r * h) = 0)
    (hflat : E.momentRank (s - d) = E.momentRank s) :
    ∃ (S : Finset (σ → ℝ)) (w : (σ → ℝ) → ℝ), S.card = E.momentRank s ∧ (∀ v ∈ S, 0 < w v) ∧
      ∑ v ∈ S, w v = 1 ∧
      (∀ f : MvPolynomial σ ℝ, f.totalDegree ≤ 2 * s → E f = ∑ v ∈ S, w v * eval v f) ∧
      ∀ v ∈ S, (∀ p ∈ A.ineq, 0 ≤ eval v p) ∧ ∀ h ∈ A.eq, eval v h = 0 := by
  classical
  have h₁ := momentRank_mono (E := E) (show 2 * (s - 1) ≤ ℓ by omega) (show s - d ≤ s - 1 by omega)
  have h₂ := momentRank_mono (E := E) hℓ (show s - 1 ≤ s by omega)
  obtain ⟨S, w, hcard, hw, hE, hint⟩ := exists_atoms_aux E (by omega) hℓ (by omega)
  have hsum : ∑ v ∈ S, w v = 1 := by simpa using (hE 1 (by simp)).symm
  choose! g hg using fun v : σ → ℝ ↦ hint (s - d) (Nat.sub_le s d) hflat
    fun u ↦ if u = v then 1 else 0
  -- `Ẽ (q g_v²) = w_v q(v)` for `q` of degree at most `2d`.
  have hloc : ∀ q : MvPolynomial σ ℝ, q.totalDegree ≤ 2 * d → ∀ v ∈ S,
      E (q * (g v * g v)) = w v * eval v q := fun q hq v hv ↦ by
    rw [hE _ ((totalDegree_mul _ _).trans ((add_le_add hq (totalDegree_mul _ _)).trans (by
      have := (hg v).1
      omega)))]
    rw [Finset.sum_eq_single v (fun u hu huv ↦ by simp [eval_mul, (hg v).2 u hu, huv])
      (fun h ↦ absurd hv h)]
    simp [eval_mul, (hg v).2 v hv]
  refine ⟨S, w, hcard, hw, hsum, hE, fun v hv ↦ ⟨fun p hp ↦ ?_, fun h hh ↦ ?_⟩⟩
  · have := hineq p hp (g v) (by have := (hg v).1; have := hA p hp; omega)
    rw [hloc p (hA p hp) v hv] at this
    exact nonneg_of_mul_nonneg_right (by linarith) (hw v hv)
  · have := heq h hh (g v * g v) ((add_le_add (totalDegree_mul _ _) (hA' h hh)).trans (by
      have := (hg v).1
      omega))
    rw [mul_comm, hloc h (hA' h hh) v hv] at this
    exact (mul_eq_zero.1 this).resolve_left (hw v hv).ne'

/-- **The optimality certificate**: under the hypotheses of
`SoS.PseudoExpectation.exists_solutions_of_momentRank_eq`, if moreover `Ẽ g ≤ g(x)` for every
solution `x` of `A`, as for `Ẽ` minimizing `Ẽ g` among the pseudo-expectations that satisfy `A`,
then every point is a solution at which `g` attains its minimum `Ẽ g` over the solutions.

Known; for the optimality certificate, [HL05, §2.1, condition (4)] (at an optimal solution of
Lasserre's relaxation of order `k`, equal ranks of `M_k` and `M_{k-d}` certify that the relaxation
is exact, and the atoms are global minimizers), see [Lau09, Theorem 6.18]; here under the weaker
hypothesis `Ẽ g ≤ g(x)` for every solution `x`. -/
theorem exists_minimizers_of_momentRank_eq (E : PseudoExpectation σ ℓ) {A : System σ} {s d : ℕ}
    (hd : 1 ≤ d) (hds : d ≤ s) (hℓ : 2 * s ≤ ℓ) (hA : ∀ p ∈ A.ineq, p.totalDegree ≤ 2 * d)
    (hA' : ∀ h ∈ A.eq, h.totalDegree ≤ 2 * d)
    (hineq : ∀ p ∈ A.ineq, ∀ f : MvPolynomial σ ℝ, 2 * f.totalDegree + p.totalDegree ≤ 2 * s →
      0 ≤ E (p * (f * f)))
    (heq : ∀ h ∈ A.eq, ∀ r : MvPolynomial σ ℝ, r.totalDegree + h.totalDegree ≤ 2 * s →
      E (r * h) = 0)
    (hflat : E.momentRank (s - d) = E.momentRank s) {g : MvPolynomial σ ℝ}
    (hg : g.totalDegree ≤ 2 * s)
    (hopt : ∀ x : σ → ℝ, (∀ p ∈ A.ineq, 0 ≤ eval x p) → (∀ h ∈ A.eq, eval x h = 0) →
      E g ≤ eval x g) :
    ∃ (S : Finset (σ → ℝ)) (w : (σ → ℝ) → ℝ), S.card = E.momentRank s ∧ (∀ v ∈ S, 0 < w v) ∧
      ∑ v ∈ S, w v = 1 ∧
      (∀ f : MvPolynomial σ ℝ, f.totalDegree ≤ 2 * s → E f = ∑ v ∈ S, w v * eval v f) ∧
      ∀ v ∈ S, ((∀ p ∈ A.ineq, 0 ≤ eval v p) ∧ ∀ h ∈ A.eq, eval v h = 0) ∧ eval v g = E g := by
  obtain ⟨S, w, hcard, hw, hsum, hE, hsol⟩ := exists_solutions_of_momentRank_eq E hd hds hℓ hA hA'
    hineq heq hflat
  have hle : ∀ v ∈ S, E g ≤ eval v g := fun v hv ↦ hopt v (hsol v hv).1 (hsol v hv).2
  have h0 : ∑ v ∈ S, w v * (eval v g - E g) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, ← hE g hg,
      sub_self]
  refine ⟨S, w, hcard, hw, hsum, hE, fun v hv ↦ ⟨hsol v hv, ?_⟩⟩
  have := (Finset.sum_eq_zero_iff_of_nonneg fun u hu ↦
    mul_nonneg (hw u hu).le (sub_nonneg.2 (hle u hu))).1 h0 v hv
  linarith [(mul_eq_zero.1 this).resolve_left (hw v hv).ne']

omit [Finite σ] in
/-- **Finitely atomic pseudo-expectations are flat**: if `Ẽ f = ∑ᵥ wᵥ f(v)` for every `f` of
degree at most `2s`, over a set `S` of at most `s + 1` points with positive weights, then
`rank Mₛ = |S|`. So a distribution on `r ≤ t` points has `rank Mₜ₋₁ = rank Mₜ = r`.

Known; for the converse, [CF05, Theorem 2.19] (a measure with as many atoms as the rank of `M(n)`
gives a flat extension `M(n + 1)`) and [Nie13, proof of Proposition 3.1] (a measure on `ℓ` points
has `M_{ℓ-1}` and `M_s` of equal rank for `s ≥ ℓ`); here the rank of `M_s` is the number of points
once it is at most `s + 1`. -/
theorem momentRank_eq_card (E : PseudoExpectation σ ℓ) {s : ℕ} (hℓ : 2 * s ≤ ℓ)
    {S : Finset (σ → ℝ)} {w : (σ → ℝ) → ℝ} (hw : ∀ v ∈ S, 0 < w v)
    (hE : ∀ f : MvPolynomial σ ℝ, f.totalDegree ≤ 2 * s → E f = ∑ v ∈ S, w v * eval v f)
    (hS : S.card ≤ s + 1) : E.momentRank s = S.card := by
  classical
  let ev : restrictTotalDegree σ ℝ s →ₗ[ℝ] S → ℝ :=
    { toFun f v := eval (v : σ → ℝ) (f : MvPolynomial σ ℝ)
      map_add' f g := funext fun v ↦ by simp
      map_smul' c f := funext fun v ↦ by simp }
  have hsurj : Function.Surjective ev := fun a ↦ by
    choose! L hL using fun v (hv : v ∈ S) ↦ exists_eval_eq_ite S hv
    refine ⟨⟨∑ v ∈ S.attach, C (a v) * L v, (mem_restrictTotalDegree _ _ _).2
      (totalDegree_finsetSum_le fun v _ ↦ (totalDegree_C_mul_le' _ _).trans
        ((hL v v.property).1.trans (by omega)))⟩, funext fun u ↦ ?_⟩
    change eval (u : σ → ℝ) (∑ v ∈ S.attach, C (a v) * L v) = a u
    rw [map_sum, Finset.sum_eq_single u (fun v _ hvu ↦ by
      simp [eval_mul, (hL v v.property).2 u u.property, Subtype.coe_injective.ne hvu.symm])
      (fun h ↦ absurd (Finset.mem_attach _ u) h)]
    simp [eval_mul, (hL u u.property).2 u u.property]
  have hker : E.momentKernel s = LinearMap.ker ev := by
    ext f
    rw [mem_momentKernel_iff hℓ, LinearMap.mem_ker, hE _ ((totalDegree_mul _ _).trans (by
      have := totalDegree_le_of_mem f
      omega)), Finset.sum_eq_zero_iff_of_nonneg fun v hv ↦ mul_nonneg (hw v hv).le
        (by rw [eval_mul]; exact mul_self_nonneg _)]
    constructor
    · intro h
      exact funext fun v ↦ by
        have := h v v.property
        rw [eval_mul] at this
        exact mul_self_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (hw v v.property).ne')
    · intro h v hv
      have := congrFun h ⟨v, hv⟩
      change eval v (f : MvPolynomial σ ℝ) = 0 at this
      rw [eval_mul, this, mul_zero, mul_zero]
  rw [momentRank, LinearEquiv.finrank_eq ((Submodule.quotEquivOfEq _ _ hker).trans
    (ev.quotKerEquivOfSurjective hsurj)), Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

end SoS.PseudoExpectation
