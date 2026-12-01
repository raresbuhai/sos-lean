module

public import SumOfSquares.Haviland
public import SumOfSquares.Toolkit.Nonnegativity.Univariate
public import SumOfSquares.Toolkit.Nonnegativity.Putinar
public import SumOfSquares.Toolkit.Nonnegativity.Schmudgen

/-!
# Moment problems

A linear functional `Λ` on the real polynomials is integration against a measure on a set `K` when
it is nonnegative on the localizing squares of a system describing `K` (the terms of SoS proofs
from it), in each of these cases:

* **Hamburger** (`SoS.MomentProblem.hamburger`): one variable, `Λ (f²) ≥ 0` for every `f`; a
  measure on `ℝ`.
* **Stieltjes** (`SoS.MomentProblem.stieltjes`): one variable, `Λ (f²) ≥ 0` and `Λ (x f²) ≥ 0`; a
  measure on `[0, ∞)`.
* **Hausdorff** (`SoS.MomentProblem.hausdorff`): one variable, `Λ (x f²) ≥ 0` and
  `Λ ((1 - x) f²) ≥ 0`; a measure on `[0, 1]`.
* **Schmüdgen** (`SoS.MomentProblem.schmudgen`): a system with finitely many inequality constraints
  and a compact set `K` of solutions, `Λ ((∏_{p ∈ S} p) f²) ≥ 0` for every set `S` of inequality
  constraints and `Λ (r h) = 0` for every equality constraint `h`; a measure on `K`.
* **Putinar** (`SoS.MomentProblem.putinar`): a system that proves `N - ‖x‖² ≥ 0` with at most one
  hypothesis in each term of the proof, `Λ (f²) ≥ 0`, `Λ (p f²) ≥ 0` for every inequality constraint
  `p`, and `Λ (r h) = 0`; a measure on `K`.

**Proof.** Each case is the corresponding Positivstellensatz (`SoS.Derives.univariate`,
`SoS.Derives.univariate_Ici`, `SoS.Derives.univariate_Icc_odd`, `SoS.Derives.schmudgen`,
`SoS.Derives.putinar`) and Haviland's theorem (`SoS.haviland`). By the hypotheses, `Λ` is
nonnegative on every term of a proof from the system, so on every polynomial that the system
proves nonnegative. A polynomial `p ≥ 0` on `K` has such a proof, or, in the cases of Schmüdgen and
Putinar, `p + ε` does for every `ε > 0`, so `Λ p + ε Λ 1 ≥ 0`. So `Λ p ≥ 0`, and Haviland's
theorem gives the measure.

## References

* [H. Hamburger, *Über eine Erweiterung des Stieltjesschen Momentenproblems*][Ham20]
* [F. Hausdorff, *Summationsmethoden und Momentfolgen. I*][Hau21]
* [F. Hausdorff, *Momentprobleme für ein endliches Intervall*][Hau23]
* [M. Laurent, *Sums of squares, moment matrices and optimization over polynomials*][Lau09]
* [M. Putinar, *Positive polynomials on compact semi-algebraic sets*][Put93]
* [K. Schmüdgen, *The `K`-moment problem for compact semi-algebraic sets*][Sch91]
* [T.-J. Stieltjes, *Recherches sur les fractions continues*][Sti94]
-/

@[expose] public section

namespace SoS.MomentProblem

open MvPolynomial MeasureTheory Set

variable {σ : Type*} {Λ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}

/-- `Λ (a s) ≥ 0` for every sum of squares `s` when `Λ (a f²) ≥ 0` for every `f`. -/
private theorem apply_mul_nonneg_of_isSumSq {a : MvPolynomial σ ℝ}
    (h : ∀ f, 0 ≤ Λ (a * (f * f))) {s : MvPolynomial σ ℝ} (hs : IsSumSq s) : 0 ≤ Λ (a * s) := by
  induction hs with
  | zero => simp
  | sq_add f _ ih => rw [mul_add, map_add]; exact add_nonneg (h f) ih

/-- **Nonnegativity on proofs**: if `Λ ((∏_{p ∈ S} p) f²) ≥ 0` for every set `S` of at most `q`
inequality constraints and `Λ (r h) = 0` for every equality constraint `h`, then `Λ g ≥ 0` for
every `g` that `A` proves nonnegative with at most `q` hypotheses in each term of the proof. -/
private theorem apply_nonneg_of_derives {A : System σ} {q : ℕ}
    (hΛ : ∀ S : Finset (MvPolynomial σ ℝ), (S : Set (MvPolynomial σ ℝ)) ⊆ A.ineq → S.card ≤ q →
      ∀ f, 0 ≤ Λ ((∏ p ∈ S, p) * (f * f)))
    (hΛ' : ∀ h ∈ A.eq, ∀ r, Λ (r * h) = 0) {k : ℕ} {Z : ℝ} {g : MvPolynomial σ ℝ}
    (hg : Derives A k q Z g) : 0 ≤ Λ g := by
  obtain ⟨c, rfl, -, hw, -⟩ := hg
  have hideal : Λ c.ideal.value = 0 := by
    rw [IdealCertificate.value, map_list_sum, List.map_map]
    exact List.sum_eq_zero fun x hx ↦ by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      exact hΛ' t.1 (c.ideal.mem_eq t ht) t.2
  rw [Certificate.value, map_add, hideal, add_zero, Certificate.posValue, map_list_sum,
    List.map_map]
  refine List.sum_nonneg fun x hx ↦ ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  rw [Function.comp_apply, mul_comm]
  exact apply_mul_nonneg_of_isSumSq (hΛ t.1 (c.subset_ineq t ht) (hw t ht)) (c.isSumSq_pos t ht)

/-- With at most one hypothesis in each term: the terms are `f²` and `p f²`. -/
private theorem apply_nonneg_of_derives_one {A : System σ} (h₀ : ∀ f, 0 ≤ Λ (f * f))
    (h₁ : ∀ p ∈ A.ineq, ∀ f, 0 ≤ Λ (p * (f * f))) (hΛ' : ∀ h ∈ A.eq, ∀ r, Λ (r * h) = 0)
    {k : ℕ} {Z : ℝ} {g : MvPolynomial σ ℝ} (hg : Derives A k 1 Z g) : 0 ≤ Λ g := by
  refine apply_nonneg_of_derives (fun S hS hc f ↦ ?_) hΛ' hg
  obtain ⟨a, ha⟩ := Finset.card_le_one_iff_subset_singleton.1 hc
  rcases Finset.subset_singleton_iff.1 ha with rfl | rfl
  · simpa using h₀ f
  · simpa using h₁ a (hS (Finset.mem_singleton_self a)) f

/-- From positivity: if `Λ g ≥ 0` for every `g > 0` on `K`, then `Λ p ≥ 0` for every `p ≥ 0` on
`K`, as `Λ (p + ε) ≥ 0` for every `ε > 0`. -/
private theorem apply_nonneg_of_forall_pos {K : Set (σ → ℝ)}
    (h : ∀ g : MvPolynomial σ ℝ, (∀ y ∈ K, 0 < eval y g) → 0 ≤ Λ g) {p : MvPolynomial σ ℝ}
    (hp : ∀ y ∈ K, 0 ≤ eval y p) : 0 ≤ Λ p := by
  refine le_of_not_gt fun hneg ↦ ?_
  have h1 : 0 ≤ Λ 1 := h 1 fun y _ ↦ by simp
  set ε := -Λ p / (2 * (Λ 1 + 1))
  have hε : 0 < ε := div_pos (by linarith) (by linarith)
  have hεe : ε * (2 * (Λ 1 + 1)) = -Λ p := div_mul_cancel₀ _ (by linarith)
  have := h (p + C ε) fun y hy ↦ by
    rw [eval_add, eval_C]
    linarith [hp y hy]
  rw [map_add, C_eq_smul_one, map_smul, smul_eq_mul] at this
  nlinarith

/-- The set of solutions of a system is closed. -/
private theorem isClosed_solutions (A : System σ) :
    IsClosed {y : σ → ℝ | (∀ p ∈ A.ineq, 0 ≤ eval y p) ∧ ∀ e ∈ A.eq, eval y e = 0} := by
  have h₁ : {y : σ → ℝ | ∀ p ∈ A.ineq, 0 ≤ eval y p} = ⋂ p ∈ A.ineq, {y | 0 ≤ eval y p} := by
    ext; simp
  have h₂ : {y : σ → ℝ | ∀ e ∈ A.eq, eval y e = 0} = ⋂ e ∈ A.eq, {y | eval y e = 0} := by
    ext; simp
  rw [ofPred_and, h₁, h₂]
  exact (isClosed_biInter fun p _ ↦ isClosed_le continuous_const (continuous_eval p)).inter
    (isClosed_biInter fun e _ ↦ isClosed_eq (continuous_eval e) continuous_const)

/-- **Hamburger's moment problem**: a linear functional `Λ` on the polynomials in one
indeterminate with `Λ (f²) ≥ 0` for every `f` is integration against a measure on `ℝ`, under which
every polynomial is integrable.

Known; for Hamburger's moment problem, [Ham20, Part I, p. 289] (the existence theorem, for
positive definite Hankel forms, which give measures with infinitely many points of increase), see
[Lau09, Theorem 4.10]. -/
theorem hamburger {Λ : MvPolynomial (Fin 1) ℝ →ₗ[ℝ] ℝ} (hΛ : ∀ f, 0 ≤ Λ (f * f)) :
    ∃ μ : Measure (Fin 1 → ℝ), ∀ p : MvPolynomial (Fin 1) ℝ,
      Integrable (fun x ↦ eval x p) μ ∧ Λ p = ∫ x, eval x p ∂μ := by
  obtain ⟨μ, -, hμ⟩ := (haviland isClosed_univ Λ).1 fun p hp ↦
    apply_nonneg_of_derives (A := ∅) (q := 0) (fun S hS _ f ↦ by
      rw [Finset.coe_eq_empty.1 (subset_empty_iff.1 hS)]
      simpa using hΛ f) (fun _ hh ↦ by simp at hh) (Derives.univariate fun x ↦ hp x (mem_univ x))
  exact ⟨μ, hμ⟩

/-- **Stieltjes's moment problem**: a linear functional `Λ` on the polynomials in one
indeterminate with `Λ (f²) ≥ 0` and `Λ (x f²) ≥ 0` for every `f` is integration against a measure
on `[0, ∞)`, under which every polynomial is integrable.

Known; for Stieltjes's moment problem, [Sti94, §24 and §48] (for positive Hankel determinants of
the moments and of the shifted moments, by continued fractions), see [Lau09, Theorem 4.18]. -/
theorem stieltjes {Λ : MvPolynomial (Fin 1) ℝ →ₗ[ℝ] ℝ} (h₀ : ∀ f, 0 ≤ Λ (f * f))
    (h₁ : ∀ f, 0 ≤ Λ (X 0 * (f * f))) :
    ∃ μ : Measure (Fin 1 → ℝ), μ {x | 0 ≤ x 0}ᶜ = 0 ∧ ∀ p : MvPolynomial (Fin 1) ℝ,
      Integrable (fun x ↦ eval x p) μ ∧ Λ p = ∫ x, eval x p ∂μ :=
  (haviland (isClosed_le continuous_const (continuous_apply 0)) Λ).1 fun p hp ↦
    apply_nonneg_of_derives_one (A := System.ineqs {X 0}) h₀
      (fun q hq f ↦ by
        rw [System.ineq_ineqs, mem_singleton_iff] at hq
        rw [hq]
        exact h₁ f)
      (fun _ hh ↦ by simp at hh) (Derives.univariate_Ici fun x hx ↦ hp x hx)

/-- **Hausdorff's moment problem**: a linear functional `Λ` on the polynomials in one
indeterminate with `Λ (x f²) ≥ 0` and `Λ ((1 - x) f²) ≥ 0` for every `f` is integration against a
measure on `[0, 1]`, under which every polynomial is integrable.

Known; for Hausdorff's moment problem, [Hau21, §11] and [Hau23, Satz I] (for totally monotone
sequences, related to these conditions in [Hau23, footnote on p. 223]), see
[Lau09, Theorem 4.19]. -/
theorem hausdorff {Λ : MvPolynomial (Fin 1) ℝ →ₗ[ℝ] ℝ} (h₀ : ∀ f, 0 ≤ Λ (X 0 * (f * f)))
    (h₁ : ∀ f, 0 ≤ Λ ((1 - X 0) * (f * f))) :
    ∃ μ : Measure (Fin 1 → ℝ), μ {x | 0 ≤ x 0 ∧ x 0 ≤ 1}ᶜ = 0 ∧ ∀ p : MvPolynomial (Fin 1) ℝ,
      Integrable (fun x ↦ eval x p) μ ∧ Λ p = ∫ x, eval x p ∂μ :=
  (haviland ((isClosed_le continuous_const (continuous_apply 0)).inter
    (isClosed_le (continuous_apply 0) continuous_const)) Λ).1 fun p hp ↦
    apply_nonneg_of_derives_one (A := System.ineqs {X 0, 1 - X 0})
      (fun f ↦ by
        have e : f * f = X 0 * (f * f) + (1 - X 0) * (f * f) := by ring
        rw [e, map_add]
        exact add_nonneg (h₀ f) (h₁ f))
      (fun q hq f ↦ by
        rw [System.ineq_ineqs, mem_insert_iff, mem_singleton_iff] at hq
        rcases hq with rfl | rfl
        exacts [h₀ f, h₁ f])
      (fun _ hh ↦ by simp at hh)
      (Derives.univariate_Icc_odd (D := 2 * p.totalDegree + 1) (by omega) (odd_two_mul_add_one _)
        fun x h0 h1 ↦ hp x ⟨h0, h1⟩)

/-- **Schmüdgen's moment problem**: for a system `A` with finitely many inequality constraints
whose set `K` of solutions is compact, a linear functional `Λ` with `Λ ((∏_{p ∈ S} p) f²) ≥ 0` for
every set `S` of inequality constraints and every `f`, and `Λ (r h) = 0` for every equality
constraint `h` and every `r`, is integration against a measure on `K`, under which every
polynomial is integrable.

Known; for Schmüdgen's moment problem, [Sch91, Theorem 1], see [Lau09, Theorem 4.16]. -/
theorem schmudgen [Finite σ] {A : System σ} (hA : A.ineq.Finite)
    (hK : IsCompact {y : σ → ℝ | (∀ p ∈ A.ineq, 0 ≤ eval y p) ∧ ∀ e ∈ A.eq, eval y e = 0})
    (hΛ : ∀ S : Finset (MvPolynomial σ ℝ), (S : Set (MvPolynomial σ ℝ)) ⊆ A.ineq →
      ∀ f, 0 ≤ Λ ((∏ p ∈ S, p) * (f * f)))
    (hΛ' : ∀ h ∈ A.eq, ∀ r, Λ (r * h) = 0) :
    ∃ μ : Measure (σ → ℝ),
      μ {y | (∀ p ∈ A.ineq, 0 ≤ eval y p) ∧ ∀ e ∈ A.eq, eval y e = 0}ᶜ = 0 ∧
      ∀ p : MvPolynomial σ ℝ, Integrable (fun x ↦ eval x p) μ ∧ Λ p = ∫ x, eval x p ∂μ :=
  (haviland (isClosed_solutions A) Λ).1 fun _ hp ↦ apply_nonneg_of_forall_pos (fun _ hg ↦ by
    obtain ⟨k, Z, hd⟩ := Derives.schmudgen hA hK fun y h₁ h₂ ↦ hg y ⟨h₁, h₂⟩
    exact apply_nonneg_of_derives (fun S hS _ f ↦ hΛ S hS f) hΛ' hd) hp

/-- **Putinar's moment problem**: for a system `A` that proves `N - ‖x‖² ≥ 0` with at most one
hypothesis in each term of the proof, a linear functional `Λ` with `Λ (f²) ≥ 0` and `Λ (p f²) ≥ 0`
for every inequality constraint `p` and every `f`, and `Λ (r h) = 0` for every equality constraint
`h` and every `r`, is integration against a measure on the set `K` of solutions of `A`, under which
every polynomial is integrable.

Known; for Putinar's moment problem, [Put93, proof of Lemma 4.1] (with a polynomial `P` of the
quadratic module with `{P ≥ 0}` compact, an equivalent condition by [Lau09, Theorem 3.17]), see
[Lau09, Theorem 4.17]. -/
theorem putinar [Fintype σ] {A : System σ} {k₀ : ℕ} {Z₀ N₀ : ℝ}
    (hN : Derives A k₀ 1 Z₀ (C N₀ - ∑ i, X i ^ 2)) (h₀ : ∀ f, 0 ≤ Λ (f * f))
    (h₁ : ∀ p ∈ A.ineq, ∀ f, 0 ≤ Λ (p * (f * f))) (hΛ' : ∀ h ∈ A.eq, ∀ r, Λ (r * h) = 0) :
    ∃ μ : Measure (σ → ℝ),
      μ {y | (∀ p ∈ A.ineq, 0 ≤ eval y p) ∧ ∀ e ∈ A.eq, eval y e = 0}ᶜ = 0 ∧
      ∀ p : MvPolynomial σ ℝ, Integrable (fun x ↦ eval x p) μ ∧ Λ p = ∫ x, eval x p ∂μ :=
  (haviland (isClosed_solutions A) Λ).1 fun _ hp ↦ apply_nonneg_of_forall_pos (fun _ hg ↦ by
    obtain ⟨k, Z, hd⟩ := Derives.putinar hN fun y h₁ h₂ ↦ hg y ⟨h₁, h₂⟩
    exact apply_nonneg_of_derives_one h₀ h₁ hΛ' hd) hp

end SoS.MomentProblem
