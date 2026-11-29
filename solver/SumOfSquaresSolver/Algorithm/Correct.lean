module

public import SumOfSquaresSolver.Algorithm.Sizes

/-!
# The algorithm is correct

`SoS.Solver.Correctness.core_correct_of_budget`: on a valid problem and accuracies `η, γ > 0`, the
algorithm with every budget `L` that suffices (`SoS.Solver.Correctness.BudgetOK`, in
`SumOfSquaresSolver/Algorithm/Budget.lean`) outputs a correct answer (`SoS.Solver.Correct`):
approximately optimal pseudo-moments, or `none` only when no pseudo-expectation satisfies the system
up to `η`; so does the budget `SoS.Solver.budget` (`SoS.Solver.Correctness.core_correct`). The sizes
of all quantities are bounded in `SumOfSquaresSolver/Algorithm/Sizes.lean`, and the parameters
compared in `SumOfSquaresSolver/Algorithm/Parameters.lean`.

* **The run** (`SoS.Solver.Correctness.stOf`): the ellipsoid loop of
  `SumOfSquaresSolver/Algorithm/Loop.lean` with the oracle of
  `SumOfSquaresSolver/Algorithm/Oracle.lean` (`SoS.Solver.Correctness.orc_spec`).
* **The ellipsoid method** (`SoS.Solver.Ellipsoid.exists_feasible_le`) runs on the algorithm's own
  trajectory (`SoS.Solver.Correctness.exists_good`); every competitor gives a ball of good points
  (`SoS.Solver.Lifted.exists_lift`, `SoS.Solver.Lifted.mem_of_near`,
  `SoS.Solver.Correctness.ball_ok`). So if there is a competitor, a center is declared feasible
  (`SoS.Solver.Correctness.not_found`), and the best one is in the relaxed set, with almost the
  smallest objective (`SoS.Solver.Correctness.best_good`).
* **The output** (`SoS.Solver.Lifted.output`, `SoS.Solver.Lifted.abs_obj_mix_sub_le`) mixes it with
  the grid moments.

The headline theorems are in `SumOfSquaresSolver/Main.lean`.
-/

@[expose] public section

namespace SoS.Solver.Correctness

open MvPolynomial SoS.Solver.Poly SoS.Solver.Coords SoS.Solver.Oracle SoS.Solver.Loop
  SoS.Solver.Core SoS.Solver.Lifted
open SoS.Solver.Encoding (encRat)

/-! ### The run on a valid problem -/

section Run

variable (P : Problem) (η γ : ℚ) (L : ℕ)

/-- The data of the sets. -/
def sdOf : List SetData := setData P.numVars P.degree (degs P)
  (fun v => prodRaw P.numVars L (pick P.ineqs v))
  (fun v => ((pick P.ineqs v).map (normSq P.numVars)).prod) ++ eqData P.numVars P.degree P.eqs

/-- The oracle's slack `τ = 2^(-16 Z⁴)` for the positive definiteness tests. -/
def τOf : ℚ := 1 / 2 ^ (16 * Zof P η γ L ^ 4)

/-- The box `R = 2^(3 Z² + 1)` on the coordinates. -/
def ROf : ℚ := 2 ^ (3 * Zof P η γ L ^ 2 + 1)

/-- The oracle. -/
def orcOf : List ℚ → Bool × List ℚ :=
  oracle P.numVars (csOf P) (Mono.all P.numVars (P.degree / 2)) (sdOf P L) P.linearTerm
    P.squaredTerms (η + γ / 2) (τOf P η γ L) (ROf P η γ L)

/-- The objective. -/
def objOf : List ℚ → ℚ := objVal P.numVars (csOf P) P.linearTerm P.squaredTerms

/-- The state after `k` steps. -/
def stOf (k : ℕ) : State :=
  run (Nof P) (expP (Zof P η γ L) (Nof P)) (2 ^ expB (Zof P η γ L) (Nof P)) (orcOf P η γ L)
    (objOf P) (List.replicate (Nof P) 0) (shape₀ (Nof P) (2 ^ (8 * Zof P η γ L ^ 2))) k

/-- The number of steps. -/
def Kof : ℕ := expK (Zof P η γ L) (Nof P)

variable {P L}

theorem finalState_eq (hP : P.Valid) (hbud : BudgetOK P L) :
    finalState ((P, η, γ), L) = stOf P η γ L (Kof P η γ L) := by
  have h := ctx_eq_of_budget hP (η, γ) hbud
  simp only [finalState, stOf, Kof, Nof, csOf, ctxOracle, ctxObj, orcOf, objOf, sdOf, τOf, ROf,
    Zof, h]

theorem core_eq (hP : P.Valid) (hbud : BudgetOK P L) :
    core ((P, η, γ), L) = if (stOf P η γ L (Kof P η γ L)).2.2.1 then
      some (outputL L P.numVars P.degree (csOf P) (stOf P η γ L (Kof P η γ L)).2.2.2
        (1 / 2 ^ (8 * Zof P η γ L ^ 2))) else none := by
  have h := ctx_eq_of_budget hP (η, γ) hbud
  have hl : min L P.degree = P.degree := min_eq_right hbud.enough.deg
  rw [core, finalState_eq η γ hP hbud]
  simp only [h, hl, csOf, Zof]

theorem stOf_succ (k : ℕ) : stOf P η γ L (k + 1) =
    loopStep (Nof P) (expP (Zof P η γ L) (Nof P)) (2 ^ expB (Zof P η γ L) (Nof P)) (orcOf P η γ L)
      (objOf P) (stOf P η γ L k) := run_succ _ _ _ _ _ _ _ _

/-- The lengths along the run. -/
theorem lengths_stOf (k : ℕ) : (stOf P η γ L k).1.length = Nof P ∧
    (stOf P η γ L k).2.1.length = Nof P ∧ (∀ row ∈ (stOf P η γ L k).2.1, row.length = Nof P) ∧
    (stOf P η γ L k).2.2.2.length = Nof P := by
  induction k with
  | zero =>
    refine ⟨by simp [stOf, run], by simp [stOf, run, shape₀], fun row hrow => ?_,
      by simp [stOf, run]⟩
    simp only [stOf, run, Function.iterate_zero, id, shape₀, List.mem_map] at hrow
    obtain ⟨i, -, rfl⟩ := hrow
    simp
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [stOf_succ]
    simp only [loopStep]
    refine ⟨length_stepL_fst h1 h2, length_stepL_snd h2, length_row_stepL h2 h3, ?_⟩
    split_ifs
    · exact h1
    · exact h4

end Run

/-! ### The ellipsoid method on the run -/

section Main

open Matrix

variable {P : Problem} {η γ : ℚ} {L : ℕ}

theorem length_orcOf {c : List ℚ} (hc : c.length = Nof P) : (orcOf P η γ L c).2.length = Nof P := by
  unfold orcOf oracle
  split_ifs with hempty
  · rw [length_orDef, length_dense]; rfl
  · rw [List.isEmpty_iff] at hempty
    obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hempty
    simp only [hl, List.headD_cons]
    exact length_of_mem_cuts hc (by rw [hl]; exact List.mem_cons_self)

theorem dotProduct_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (u v : κ → ℝ) :
    (u ∘ e) ⬝ᵥ (v ∘ e) = u ⬝ᵥ v := by
  simp only [dotProduct, Function.comp]
  exact Equiv.sum_comp e fun j => u j * v j

/-- **The moments of a competitor** are at most `2^(Z²)`. -/
theorem moment_bound (hP : P.Valid) (hbud : BudgetOK P L) (hη : 0 ≤ (η : ℝ))
    (E' : PseudoExpectation (Fin P.numVars) P.degree) (hE' : E'.ApproxSatisfies P.system (η : ℝ))
    (m : Fin P.numVars →₀ ℕ) (hm : m.degree ≤ P.degree) :
    |E' (monomial m 1)| ≤ 2 ^ (Zof P η γ L ^ 2) := by
  obtain ⟨hev, -, -, ⟨B, hB⟩, -, -⟩ := id hP
  have h := PseudoExpectation.abs_apply_monomial_le E' hη hE' (A := P.system) hB
    (hm.trans (by obtain ⟨r, hr⟩ := hev; omega))
  obtain ⟨f, hf, hfB⟩ := List.mem_map.1 hB
  set g : MvPolynomial (Fin P.numVars) ℝ := C B - ∑ i, X i ^ 2
  have hg1 : coeffNorm1 (g) ≤ 2 ^ (encProblem P).length := by
    rw [← hfB]
    exact (coeffNorm1_toPoly_le _ _).trans ((rawNorm1_le f).trans
      (two_pow_le (length_encRaw_le_of_mem hf)))
  have hB' : |B| ≤ 2 ^ (encProblem P).length := by
    have hc : (g).coeff 0 = B := by
      simp only [g, AddMonoidAlgebra.coeff_sub_apply, coeff_C, coeff_sum]
      rw [Finset.sum_eq_zero fun i _ => by
        rw [X_pow_eq_monomial, coeff_monomial, ite_eq_right (fun h0 => by
          have := congrArg (fun f => f i) h0
          simp at this)]]
      simp
    rw [← hc]
    exact (abs_coeff_le_coeffNorm1 _ _).trans hg1
  have hnorm : coeffNorm (g) ≤ 2 ^ (encProblem P).length :=
    (coeffNorm_le_coeffNorm1 _).trans hg1
  have hηle : (η : ℝ) ≤ 2 ^ (encRat η).length := (le_abs_self _).trans (abs_le_two_pow_length η)
  have hlen : (encProblem P).length + (encRat η).length + 2 ≤ Zof P η γ L := by
    rw [Zof_eq, length_encInput]; omega
  have hℓ : P.degree / 2 ≤ Zof P η γ L := by
    have := budget_le_Zof (P := P) (η := η) (γ := γ) (L := L)
    have := hbud.enough.deg
    omega
  have hbase : 1 + |B| + (η : ℝ) * coeffNorm (g) ≤ 2 ^ Zof P η γ L := by
    calc 1 + |B| + (η : ℝ) * coeffNorm (g)
        ≤ 2 ^ (encProblem P).length + 2 ^ (encProblem P).length +
            2 ^ (encRat η).length * 2 ^ (encProblem P).length :=
          add_le_add (add_le_add (one_le_pow₀ (by norm_num)) hB')
            (mul_le_mul hηle hnorm (coeffNorm_nonneg _) (by positivity))
      _ ≤ 2 ^ ((encProblem P).length + (encRat η).length + 2) := by
          have e1 : (2 : ℝ) ^ (encProblem P).length ≤
              2 ^ ((encProblem P).length + (encRat η).length) := two_pow_le (by omega)
          have e2 : (2 : ℝ) ^ (encRat η).length * 2 ^ (encProblem P).length =
              2 ^ ((encProblem P).length + (encRat η).length) := by rw [← pow_add, add_comm]
          rw [pow_add 2 _ 2, e2, show (2 : ℝ) ^ 2 = 4 by norm_num]
          have e3 : (0 : ℝ) ≤ 2 ^ ((encProblem P).length + (encRat η).length) := by positivity
          linarith
      _ ≤ 2 ^ Zof P η γ L := two_pow_le hlen
  calc |E' (monomial m 1)| ≤ _ := h
    _ ≤ (2 ^ Zof P η γ L) ^ (P.degree / 2) :=
        pow_le_pow_left₀ (add_nonneg (add_nonneg zero_le_one (abs_nonneg _))
          (mul_nonneg hη (coeffNorm_nonneg _))) hbase _
    _ ≤ (2 ^ Zof P η γ L) ^ Zof P η γ L := pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hℓ
    _ = 2 ^ (Zof P η γ L ^ 2) := by rw [← pow_mul, sq]

/-- The set the cuts keep. -/
def CSet (P : Problem) (η γ : ℚ) (L : ℕ) : Set (Fin (Nof P) → ℝ) :=
  {x | InSet P.ineqList P.eqList P.degree ((η + γ / 2 : ℚ) : ℝ) ((τOf P η γ L : ℝ) / 2)
    (ROf P η γ L) (x ∘ equiv (degsSpec P))}

/-- The objective on the coordinates. -/
noncomputable def fObj (P : Problem) (x : Fin (Nof P) → ℝ) : ℝ :=
  obj (P.linearTerm.toPoly P.numVars) (P.squaredTerms.map fun q => (q.toPoly P.numVars))
    (ys (x ∘ equiv (degsSpec P)))

theorem pt_eq (P : Problem) (l : List ℚ) :
    pt (degsSpec P) l = vecL (Nof P) l ∘ equiv (degsSpec P) :=
  rfl

theorem fObj_vecL (P : Problem) (l : List ℚ) : fObj P (vecL (Nof P) l) = (objOf P l : ℝ) := by
  rw [fObj, ← pt_eq, objOf, obj_pt]
  rfl

theorem setDataSpec_of (hbud : BudgetOK P L) :
    SetDataSpec P.ineqList P.degree (fun v => prodRaw P.numVars L (pick P.ineqs v))
      (fun v => ((pick P.ineqs v).map (normSq P.numVars)).prod) :=
  setDataSpec P.numVars P.degree _ P.ineqs hbud.prod

/-- **The oracle on the run**, from `SoS.Solver.Oracle.oracle_spec`. -/
theorem orc_spec (hP : P.Valid) (hbud : BudgetOK P L) (hN : 0 < Nof P) (k : ℕ) :
    let r := orcOf P η γ L (stOf P η γ L k).1
    vecL (Nof P) r.2 ≠ 0 ∧
      (r.1 = false → ∀ x ∈ CSet P η γ L,
        vecL (Nof P) r.2 ⬝ᵥ (x - vecL (Nof P) (stOf P η γ L k).1) ≤ 0) ∧
      (r.1 = true → InSet P.ineqList P.eqList P.degree ((η + γ / 2 : ℚ) : ℝ) (τOf P η γ L)
          (ROf P η γ L) (pt (degsSpec P) (stOf P η γ L k).1) ∧
        ∀ x ∈ Set.univ, fObj P x < fObj P (vecL (Nof P) (stOf P η γ L k).1) →
          vecL (Nof P) r.2 ⬝ᵥ (x - vecL (Nof P) (stOf P η γ L k).1) ≤ 0) := by
  intro r
  have hτ : (0 : ℚ) < τOf P η γ L := by unfold τOf; positivity
  have h := oracle_spec (degsSpec P) (setDataSpec_of hbud) (eqs := P.eqs) rfl
    hP.totalDegree_objective_le hτ (η := η + γ / 2) (R := ROf P η γ L) (c := (stOf P η γ L k).1)
    (lengths_stOf (L := L) η γ k).1 hN
  obtain ⟨h1, h2, h3⟩ := h
  have hdot : ∀ x : Fin (Nof P) → ℝ, vecL (Nof P) r.2 ⬝ᵥ (x - vecL (Nof P) (stOf P η γ L k).1) =
      pt (degsSpec P) r.2 ⬝ᵥ (x ∘ equiv (degsSpec P) - pt (degsSpec P) (stOf P η γ L k).1) := by
    intro x
    rw [pt_eq, pt_eq]
    exact (dotProduct_comp_equiv (equiv (degsSpec P)) _ (x - vecL (Nof P) (stOf P η γ L k).1)).symm
  refine ⟨fun h0 => h1 (by
    rw [pt_eq]
    change vecL (Nof P) r.2 ∘ equiv (degsSpec P) = 0
    rw [h0]
    rfl), fun hf x hx => ?_, fun ht => ⟨(h3 ht).1, ?_⟩⟩
  · rw [hdot]
    exact h2 hf _ hx
  · intro x _ hlt
    rw [hdot]
    refine (h3 ht).2 _ ?_
    rw [fObj, fObj] at hlt
    exact hlt

theorem τOf_cast (P : Problem) (η γ : ℚ) (L : ℕ) :
    (τOf P η γ L : ℝ) = 1 / 2 ^ (16 * Zof P η γ L ^ 4) := by
  simp [τOf]

theorem ROf_cast (P : Problem) (η γ : ℚ) (L : ℕ) :
    (ROf P η γ L : ℝ) = 2 ^ (3 * Zof P η γ L ^ 2 + 1) := by
  simp [ROf]

theorem numVars_pow_le (hbud : BudgetOK P L) :
    ((Fintype.card (Fin P.numVars) : ℝ) + 1) ^ P.degree ≤ 2 ^ Zof P η γ L := by
  have he := hbud.enough.vars
  have hL := budget_le_Zof (P := P) (η := η) (γ := γ) (L := L)
  have h1 : (P.numVars + 1) ^ P.degree ≤ Zof P η γ L := by omega
  rw [Fintype.card_fin]
  calc ((P.numVars : ℝ) + 1) ^ P.degree = (((P.numVars + 1) ^ P.degree : ℕ) : ℝ) := by
        push_cast; ring
    _ ≤ (Zof P η γ L : ℝ) := by exact_mod_cast h1
    _ ≤ 2 ^ Zof P η γ L := cast_le_two_pow _

theorem objective_eq (E' : PseudoExpectation (Fin P.numVars) P.degree) :
    P.objective E' = E' (P.linearTerm.toPoly P.numVars) +
      ((P.squaredTerms.map fun q => (q.toPoly P.numVars)).map fun q => E' q ^ 2).sum := by
  rw [Problem.objective, List.map_map]
  rfl

/-- **A ball around every competitor.** -/
theorem ball_ok (hP : P.Valid) (hbud : BudgetOK P L) (hη : 0 < η) (hγ : 0 < γ)
    (E' : PseudoExpectation (Fin P.numVars) P.degree) (hE' : E'.ApproxSatisfies P.system (η : ℝ)) :
    ∃ z : Fin (Nof P) → ℝ, ∀ x, (x - z) ⬝ᵥ (x - z) ≤ (1 / 2 ^ (32 * Zof P η γ L ^ 4)) ^ 2 →
      x ∈ CSet P η γ L ∧ fObj P x ≤ P.objective E' + γ / 2 := by
  classical
  have hZ : 4 ≤ Zof P η γ L := four_le_Zof
  have hη0 : (0 : ℝ) ≤ η := by exact_mod_cast hη.le
  have hγ0 : (0 : ℝ) < γ := by exact_mod_cast hγ
  have hlenP := lenP_le_Zof (P := P) (η := η) (γ := γ) (L := L)
  have hq := totalDegree_obj_le hP
  -- The bounds of the sets of constraints.
  have hsets : ∀ S ∈ sets P.ineqList P.degree, ∀ i ∈ S, (P.ineqList.get i).totalDegree ≠ 0 :=
    fun _ hS => totalDegree_ne_zero_of_mem_sets hS
  have hW : ∀ S ∈ sets P.ineqList P.degree, coeffNorm1 (ListSystem.prod P.ineqList S) ≤
      2 ^ (encProblem P).length := fun S hS => (prod_bounds P (hsets S hS)).1
  have hF : ∀ S ∈ sets P.ineqList P.degree, ∏ i ∈ S, coeffNorm (P.ineqList.get i) ≤
      2 ^ (encProblem P).length := fun S hS => (prod_bounds P (hsets S hS)).2.1
  have hR₀ := R₀_bound hZ (Ry := 2 ^ (Zof P η γ L ^ 2)) le_rfl (by positivity)
    (two_pow_le hlenP) (two_pow_le hlenP) (by positivity) (η_le_Zof (P := P) (γ := γ) (L := L))
  obtain ⟨zC, hzC, hagree⟩ := exists_lift E' hη0 hP.nodup hE'
    (fun m hm => moment_bound (γ := γ) hP hbud hη0 E' hE' m hm) hW hF hR₀.1 hR₀.2
  set e := equiv (degsSpec P)
  set ρ : ℝ := 1 / 2 ^ (32 * Zof P η γ L ^ 4)
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 := by
    simp only [ρ]
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  set z : Fin (Nof P) → ℝ := fun j => zC (e.symm j)
  refine ⟨z, fun x hx => ?_⟩
  -- Coordinate by coordinate, `x` is within `ρ` of the lift.
  have hnear : ∀ k, |(x ∘ e) k - zC k| ≤ ρ := by
    intro k
    have h1 : ((x ∘ e) k - zC k) ^ 2 ≤ (x - z) ⬝ᵥ (x - z) := by
      have := Finset.single_le_sum (f := fun j => (x - z) j * (x - z) j)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ (e k))
      have hz : (x - z) (e k) = (x ∘ e) k - zC k := by
        change x (e k) - zC (e.symm (e k)) = _
        rw [Equiv.symm_apply_apply]
        rfl
      rw [sq, ← hz]
      exact this
    exact (sq_le_sq₀ (abs_nonneg _) hρ0).1 (by rw [sq_abs]; exact h1.trans hx)
  have hR1 : (1 : ℝ) ≤ ROf P η γ L := by
    rw [ROf_cast]; exact one_le_pow₀ (by norm_num)
  have hin : InSet P.ineqList P.eqList P.degree ((η : ℝ) + γ / 2) ((τOf P η γ L : ℝ) / 2)
      (ROf P η γ L) (x ∘ e) := by
    refine mem_of_near hzC hη0 (by positivity) hρ0 hnear ?_ hW ?_
      (fun h hh => (eq_bounds P hh).1) ?_ ?_
    · rw [τOf_cast]
      exact ρ_bound₁ hZ (numVars_pow_le hbud)
    · intro S hS
      exact ρ_bound₂ hZ (numVars_pow_le hbud) (two_pow_le hlenP) (by positivity)
        (one_div_two_pow_Zof_le_prod hS) (γ_ge_Zof hγ)
    · intro h hh _ h0
      refine le_trans ?_ (ρ_bound₂ hZ (numVars_pow_le hbud) (two_pow_le hlenP) (by positivity)
        (one_div_two_pow_Zof_le_coeffNorm hh h0) (γ_ge_Zof hγ))
      gcongr
      linarith
    · rw [ROf_cast]
      calc (2 : ℝ) ^ (3 * Zof P η γ L ^ 2) + ρ
          ≤ 2 ^ (3 * Zof P η γ L ^ 2) + 2 ^ (3 * Zof P η γ L ^ 2) :=
            add_le_add le_rfl (hρ1.trans (one_le_pow₀ (by norm_num)))
        _ = 2 ^ (3 * Zof P η γ L ^ 2 + 1) := by rw [pow_succ]; ring
  refine ⟨?_, ?_⟩
  · change InSet P.ineqList P.eqList P.degree ((η + γ / 2 : ℚ) : ℝ) ((τOf P η γ L : ℝ) / 2)
      (ROf P η γ L) (x ∘ e)
    push_cast
    exact hin
  · -- The objective barely moves.
    have hzR : ∀ i, |zC i| ≤ (ROf P η γ L : ℝ) := fun i =>
      (hzC.box i).trans (by rw [ROf_cast]; exact two_pow_le (by omega))
    have hobj := abs_obj_sub_le (y := ys (x ∘ e)) (y' := ys zC) (ρ := ρ) (B := ROf P η γ L) hq
      fun m _ => ⟨abs_ys_sub_le hρ0 hnear m, abs_ys_le hR1 hin.box m, abs_ys_le hR1 hzR m⟩
    have heq : obj (P.linearTerm.toPoly P.numVars)
        (P.squaredTerms.map fun q => (q.toPoly P.numVars)) (ys zC) = P.objective E' := by
      rw [obj_eq_of_agree E' hagree hq, objective_eq]
    have hbound : ρ * (coeffNorm1 (P.linearTerm.toPoly P.numVars) + 2 * (ROf P η γ L : ℝ) *
        ((P.squaredTerms.map fun q => (q.toPoly P.numVars)).map fun q => coeffNorm1 q ^ 2).sum) ≤
        γ / 2 := by
      rw [ROf_cast]
      refine ρ_bound₃ hZ ((coeffNorm1_obj_le List.mem_cons_self).trans
        (two_pow_le ((length_encRaw_obj_le List.mem_cons_self).trans hlenP)))
        ((sum_sq_obj_le P).trans (two_pow_le (by omega))) (γ_ge_Zof hγ)
    rw [fObj]
    have := (abs_le.1 hobj).2
    rw [heq] at this
    linarith

/-- **The ellipsoid method finds a good center**: for every competitor, some center within `K`
steps is declared feasible, with objective at most the competitor's plus `γ / 2`. -/
theorem exists_good (hP : P.Valid) (hbud : BudgetOK P L) (hη : 0 < η) (hγ : 0 < γ)
    (hN : 0 < Nof P) (E' : PseudoExpectation (Fin P.numVars) P.degree)
    (hE' : E'.ApproxSatisfies P.system (η : ℝ)) :
    ∃ k < Kof P η γ L, (orcOf P η γ L (stOf P η γ L k).1).1 = true ∧
      (objOf P (stOf P η γ L k).1 : ℝ) ≤ P.objective E' + γ / 2 := by
  classical
  have : Nonempty (Fin (Nof P)) := ⟨⟨0, hN⟩⟩
  have hZ : 4 ≤ Zof P η γ L := four_le_Zof
  have hN1 : 1 ≤ Nof P := hN
  set s : ℝ := 2 ^ (8 * Zof P η γ L ^ 2) with hs
  set δ : ℝ := 2 / 2 ^ expP (Zof P η γ L) (Nof P) with hδ
  have hs1 : (1 : ℝ) ≤ s := one_le_pow₀ (by norm_num)
  have hs0 : (0 : ℝ) < s := by positivity
  have hP0 : matL (Nof P) (stOf P η γ L 0).2.1 =
      s • (1 : Matrix (Fin (Nof P)) (Fin (Nof P)) ℝ) := by
    change matL (Nof P) (shape₀ (Nof P) (2 ^ (8 * Zof P η γ L ^ 2))) = _
    rw [matL_shape₀]
    push_cast
    rfl
  have hc0 : vecL (Nof P) (stOf P η γ L 0).1 = 0 := vecL_replicate (Nof P)
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ _ := two_pow_le (by unfold expP; omega)
  have hσ : Ellipsoid.stepSize (Fin (Nof P)) = 1 / (4 * (Nof P : ℝ)) := by
    simp [Ellipsoid.stepSize]
  have hσ1 : Ellipsoid.stepSize (Fin (Nof P)) ≤ 1 :=
    Ellipsoid.stepSize_le.trans (by norm_num)
  have hB : ((2 ^ expB (Zof P η γ L) (Nof P) : ℚ) : ℝ) = 2 ^ (2 * Kof P η γ L + 1) * s := by
    rw [hs, ← pow_add]
    push_cast
    rfl
  -- The steps.
  have hstep : ∀ k < Kof P η γ L,
      Ellipsoid.StepBounds (Kof P η γ L) (fun k => vecL (Nof P) (stOf P η γ L k).1)
        (fun k => matL (Nof P) (stOf P η γ L k).2.1) s s δ k →
      Ellipsoid.RoundedStep (fun k => vecL (Nof P) (stOf P η γ L k).1)
        (fun k => vecL (Nof P) (orcOf P η γ L (stOf P η γ L k).1).2)
        (fun k => matL (Nof P) (stOf P η γ L k).2.1) δ k ∧
      (¬ (orcOf P η γ L (stOf P η γ L k).1).1 = true → ∀ x ∈ CSet P η γ L,
        vecL (Nof P) (orcOf P η γ L (stOf P η γ L k).1).2 ⬝ᵥ
          (x - vecL (Nof P) (stOf P η γ L k).1) ≤ 0) ∧
      ((orcOf P η γ L (stOf P η γ L k).1).1 = true → ∀ x ∈ CSet P η γ L,
        fObj P x < fObj P (vecL (Nof P) (stOf P η γ L k).1) →
        vecL (Nof P) (orcOf P η γ L (stOf P η γ L k).1).2 ⬝ᵥ
          (x - vecL (Nof P) (stOf P η γ L k).1) ≤ 0) := by
    intro k hk ⟨hsym, hlo, hhi, hcen⟩
    obtain ⟨hl1, hl2, hl3, -⟩ := lengths_stOf η γ k (P := P) (L := L)
    have hla := length_orcOf (P := P) (η := η) (γ := γ) (L := L) hl1
    obtain ⟨ha0, hcut, hobj⟩ := orc_spec (η := η) (γ := γ) hP hbud hN k
    have hnext := stOf_succ η γ k (P := P) (L := L)
    have hpsd : ∀ u, 0 ≤ u ⬝ᵥ matL (Nof P) (stOf P η γ L k).2.1 *ᵥ u := fun u =>
      le_trans (mul_nonneg (by positivity) (Ellipsoid.dotProduct_self_nonneg' u)) (hlo u)
    have hq : 0 < vecL (Nof P) (orcOf P η γ L (stOf P η γ L k).1).2 ⬝ᵥ
        matL (Nof P) (stOf P η γ L k).2.1 *ᵥ vecL (Nof P) (orcOf P η γ L (stOf P η γ L k).1).2 := by
      have h1 : 0 < vecL (Nof P) (orcOf P η γ L (stOf P η γ L k).1).2 ⬝ᵥ
          vecL (Nof P) (orcOf P η γ L (stOf P η γ L k).1).2 :=
        Ellipsoid.dotProduct_self_pos ha0
      exact lt_of_lt_of_le (mul_pos (by positivity) h1) (hlo _)
    have hhi' : ∀ u, u ⬝ᵥ matL (Nof P) (stOf P η γ L k).2.1 *ᵥ u ≤ (2 ^ k * s) * (u ⬝ᵥ u) := hhi
    obtain ⟨hcb, hsb⟩ := clamp_bound hk hs1 hδ0 hδ1 hσ1
    have hBc : ∀ i, |Ellipsoid.stepCenter (vecL (Nof P) (stOf P η γ L k).1)
        (vecL (Nof P) (orcOf P η γ L (stOf P η γ L k).1).2) (matL (Nof P) (stOf P η γ L k).2.1) i| +
        2 / 2 ^ expP (Zof P η γ L) (Nof P) ≤ ((2 ^ expB (Zof P η γ L) (Nof P) : ℚ) : ℝ) := by
      intro i
      have h1 := Ellipsoid.abs_stepCenter_sub_le hsym hpsd hhi' hq i
        (c := vecL (Nof P) (stOf P η γ L k).1)
      have h2 := hcen i
      rw [hc0, Pi.zero_apply, sub_zero] at h2
      rw [hB]
      have h3 : |Ellipsoid.stepCenter (vecL (Nof P) (stOf P η γ L k).1)
          (vecL (Nof P) (orcOf P η γ L (stOf P η γ L k).1).2)
            (matL (Nof P) (stOf P η γ L k).2.1) i| ≤
          |Ellipsoid.stepCenter (vecL (Nof P) (stOf P η γ L k).1)
            (vecL (Nof P) (orcOf P η γ L (stOf P η γ L k).1).2)
              (matL (Nof P) (stOf P η γ L k).2.1) i -
              vecL (Nof P) (stOf P η γ L k).1 i| + |vecL (Nof P) (stOf P η γ L k).1 i| := by
        have := abs_sub_abs_le_abs_sub (Ellipsoid.stepCenter (vecL (Nof P) (stOf P η γ L k).1)
          (vecL (Nof P) (orcOf P η γ L (stOf P η γ L k).1).2) (matL (Nof P) (stOf P η γ L k).2.1) i)
          (vecL (Nof P) (stOf P η γ L k).1 i)
        linarith
      have h4 : 2 / 2 ^ expP (Zof P η γ L) (Nof P) = δ := rfl
      rw [h4]
      linarith
    have hBP : ∀ i j, |Ellipsoid.stepShape (vecL (Nof P) (orcOf P η γ L (stOf P η γ L k).1).2)
        (matL (Nof P) (stOf P η γ L k).2.1) i j| + 2 / 2 ^ expP (Zof P η γ L) (Nof P) ≤
        ((2 ^ expB (Zof P η γ L) (Nof P) : ℚ) : ℝ) := by
      intro i j
      rw [hB]
      exact (add_le_add (Ellipsoid.abs_stepShape_le hsym hpsd hhi' hq i j) le_rfl).trans hsb
    obtain ⟨hcl, hsh⟩ := stepL_spec hl1 hla hl2 hl3 hq hBc hBP
    refine ⟨⟨ha0, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [hnext]
      exact stepL_symm (c := (stOf P η γ L k).1) hl2 hl3 hsym
    · intro i
      rw [hnext]
      exact hcl i
    · intro i j
      rw [hnext]
      exact hsh i j
    · intro hf x hx
      exact hcut (by simpa using hf) x hx
    · intro ht x _ hlt
      exact (hobj ht).2 x (Set.mem_univ _) hlt
  -- The starting ellipsoid contains the set.
  have h0s : (matL (Nof P) (stOf P η γ L 0).2.1)ᵀ = matL (Nof P) (stOf P η γ L 0).2.1 := by
    rw [hP0, Matrix.transpose_smul, Matrix.transpose_one]
  have hquad0 : ∀ u, u ⬝ᵥ matL (Nof P) (stOf P η γ L 0).2.1 *ᵥ u = s * (u ⬝ᵥ u) := by
    intro u
    rw [hP0, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have h0C : ∀ x ∈ CSet P η γ L, Ellipsoid.Mem (vecL (Nof P) (stOf P η γ L 0).1)
      (matL (Nof P) (stOf P η γ L 0).2.1) x := by
    intro x hx
    rw [hc0, hP0]
    apply Ellipsoid.mem_zero_smul_one
    have hbox : ∀ j, |x j| ≤ 2 ^ (3 * Zof P η γ L ^ 2 + 1) := by
      intro j
      have := hx.box ((equiv (degsSpec P)).symm j)
      rw [ROf_cast] at this
      have hj : (x ∘ equiv (degsSpec P)) ((equiv (degsSpec P)).symm j) = x j := by
        exact congrArg x ((equiv (degsSpec P)).apply_symm_apply j)
      rw [hj] at this
      exact this
    calc x ⬝ᵥ x = ∑ j, x j * x j := rfl
      _ ≤ ∑ _j : Fin (Nof P), (2 : ℝ) ^ (3 * Zof P η γ L ^ 2 + 1) * 2 ^ (3 * Zof P η γ L ^ 2 + 1) :=
          Finset.sum_le_sum fun j _ => by
            rw [← abs_mul_abs_self]
            exact mul_le_mul (hbox j) (hbox j) (abs_nonneg _) (by positivity)
      _ = (Nof P : ℝ) * (2 ^ (3 * Zof P η γ L ^ 2 + 1)) ^ 2 := by simp [sq]
      _ ≤ s := ball_bound hZ (Nof_le hbud)
  -- The determinant drops below the volume of the ball.
  have hK : (1 - 3 * Ellipsoid.stepSize (Fin (Nof P)) / 4) ^ Kof P η γ L *
      (matL (Nof P) (stOf P η γ L 0).2.1).det <
      ((1 / 2 ^ (32 * Zof P η γ L ^ 4)) ^ 2) ^ Fintype.card (Fin (Nof P)) := by
    have hKeq : Kof P η γ L = 6 * Fintype.card (Fin (Nof P)) *
        (Nof P * (64 * Zof P η γ L ^ 4 + 8 * Zof P η γ L ^ 2 + 1)) := by
      simp only [Kof, expK, Fintype.card_fin]
      ring
    have hbase : 0 ≤ 1 - 3 * Ellipsoid.stepSize (Fin (Nof P)) / 4 := by
      have := Ellipsoid.stepSize_le (ι := Fin (Nof P))
      linarith
    rw [hP0, Matrix.det_smul, Matrix.det_one, mul_one, hKeq, pow_mul]
    calc ((1 - 3 * Ellipsoid.stepSize (Fin (Nof P)) / 4) ^ (6 * Fintype.card (Fin (Nof P)))) ^
          (Nof P * (64 * Zof P η γ L ^ 4 + 8 * Zof P η γ L ^ 2 + 1)) *
            s ^ Fintype.card (Fin (Nof P))
        ≤ (1 / 2) ^ (Nof P * (64 * Zof P η γ L ^ 4 + 8 * Zof P η γ L ^ 2 + 1)) *
            s ^ Fintype.card (Fin (Nof P)) := by
          gcongr
          exact Ellipsoid.pow_six_mul_card_le
      _ < _ := by
          rw [Fintype.card_fin]
          exact det_bound hN1
  have hδ₁ : (Fintype.card (Fin (Nof P)) : ℝ) * δ ≤
      Ellipsoid.stepSize (Fin (Nof P)) ^ 2 * (s / 4 ^ Kof P η γ L) / 8 := by
    rw [Fintype.card_fin, hσ]
    exact (δ_bounds hN1 hs1).1
  have hδ₂ : (Fintype.card (Fin (Nof P)) : ℝ) * δ ^ 2 ≤
      Ellipsoid.stepSize (Fin (Nof P)) ^ 4 * (s / 4 ^ Kof P η γ L) / 128 := by
    rw [Fintype.card_fin, hσ]
    exact (δ_bounds hN1 hs1).2
  obtain ⟨z, hball⟩ := ball_ok hP hbud hη hγ E' hE'
  obtain ⟨k, hk, hfeas, hle⟩ := Ellipsoid.exists_feasible_le (Kof P η γ L)
    (fun k => vecL (Nof P) (stOf P η γ L k).1)
    (fun k => vecL (Nof P) (orcOf P η γ L (stOf P η γ L k).1).2)
    (fun k => matL (Nof P) (stOf P η γ L k).2.1) (CSet P η γ L)
    (fun k => (orcOf P η γ L (stOf P η γ L k).1).1 = true) (fObj P) (lam := s) (Λ := s) (δ := δ)
    (r := 1 / 2 ^ (32 * Zof P η γ L ^ 4)) (v := P.objective E' + γ / 2) (z := z)
    hs0 h0s (fun u => (hquad0 u).ge) (fun u => (hquad0 u).le) h0C hstep hδ₁ hδ₂ (by positivity)
    hball hK
  exact ⟨k, hk, hfeas, by rw [← fObj_vecL]; exact hle⟩

/-- There is a coordinate: the moment of the variable `x₀`. -/
theorem Nof_pos (hP : P.Valid) : 0 < Nof P := by
  have hn : 0 < P.numVars := hP.numVars_pos
  have hℓ : 2 ≤ P.degree := hP.two_le_degree
  let m : Fin P.numVars →₀ ℕ := Finsupp.single ⟨0, hn⟩ 1
  have hm : m ∈ (monomialsLE (Fin P.numVars) P.degree).erase 0 := by
    rw [Finset.mem_erase, mem_monomialsLE]
    refine ⟨by simp [m], ?_⟩
    simp only [m, Finsupp.degree_single]
    omega
  exact Fin.pos_iff_nonempty.2 ⟨equiv (degsSpec P) (Sum.inl ⟨m, hm⟩)⟩

theorem best_spec_stOf : ((stOf P η γ L (Kof P η γ L)).2.2.1 = true ↔
      ∃ k < Kof P η γ L, (orcOf P η γ L (stOf P η γ L k).1).1 = true) ∧
    ((stOf P η γ L (Kof P η γ L)).2.2.1 = true → ∃ j < Kof P η γ L,
      (orcOf P η γ L (stOf P η γ L j).1).1 = true ∧
      (stOf P η γ L (Kof P η γ L)).2.2.2 = (stOf P η γ L j).1 ∧
      ∀ k < Kof P η γ L, (orcOf P η γ L (stOf P η γ L k).1).1 = true →
        objOf P (stOf P η γ L j).1 ≤ objOf P (stOf P η γ L k).1) :=
  best_spec _ _ _ _ _ _ _ _

/-- **The best center**, when some center is declared feasible: it is in the relaxed set, with
objective at most every competitor's plus `γ / 2`. -/
theorem best_good (hP : P.Valid) (hbud : BudgetOK P L) (hη : 0 < η) (hγ : 0 < γ)
    (hfound : (stOf P η γ L (Kof P η γ L)).2.2.1 = true) :
    InSet P.ineqList P.eqList P.degree ((η + γ / 2 : ℚ) : ℝ) (τOf P η γ L) (ROf P η γ L)
        (pt (degsSpec P) (stOf P η γ L (Kof P η γ L)).2.2.2) ∧
      ∀ E' : PseudoExpectation (Fin P.numVars) P.degree, E'.ApproxSatisfies P.system (η : ℝ) →
        obj (P.linearTerm.toPoly P.numVars) (P.squaredTerms.map fun q => (q.toPoly P.numVars))
          (ys (pt (degsSpec P) (stOf P η γ L (Kof P η γ L)).2.2.2)) ≤
          P.objective E' + γ / 2 := by
  have hN := Nof_pos hP
  obtain ⟨j, hj, hfeasj, hbest, hmin⟩ := best_spec_stOf.2 hfound
  rw [hbest]
  refine ⟨((orc_spec (η := η) (γ := γ) hP hbud hN j).2.2 hfeasj).1, fun E' hE' => ?_⟩
  obtain ⟨k, hk, hfeas, hle⟩ := exists_good hP hbud hη hγ hN E' hE'
  have h1 : (objOf P (stOf P η γ L j).1 : ℝ) ≤ objOf P (stOf P η γ L k).1 := by
    exact_mod_cast hmin k hk hfeas
  rw [obj_pt]
  exact h1.trans hle

/-- **No center declared feasible: no competitor.** Every competitor gives a ball of good points,
so the ellipsoid method declares a center feasible. -/
theorem not_found (hP : P.Valid) (hbud : BudgetOK P L) (hη : 0 < η) (hγ : 0 < γ)
    (hfound : (stOf P η γ L (Kof P η γ L)).2.2.1 = false)
    (E' : PseudoExpectation (Fin P.numVars) P.degree) : ¬ E'.ApproxSatisfies P.system (η : ℝ) := by
  intro hE'
  obtain ⟨k, hk, hfeas, -⟩ := exists_good hP hbud hη hγ (Nof_pos hP) E' hE'
  have := best_spec_stOf.1.2 ⟨k, hk, hfeas⟩
  rw [hfound] at this
  exact Bool.false_ne_true this

end Main

/-! ### The output -/

/-- **The algorithm is correct with every budget that suffices.** -/
theorem core_correct_of_budget (P : Problem) (hP : P.Valid) (η γ : ℚ) (hη : 0 < η) (hγ : 0 < γ)
    {L : ℕ} (hbud : BudgetOK P L) : Correct P η γ (core ((P, η, γ), L)) := by
  classical
  rw [core_eq η γ hP hbud]
  split_ifs with hfound
  swap
  · exact not_found hP hbud hη hγ (by simpa using hfound)
  obtain ⟨hin, hopt⟩ := best_good hP hbud hη hγ hfound
  generalize hb : (stOf P η γ L (Kof P η γ L)).2.2.2 = best at hin hopt
  have hZ : 4 ≤ Zof P η γ L := four_le_Zof
  have hη0 : (0 : ℝ) ≤ η := by exact_mod_cast hη.le
  have hγ0 : (0 : ℝ) < γ := by exact_mod_cast hγ
  have hlenP := lenP_le_Zof (P := P) (η := η) (γ := γ) (L := L)
  have hev : Even P.degree := hP.even_degree
  have he := hbud.enough
  have he' : Enough L P.numVars 0 P.degree :=
    ⟨he.deg, he.vars, by simpa using (Nat.one_le_pow _ _ (Nat.succ_pos _)).trans he.vars⟩
  have hL := budget_le_Zof (P := P) (η := η) (γ := γ) (L := L)
  set X := pt (degsSpec P) best
  set t : ℚ := 1 / 2 ^ (8 * Zof P η γ L ^ 2)
  set μ : (Fin P.numVars →₀ ℕ) → ℝ := fun m => (gridMoment (P.degree / 2) m : ℝ)
  set D : ℝ := 2 ^ (Zof P η γ L ^ 2)
  have ht : (0 : ℝ) < t := by simp only [t]; positivity
  have hR1 : (1 : ℝ) ≤ ROf P η γ L := by rw [ROf_cast]; exact one_le_pow₀ (by norm_num)
  have hq := totalDegree_obj_le hP
  have hsets : ∀ S ∈ sets P.ineqList P.degree, ∀ i ∈ S, (P.ineqList.get i).totalDegree ≠ 0 :=
    fun _ hS => totalDegree_ne_zero_of_mem_sets hS
  -- The grid moments.
  have hμ0 : μ 0 = 1 := by simp [μ]
  have hμ : MinEigGE (riesz μ) P.degree (gridEig P.numVars (P.degree / 2)) := by
    have := minEigGE_gridMoment (σ := Fin P.numVars) (P.degree / 2)
    rw [Nat.two_mul_div_two_of_even hev, Fintype.card_fin] at this
    exact this
  have hμb : ∀ m : Fin P.numVars →₀ ℕ, m.degree ≤ P.degree → |μ m| ≤ D := by
    intro m hm
    refine (abs_gridMoment_le _ m).trans ?_
    have hd : ((P.degree / 2 : ℕ) : ℝ) ≤ 2 ^ Zof P η γ L := by
      exact_mod_cast (Nat.div_le_self _ _).trans (he.deg.trans (by omega) |>.trans
        (Nat.lt_two_pow_self).le)
    calc ((P.degree / 2 : ℕ) : ℝ) ^ m.degree ≤ (2 ^ Zof P η γ L) ^ m.degree :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hd _
      _ ≤ (2 ^ Zof P η γ L) ^ Zof P η γ L :=
          pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (hm.trans (he.deg.trans (by omega)))
      _ = D := by rw [← pow_mul]; change _ = (2 : ℝ) ^ (Zof P η γ L ^ 2); rw [sq]
  have hτ : (τOf P η γ L : ℝ) ≤ t * gridEig P.numVars (P.degree / 2) := by
    rw [τOf_cast]
    simp only [t]
    push_cast
    exact τ_bound hZ ((numVars_le_length hP).trans hlenP) ((Nat.div_le_self _ _).trans
      (he.deg.trans (by omega)))
  have hW : ∀ S ∈ sets P.ineqList P.degree, coeffNorm1 (ListSystem.prod P.ineqList S) ≤
      2 ^ (encProblem P).length := fun S hS => (prod_bounds P (hsets S hS)).1
  have hdist : ∀ S ∈ sets P.ineqList P.degree, (Fintype.card (Fin P.numVars) + 1 : ℝ) ^ P.degree *
      ((t : ℝ) * ((2 ^ (encProblem P).length + 1) * D)) ^ 2 ≤
      ((γ - γ / 2) * ∏ i ∈ S, coeffNorm (P.ineqList.get i)) ^ 2 := by
    intro S hS
    have := t_bound₁ hZ (numVars_pow_le hbud) (two_pow_le hlenP) (by positivity) le_rfl
      (by positivity) (one_div_two_pow_Zof_le_prod hS) (γ_ge_Zof hγ)
    simpa [t] using this
  have hin' :
      InSet P.ineqList P.eqList P.degree ((η : ℝ) + γ / 2) (τOf P η γ L) (ROf P η γ L) X := by
    have := hin
    push_cast at this
    exact this
  have hdistH : ∀ h ∈ P.eqList, h.totalDegree ≤ P.degree → h ≠ 0 →
      (Fintype.card (Fin P.numVars) + 1 : ℝ) ^ P.degree *
        ((t : ℝ) * (2 ^ (encProblem P).length * D)) ^ 2 ≤ ((γ - γ / 2) * coeffNorm h) ^ 2 := by
    intro h hh _ h0
    have := t_bound₁ hZ (numVars_pow_le hbud) (two_pow_le hlenP) (by positivity) le_rfl
      (by positivity) (one_div_two_pow_Zof_le_coeffNorm hh h0) (γ_ge_Zof hγ)
    have h1 : (Fintype.card (Fin P.numVars) + 1 : ℝ) ^ P.degree *
        ((t : ℝ) * ((2 ^ (encProblem P).length + 1) * D)) ^ 2 ≤
        ((γ - γ / 2) * coeffNorm h) ^ 2 := by simpa [t] using this
    refine le_trans ?_ h1
    have hD : 0 ≤ D := (abs_nonneg _).trans (hμb 0 (by simp))
    have ht0 : (0 : ℝ) ≤ t := ht.le
    gcongr
    linarith
  obtain ⟨h0, hpsd, happ⟩ := output hin' hμ0 hμ hμb ht hτ hη0 (by positivity)
    (by linarith) hW hdist hP.const_nonneg (fun h hh => (eq_bounds P hh).1) hdistH
  simp only [Correct]
  refine ⟨PseudoExpectation.ofMoments _ h0 hpsd, ?_,
    happ, fun E' hE' => ?_⟩
  · -- The moments.
    refine ⟨fun α hα => ?_, coeff_outputL_of_lt he' (csOf P) best t⟩
    rw [PseudoExpectation.ofMoments_apply_monomial, mix_apply,
      coeff_outputL he' (csOf P) best t α hα, ys_pt]
    simp only [μ, t]
    push_cast
    rfl
  · -- Approximate optimality.
    have hobj : P.objective (PseudoExpectation.ofMoments _ h0 hpsd) =
        obj (P.linearTerm.toPoly P.numVars) (P.squaredTerms.map fun q => (q.toPoly P.numVars))
          (mix t μ (ys X)) := by
      rw [objective_eq, obj, List.map_map, List.map_map]
      rfl
    have hmix := abs_obj_mix_sub_le hR1 hin'.box hμb ht.le hq
    have hbound : (t : ℝ) * ((ROf P η γ L : ℝ) + D) * (coeffNorm1 (P.linearTerm.toPoly P.numVars) +
        2 * ((ROf P η γ L : ℝ) + D) *
          ((P.squaredTerms.map fun q => (q.toPoly P.numVars)).map fun q => coeffNorm1 q ^ 2).sum) ≤
        γ / 2 := by
      rw [ROf_cast]
      have := t_bound₂ hZ ((coeffNorm1_obj_le List.mem_cons_self).trans
        (two_pow_le ((length_encRaw_obj_le List.mem_cons_self).trans hlenP)))
        ((sum_sq_obj_le P).trans (two_pow_le (by omega))) le_rfl (by positivity) (γ_ge_Zof hγ)
      simpa [t] using this
    have h2 := hopt E' hE'
    rw [hobj]
    have := (abs_le.1 hmix).2
    linarith

/-- **The algorithm is correct**, with the budget `SoS.Solver.budget`. -/
theorem core_correct (P : Problem) (hP : P.Valid) (η γ : ℚ) (hη : 0 < η) (hγ : 0 < γ) :
    Correct P η γ (core ((P, η, γ), budget (P, η, γ))) :=
  core_correct_of_budget P hP η γ hη hγ (budgetOK_budget hP (η, γ))

end SoS.Solver.Correctness
