module

public import SumOfSquaresSolver.Algorithm.PolyTime
public import SumOfSquaresSolver.Algorithm.Padding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# The budget suffices

For a valid problem, every budget `L` that suffices (`SoS.Solver.Correctness.BudgetOK`) cuts
nothing: the number of variables and the degree are not capped, and the budgeted lists of
`SumOfSquaresSolver/Algorithm/Core.lean` are the exact ones
(`SoS.Solver.Correctness.ctx_eq_of_budget`). Every `L ≥ (n + m + 2)^(ℓ + 1), (|P| + 2)^min(m, ℓ)`
suffices, for `n` variables and `m` inequalities (`SoS.Solver.Correctness.budgetOK_of_le`), and so
does `SoS.Solver.budget` (`SoS.Solver.Correctness.budgetOK_budget`). On the way: the lengths of the
encodings of a problem's parts, and the number of variables of a valid problem
(`SoS.Solver.Correctness.numVars_le_length`, from its ball constraint).
-/

@[expose] public section

namespace SoS.Solver.Correctness

open MvPolynomial SoS.Solver.Poly SoS.Solver.Coords SoS.Solver.Oracle SoS.Solver.Loop
  SoS.Solver.Core SoS.Solver.Lifted
open SoS.Solver.Encoding (encRat)

/-! ### Sizes of the encodings -/

theorem encProblem_apply (P : Problem) : encProblem P = SoS.Solver.PolyTime.encProblemM P := rfl

theorem length_encProblem (P : Problem) : (encProblem P).length =
    2 * (Turing.MultiTapeTM.encNat P.numVars).length + 1 +
      (2 * (Turing.MultiTapeTM.encNat P.degree).length + 1 +
        (2 * (2 * (Turing.MultiTapeTM.encList encRaw P.ineqs).length + 1 +
            (Turing.MultiTapeTM.encList encRaw P.eqs).length) + 1 +
          (2 * (encRaw P.linearTerm).length + 1 +
            (Turing.MultiTapeTM.encList encRaw P.squaredTerms).length))) := by
  rw [encProblem_apply]
  simp only [SoS.Solver.PolyTime.encProblemM, Turing.MultiTapeTM.length_encPair]

theorem length_encList_le_of_mem {α : Type} (e : α ↪ List Bool) {l : List α} {a : α}
    (ha : a ∈ l) : (e a).length ≤ (Turing.MultiTapeTM.encList e l).length :=
  Turing.MultiTapeTM.SizedListEncoding.length_elem_le l a ha

theorem length_le_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    l.length ≤ (Turing.MultiTapeTM.encList e l).length :=
  Turing.MultiTapeTM.SizedListEncoding.length_le (encA := e)
    (encL := Turing.MultiTapeTM.encList e) l

/-- The constraints are no longer than the problem. -/
theorem length_encList_ineqs_le (P : Problem) :
    (Turing.MultiTapeTM.encList encRaw P.ineqs).length ≤ (encProblem P).length := by
  rw [length_encProblem]; omega

/-- The equalities are no longer than the problem. -/
theorem length_encList_eqs_le (P : Problem) :
    (Turing.MultiTapeTM.encList encRaw P.eqs).length ≤ (encProblem P).length := by
  rw [length_encProblem]; omega

theorem length_encRaw_le_of_mem_eqs {P : Problem} {f : RawPoly} (hf : f ∈ P.eqs) :
    (encRaw f).length ≤ (encProblem P).length :=
  (length_encList_le_of_mem encRaw hf).trans (length_encList_eqs_le P)

theorem length_encRaw_le_of_mem {P : Problem} {f : RawPoly} (hf : f ∈ P.ineqs) :
    (encRaw f).length ≤ (encProblem P).length :=
  (length_encList_le_of_mem encRaw hf).trans (length_encList_ineqs_le P)

theorem length_le_encRaw (f : RawPoly) : f.length ≤ (encRaw f).length :=
  length_le_encList _ f

theorem length_ineqs_le (P : Problem) : P.ineqs.length ≤ (encProblem P).length :=
  (length_le_encList encRaw _).trans (length_encList_ineqs_le P)

/-- The objective polynomials are no longer than the problem. -/
theorem length_encRaw_obj_le {P : Problem} {q : RawPoly} (hq : q ∈ P.linearTerm :: P.squaredTerms) :
    (encRaw q).length ≤ (encProblem P).length := by
  rw [length_encProblem]
  rcases List.mem_cons.1 hq with rfl | hq
  · omega
  · have := length_encList_le_of_mem encRaw hq
    omega

/-! ### The number of variables -/

theorem le_card_support_ball (n : ℕ) (B : ℝ) :
    n ≤ (C B - ∑ i : Fin n, X i ^ 2 : MvPolynomial (Fin n) ℝ).support.card := by
  classical
  have hsub : (Finset.univ.image fun i : Fin n => Finsupp.single i 2) ⊆
      (C B - ∑ i : Fin n, X i ^ 2 : MvPolynomial (Fin n) ℝ).support := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    rw [mem_support_iff, AddMonoidAlgebra.coeff_sub_apply, coeff_C, coeff_sum]
    have : ∑ j : Fin n, (X j ^ 2 : MvPolynomial (Fin n) ℝ).coeff (Finsupp.single i 2) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp [X_pow_eq_monomial, coeff_monomial]
      · intro j _ hj
        rw [X_pow_eq_monomial, coeff_monomial, ite_eq_right]
        intro h
        exact hj (Finsupp.single_left_injective (by norm_num) h)
      · simp
    rw [this, ite_eq_right (fun h => absurd (Finsupp.single_eq_zero.1 h.symm) (by norm_num))]
    norm_num
  have hinj : Function.Injective fun i : Fin n => Finsupp.single i 2 :=
    Finsupp.single_left_injective (by norm_num)
  calc n = (Finset.univ.image fun i : Fin n => Finsupp.single i 2).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := Finset.card_le_card hsub

/-- **The number of variables of a valid problem** is at most its size: the explicit bound has a
term for each variable. -/
theorem numVars_le_length {P : Problem} (hP : P.Valid) : P.numVars ≤ (encProblem P).length := by
  obtain ⟨-, -, -, ⟨B, hB⟩, -⟩ := hP
  obtain ⟨f, hf, hfB⟩ := List.mem_map.1 hB
  calc P.numVars ≤ (f.toPoly P.numVars).support.card := by rw [hfB]; exact le_card_support_ball _ _
    _ ≤ f.length := card_support_toPoly_le _ _
    _ ≤ (encRaw f).length := length_le_encRaw f
    _ ≤ (encProblem P).length := length_encRaw_le_of_mem hf

/-! ### The budget -/

/-- The capped degrees of the constraints. -/
def degs (P : Problem) : List ℕ := P.ineqs.map (degCap P.numVars (P.degree + 1))

theorem degsSpec (P : Problem) : DegsSpec P.ineqList P.degree (degs P) := by
  refine ⟨by simp [degs, Problem.ineqList], fun i => ?_⟩
  have hi : (i : ℕ) < P.ineqs.length := by simpa [Problem.ineqList] using i.isLt
  rw [degs, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, degCap_eq,
    degree_eq_totalDegree]
  change _ = min (P.degree + 1) ((P.ineqs.map (RawPoly.toPoly P.numVars))[(i : ℕ)]).totalDegree
  rw [List.getElem_map]

theorem budget_eq (P : Problem) (ηγ : ℚ × ℚ) :
    budget (P, ηγ) = ((encProblem P).length + 2) ^ (P.degree + 1) := rfl

theorem le_budget {P : Problem} (ηγ : ℚ × ℚ) {a : ℕ} (ha : a ≤ (encProblem P).length) (k : ℕ)
    (hk : k ≤ P.degree + 1) : (a + 1) ^ k ≤ budget (P, ηγ) := by
  rw [budget_eq]
  calc (a + 1) ^ k ≤ ((encProblem P).length + 2) ^ k := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hk

/-- **The budget is enough** for a valid problem. -/
theorem enough {P : Problem} (hP : P.Valid) (ηγ : ℚ × ℚ) :
    Enough (budget (P, ηγ)) P.numVars (degs P).length P.degree := by
  refine ⟨?_, le_budget ηγ (numVars_le_length hP) _ (by omega),
    le_budget ηγ (by simpa [degs] using length_ineqs_le P) _ (by omega)⟩
  calc P.degree ≤ 2 ^ P.degree := (Nat.lt_two_pow_self).le
    _ = (1 + 1) ^ P.degree := by norm_num
    _ ≤ budget (P, ηγ) := le_budget (P := P) (a := 1) ηγ (by
        have := length_encProblem P
        omega) P.degree (by omega)

/-- **The products of the lengths of the constraints of a set** are at most `(|P| + 1)^min(m, ℓ)`,
for `m` inequalities and degree `ℓ`. -/
theorem prod_pick_le_pow (P : Problem) :
    ∀ S ∈ sets (P.ineqs.map (RawPoly.toPoly P.numVars)) P.degree,
      ((pick P.ineqs (ind S)).map List.length).prod ≤
        ((encProblem P).length + 1) ^ min P.ineqs.length P.degree := by
  intro S hS
  have hlen : ∀ k ∈ (pick P.ineqs (ind S)).map List.length, k ≤ (encProblem P).length := by
    intro k hk
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hk
    exact (length_le_encRaw f).trans (length_encRaw_le_of_mem (mem_pick hf))
  have hcard : S.card ≤ min P.ineqs.length P.degree := by
    refine le_min ?_ (card_le_of_mem_sets hS)
    calc S.card ≤ Fintype.card (Fin (P.ineqs.map (RawPoly.toPoly P.numVars)).length) :=
          Finset.card_le_univ S
      _ = P.ineqs.length := by simp
  calc ((pick P.ineqs (ind S)).map List.length).prod
      ≤ (encProblem P).length ^ ((pick P.ineqs (ind S)).map List.length).length :=
        List.prod_le_pow_length _ _ hlen
    _ ≤ ((encProblem P).length + 1) ^ min P.ineqs.length P.degree := by
        rw [List.length_map, length_pick _ (by simp) S]
        calc (encProblem P).length ^ S.card ≤ ((encProblem P).length + 1) ^ S.card :=
              Nat.pow_le_pow_left (by omega) _
          _ ≤ _ := Nat.pow_le_pow_right (by omega) hcard

/-- **The products are within the budget.** -/
theorem prod_pick_le {P : Problem} (ηγ : ℚ × ℚ) :
    ∀ S ∈ sets (P.ineqs.map (RawPoly.toPoly P.numVars)) P.degree,
      ((pick P.ineqs (ind S)).map List.length).prod ≤ budget (P, ηγ) := fun S hS =>
  (prod_pick_le_pow P S hS).trans (le_budget ηγ le_rfl _ (by omega))

/-- **A budget `L` that suffices** for the problem `P`: it covers the degree and the monomials in
the variables and in the constraints (`SoS.Solver.Core.Enough`), and the products of the lengths of
the constraints of every set (`SoS.Solver.Core.setDataSpec`). With such a budget nothing is cut
(`SoS.Solver.Correctness.ctx_eq_of_budget`), and the algorithm is correct
(`SoS.Solver.Correctness.core_correct_of_budget`). -/
structure BudgetOK (P : Problem) (L : ℕ) : Prop where
  enough : Enough L P.numVars (degs P).length P.degree
  prod : ∀ S ∈ sets (P.ineqs.map (RawPoly.toPoly P.numVars)) P.degree,
    ((pick P.ineqs (ind S)).map List.length).prod ≤ L

/-- `SoS.Solver.budget` suffices. -/
theorem budgetOK_budget {P : Problem} (hP : P.Valid) (ηγ : ℚ × ℚ) :
    BudgetOK P (budget (P, ηγ)) :=
  ⟨enough hP ηγ, prod_pick_le ηγ⟩

theorem BudgetOK.numVars_le {P : Problem} (hP : P.Valid) {L : ℕ} (hL : BudgetOK P L) :
    P.numVars ≤ L := by
  have h2 : 2 ≤ P.degree := hP.two_le_degree
  calc P.numVars ≤ (P.numVars + 1) ^ 1 := by rw [pow_one]; omega
    _ ≤ (P.numVars + 1) ^ P.degree := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ L := hL.enough.vars

/-- **A budget that suffices**: `L ≥ (n + m + 2)^(ℓ + 1)` and `L ≥ (|P| + 2)^min(m, ℓ)`, for `n`
variables, `m` inequalities, and degree `ℓ`. -/
theorem budgetOK_of_le {P : Problem} {L : ℕ}
    (h1 : (P.numVars + P.ineqs.length + 2) ^ (P.degree + 1) ≤ L)
    (h2 : ((encProblem P).length + 2) ^ min P.ineqs.length P.degree ≤ L) : BudgetOK P L := by
  have hpow : ∀ a ≤ P.numVars + P.ineqs.length + 1, (a + 1) ^ P.degree ≤ L := fun a ha =>
    calc (a + 1) ^ P.degree ≤ (P.numVars + P.ineqs.length + 2) ^ P.degree :=
          Nat.pow_le_pow_left (by omega) _
      _ ≤ (P.numVars + P.ineqs.length + 2) ^ (P.degree + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ L := h1
  refine ⟨⟨?_, hpow _ (by omega), hpow _ (by simp only [degs, List.length_map]; omega)⟩,
    fun S hS => (prod_pick_le_pow P S hS).trans ((Nat.pow_le_pow_left (by omega) _).trans h2)⟩
  calc P.degree ≤ 2 ^ P.degree := (Nat.lt_two_pow_self).le
    _ = (1 + 1) ^ P.degree := by norm_num
    _ ≤ L := hpow 1 (by omega)

/-- **The context, for a valid problem and a budget that suffices**: nothing is cut. -/
theorem ctx_eq_of_budget {P : Problem} (hP : P.Valid) (ηγ : ℚ × ℚ) {L : ℕ} (hL : BudgetOK P L) :
    ctx ((P, ηγ), L) = (P.numVars, coordsL P.numVars P.degree (degs P),
      Mono.all P.numVars (P.degree / 2),
      setData P.numVars P.degree (degs P) (fun v => prodRaw P.numVars L (pick P.ineqs v))
        (fun v => ((pick P.ineqs v).map (normSq P.numVars)).prod) ++
        eqData P.numVars P.degree P.eqs,
      P.linearTerm, P.squaredTerms, ηγ.1 + ηγ.2 / 2,
      1 / 2 ^ (16 * sizeZ (P, ηγ) L ^ 4),
      2 ^ (3 * sizeZ (P, ηγ) L ^ 2 + 1)) := by
  have he := hL.enough
  have hn : min L P.numVars = P.numVars := min_eq_right (hL.numVars_le hP)
  have hl : min L P.degree = P.degree := min_eq_right he.deg
  have he' : Enough L P.numVars 0 P.degree :=
    ⟨he.deg, he.vars, by simpa using (Nat.one_le_pow _ _ (Nat.succ_pos _)).trans he.vars⟩
  have hds : P.ineqs.map (degCap P.numVars (P.degree + 1)) = degs P := rfl
  simp only [ctx, hn, hl, hds]
  rw [coordsB_eq he, allB_eq_of_le he' (Nat.div_le_self _ _), setDataB_eq he, eqDataB_eq he']

end SoS.Solver.Correctness
