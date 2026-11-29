module

public import SumOfSquaresSolver.Algorithm.Budget
public import SumOfSquaresSolver.Algorithm.Parameters

/-!
# Sizes of a valid input

Every quantity of the argument lies between `2^-Z` and `2^(Z²)`, for the size
`Z = |x| + L + 4` of the input and the budget (`SoS.Solver.Correctness.Zof`): the sizes of rational
numbers from their encodings, the coefficient norms of raw polynomials, the norms of the products of
inequalities and of the equalities (`SoS.Solver.Correctness.prod_bounds`,
`SoS.Solver.Correctness.eq_bounds`), the objective, the accuracies, and the dimension `N` of the
coordinates (`SoS.Solver.Correctness.Nof_le`).
-/

@[expose] public section

namespace SoS.Solver.Correctness

open MvPolynomial SoS.Solver.Poly SoS.Solver.Coords SoS.Solver.Oracle SoS.Solver.Loop
  SoS.Solver.Core SoS.Solver.Lifted
open SoS.Solver.Encoding (encRat)

/-! ### Sizes of numbers -/

theorem abs_le_two_pow_length (q : ℚ) : |(q : ℝ)| ≤ 2 ^ (encRat q).length := by
  have hlen : (encRat q).length = 2 * (q.num.natAbs.size + 1) + 1 +
      (Turing.MultiTapeTM.encNat q.den).length := by
    have : (encRat q).length =
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encIntBin Turing.MultiTapeTM.encNat
          (q.num, q.den)).length := rfl
    rw [this, Turing.MultiTapeTM.length_encPair, Turing.MultiTapeTM.length_encIntBin]
  have hnum : (q.num.natAbs : ℝ) < 2 ^ q.num.natAbs.size := by exact_mod_cast Nat.lt_size_self _
  have hq : |(q : ℝ)| ≤ q.num.natAbs := by
    have h1 : (q : ℝ) = q.num / q.den := by exact_mod_cast (Rat.num_div_den q).symm
    have h2 : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
    have h3 : |(q.num : ℝ)| = q.num.natAbs := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h1, abs_div, h3, abs_of_pos (by linarith : (0 : ℝ) < q.den)]
    exact div_le_self (by positivity) h2
  calc |(q : ℝ)| ≤ q.num.natAbs := hq
    _ ≤ 2 ^ q.num.natAbs.size := hnum.le
    _ ≤ 2 ^ (encRat q).length := pow_le_pow_right₀ (by norm_num) (by omega)

theorem one_le_length_encRat (q : ℚ) : 1 ≤ (encRat q).length := by
  have : (encRat q).length =
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encIntBin Turing.MultiTapeTM.encNat
        (q.num, q.den)).length := rfl
  rw [this, Turing.MultiTapeTM.length_encPair]
  omega

theorem den_le_two_pow_length (q : ℚ) : (q.den : ℝ) ≤ 2 ^ (encRat q).length := by
  have hlen : (Turing.MultiTapeTM.encNat q.den).length ≤ (encRat q).length := by
    have : (encRat q).length =
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encIntBin Turing.MultiTapeTM.encNat
          (q.num, q.den)).length := rfl
    rw [this, Turing.MultiTapeTM.length_encPair]
    dsimp only
    omega
  have h1 : (q.den : ℝ) < 2 ^ (Turing.MultiTapeTM.encNat q.den).length := by
    have : q.den < 2 ^ q.den.size := Nat.lt_size_self _
    have h2 : (Turing.MultiTapeTM.encNat q.den).length = q.den.size := by
      rw [Turing.MultiTapeTM.encNat_apply, Nat.size_eq_bits_len]
    rw [h2]
    exact_mod_cast this
  exact h1.le.trans (pow_le_pow_right₀ (by norm_num) hlen)

/-- A positive rational is at least `2^-|q|`. -/
theorem two_pow_inv_le {q : ℚ} (hq : 0 < q) : 1 / 2 ^ (encRat q).length ≤ (q : ℝ) := by
  have h1 : (q : ℝ) = q.num / q.den := by exact_mod_cast (Rat.num_div_den q).symm
  have hnum : (1 : ℝ) ≤ q.num := by exact_mod_cast Rat.num_pos.2 hq
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [h1, div_le_div_iff₀ (by positivity) hd]
  calc 1 * (q.den : ℝ) ≤ 2 ^ (encRat q).length := by rw [one_mul]; exact den_le_two_pow_length q
    _ ≤ q.num * 2 ^ (encRat q).length := le_mul_of_one_le_left (by positivity) hnum

theorem sum_two_pow_le (l : List ℕ) (hl : ∀ a ∈ l, 1 ≤ a) :
    (l.map fun a => (2 : ℝ) ^ a).sum ≤ 2 ^ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, pow_add]
    have ha := hl a List.mem_cons_self
    have h1 := ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
    have h2 : (2 : ℝ) ≤ 2 ^ a := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
    rcases eq_or_ne l [] with rfl | hne
    · simp
    · have h3 : (2 : ℝ) ≤ 2 ^ l.sum := by
        obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil l hne
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ l.sum := pow_le_pow_right₀ (by norm_num)
            ((hl b (List.mem_cons_of_mem _ hb)).trans (List.le_sum_of_mem hb))
      nlinarith

/-! ### Coefficient norms of raw polynomials -/

/-- The sum of the absolute values of the coefficients of the terms. -/
def rawNorm1 (p : RawPoly) : ℝ := (p.map fun t => |(t.2 : ℝ)|).sum

theorem rawNorm1_le (p : RawPoly) : rawNorm1 p ≤ 2 ^ (encRaw p).length := by
  have h1 : rawNorm1 p ≤ ((p.map fun t => (encRat t.2).length).map fun a => (2 : ℝ) ^ a).sum := by
    rw [rawNorm1, List.map_map]
    exact List.sum_le_sum fun t _ => abs_le_two_pow_length t.2
  refine h1.trans ((sum_two_pow_le _ fun a ha => ?_).trans (pow_le_pow_right₀ (by norm_num) ?_))
  · obtain ⟨t, -, rfl⟩ := List.mem_map.1 ha
    exact one_le_length_encRat _
  · calc (p.map fun t => (encRat t.2).length).sum ≤ (p.map fun t => (encTerm t).length).sum :=
          List.sum_le_sum fun t _ => by simp
      _ ≤ (encRaw p).length := Turing.MultiTapeTM.sum_length_le_length_encList encTerm p

theorem coeffNorm1_toPoly_le (n : ℕ) (p : RawPoly) :
    coeffNorm1 (p.toPoly n) ≤ rawNorm1 p := by
  rw [toPoly_eq_sum_monomial]
  refine (coeffNorm1_list_sum_le _).trans (le_of_eq ?_)
  rw [List.map_map, rawNorm1]
  congr 1
  exact List.map_congr_left fun t _ => by simp [coeffNorm1_monomial]

theorem denProd_le (l : List ℚ) :
    (PolyTime.denProd l : ℝ) ≤
      2 ^ (l.map fun q => (encRat q).length).sum := by
  induction l with
  | nil => simp [PolyTime.denProd]
  | cons q l ih =>
    have h : (PolyTime.denProd (q :: l) : ℝ) =
        q.den * PolyTime.denProd l := by
      simp [PolyTime.denProd]
    rw [h, List.map_cons, List.sum_cons, pow_add]
    exact mul_le_mul (den_le_two_pow_length q) ih (by exact_mod_cast
      (PolyTime.denProd_pos l).le) (by positivity)

/-- **A nonzero raw polynomial has a coefficient at least `2^-|p|`**, so its norm is at least
that. -/
theorem two_pow_inv_le_coeffNorm (n : ℕ) {p : RawPoly} (hp : p.toPoly n ≠ 0) :
    1 / 2 ^ (encRaw p).length ≤ coeffNorm (p.toPoly n) := by
  classical
  obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.1 hp
  set l := (p.filter fun t => expo n t.1 = List.ofFn s).map Prod.snd
  have hc : (p.toPoly n).coeff s = (l.sum : ℝ) := by
    rw [← toFinsupp_ofFn s, coeff_toPoly p (by simp), coeff]
  -- The coefficient is an integer over the product of the denominators.
  have hsum := PolyTime.sum_eq_div_denProd l
  set D := PolyTime.denProd l
  set z := (l.map fun q => q.num * (D / q.den)).sum
  have hD : (0 : ℝ) < D := by exact_mod_cast PolyTime.denProd_pos l
  have hz : z ≠ 0 := by
    intro h0
    apply hs
    rw [hc, hsum, h0]
    simp
  have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hz
  have hlen : (l.map fun q => (encRat q).length).sum ≤ (encRaw p).length := by
    calc (l.map fun q => (encRat q).length).sum
        ≤ (p.map fun t => (encRat t.2).length).sum := by
          rw [List.map_map]
          exact (List.filter_sublist.map _).sum_le_sum (fun _ _ => Nat.zero_le _)
      _ ≤ (p.map fun t => (encTerm t).length).sum :=
          List.sum_le_sum fun t _ => by simp
      _ ≤ (encRaw p).length := Turing.MultiTapeTM.sum_length_le_length_encList encTerm p
  have hDle : (D : ℝ) ≤ 2 ^ (encRaw p).length :=
    (denProd_le l).trans (pow_le_pow_right₀ (by norm_num) hlen)
  have hcR : ((p.toPoly n).coeff s) = (z : ℝ) / D := by
    rw [hc, hsum]
    push_cast
    rfl
  refine le_trans ?_ (abs_coeff_le_coeffNorm _ s)
  rw [hcR, abs_div, abs_of_pos hD, div_le_div_iff₀ (by positivity) hD]
  calc 1 * (D : ℝ) ≤ 2 ^ (encRaw p).length := by rw [one_mul]; exact hDle
    _ ≤ |(z : ℝ)| * 2 ^ (encRaw p).length := le_mul_of_one_le_left (by positivity) hz1

/-! ### Sizes for a valid problem -/

theorem sum_le_sum_ineqs (n : ℕ) (As : List RawPoly)
    (S : Finset (Fin (As.map (RawPoly.toPoly n)).length)) (g : RawPoly → ℕ) :
    ∑ i ∈ S, g (As.getD i []) ≤ (As.map g).sum := by
  calc ∑ i ∈ S, g (As.getD i []) ≤ ∑ i : Fin (As.map (RawPoly.toPoly n)).length, g (As.getD i []) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = (As.map g).sum := by
        rw [Coords.sum_map_getElem]
        refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun i => ?_
        have hi : (i : ℕ) < As.length := by simpa using i.isLt
        simp [List.getElem?_eq_getElem hi]

/-- The constraints of a set are together no longer than the problem. -/
theorem sum_length_le (P : Problem) (S : Finset (Fin P.ineqList.length)) :
    ∑ i ∈ S, (encRaw (P.ineqs.getD i [])).length ≤ (encProblem P).length :=
  (sum_le_sum_ineqs P.numVars P.ineqs S fun f => (encRaw f).length).trans
    ((Turing.MultiTapeTM.sum_length_le_length_encList encRaw _).trans (length_encList_ineqs_le P))

theorem system_get (P : Problem) (i : Fin P.ineqList.length) :
    P.ineqList.get i = (P.ineqs.getD i []).toPoly P.numVars :=
  get_map_toPoly P.numVars P.ineqs i

theorem coeffNorm1_get_le (P : Problem) (i : Fin P.ineqList.length) :
    coeffNorm1 (P.ineqList.get i) ≤ 2 ^ (encRaw (P.ineqs.getD i [])).length := by
  rw [system_get]
  exact (coeffNorm1_toPoly_le _ _).trans (rawNorm1_le _)

/-- **The sizes of the equalities**: `‖h‖₁ ≤ 2^|P|` and, for `h ≠ 0`, `2^-|P| ≤ ‖h‖₂`. -/
theorem eq_bounds (P : Problem) {h : MvPolynomial (Fin P.numVars) ℝ} (hh : h ∈ P.eqList) :
    coeffNorm1 h ≤ 2 ^ (encProblem P).length ∧
      (h ≠ 0 → 1 / 2 ^ (encProblem P).length ≤ coeffNorm h) := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hh
  have hlen := length_encRaw_le_of_mem_eqs hp
  refine ⟨(coeffNorm1_toPoly_le _ _).trans ((rawNorm1_le _).trans
    (pow_le_pow_right₀ (by norm_num) hlen)), fun h0 => ?_⟩
  refine le_trans ?_ (two_pow_inv_le_coeffNorm _ h0)
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hlen)

/-- **The sizes of the products of constraints**: `‖∏ fᵢ‖₁ ≤ 2^|P|` and
`2^-|P| ≤ ∏ ‖fᵢ‖₂ ≤ 2^|P|` for every set of nonconstant constraints. -/
theorem prod_bounds (P : Problem) {S : Finset (Fin P.ineqList.length)}
    (hS : ∀ i ∈ S, (P.ineqList.get i).totalDegree ≠ 0) :
    coeffNorm1 (ListSystem.prod P.ineqList S) ≤ 2 ^ (encProblem P).length ∧
      ∏ i ∈ S, coeffNorm (P.ineqList.get i) ≤ 2 ^ (encProblem P).length ∧
      1 / 2 ^ (encProblem P).length ≤ ∏ i ∈ S, coeffNorm (P.ineqList.get i) := by
  have hsum := sum_length_le P S
  have hpow : ∏ i ∈ S, (2 : ℝ) ^ (encRaw (P.ineqs.getD i [])).length ≤
      2 ^ (encProblem P).length := by
    rw [Finset.prod_pow_eq_pow_sum]
    exact pow_le_pow_right₀ (by norm_num) hsum
  refine ⟨?_, ?_, ?_⟩
  · rw [ListSystem.prod]
    refine (coeffNorm1_prod_le _ _).trans ((Finset.prod_le_prod₀ (fun _ _ => coeffNorm1_nonneg _)
      fun i _ => coeffNorm1_get_le P i).trans hpow)
  · exact (Finset.prod_le_prod₀ (fun _ _ => coeffNorm_nonneg _) fun i _ =>
      (coeffNorm_le_coeffNorm1 _).trans (coeffNorm1_get_le P i)).trans hpow
  · have hlow : ∀ i ∈ S, 1 / 2 ^ (encRaw (P.ineqs.getD i [])).length ≤
        coeffNorm (P.ineqList.get i) := by
      intro i hi
      rw [system_get]
      refine two_pow_inv_le_coeffNorm _ fun h0 => hS i hi ?_
      rw [system_get, h0, totalDegree_zero]
    calc 1 / 2 ^ (encProblem P).length ≤ ∏ i ∈ S, 1 / (2 : ℝ) ^
          (encRaw (P.ineqs.getD i [])).length := by
          rw [Finset.prod_div_distrib, Finset.prod_const_one]
          exact one_div_le_one_div_of_le (by positivity) hpow
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) hlow

/-- The objective polynomials have `‖q‖₁ ≤ 2^|q|`. -/
theorem coeffNorm1_obj_le {P : Problem} {q : RawPoly} (_hq : q ∈ P.linearTerm :: P.squaredTerms) :
    coeffNorm1 (q.toPoly P.numVars) ≤ 2 ^ (encRaw q).length :=
  (coeffNorm1_toPoly_le _ _).trans (rawNorm1_le _)

theorem sum_sq_obj_le (P : Problem) :
    ((P.squaredTerms.map fun q => (q.toPoly P.numVars)).map fun q => coeffNorm1 q ^ 2).sum ≤
      2 ^ (3 * (encProblem P).length) := by
  have h1 : ((P.squaredTerms.map fun q => (q.toPoly P.numVars)).map fun q => coeffNorm1 q ^ 2).sum ≤
      ((P.squaredTerms.map fun q => 2 * (encRaw q).length + 1).map fun a => (2 : ℝ) ^ a).sum := by
    rw [List.map_map, List.map_map]
    refine List.sum_le_sum fun q hq => ?_
    simp only [Function.comp]
    have h := coeffNorm1_obj_le (P := P) (List.mem_cons_of_mem _ hq)
    calc coeffNorm1 (q.toPoly P.numVars) ^ 2 ≤ (2 ^ (encRaw q).length) ^ 2 :=
          pow_le_pow_left₀ (coeffNorm1_nonneg _) h 2
      _ = 2 ^ (2 * (encRaw q).length) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (2 * (encRaw q).length + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  refine h1.trans ((sum_two_pow_le _ fun a ha => ?_).trans (pow_le_pow_right₀ (by norm_num) ?_))
  · obtain ⟨q, -, rfl⟩ := List.mem_map.1 ha
    omega
  · have h2 := Turing.MultiTapeTM.sum_length_le_length_encList encRaw P.squaredTerms
    have h3 := length_le_encList encRaw P.squaredTerms
    have h4 : (Turing.MultiTapeTM.encList encRaw P.squaredTerms).length ≤
        (encProblem P).length := by
      rw [length_encProblem]
      omega
    have h5 : (P.squaredTerms.map fun q => 2 * (encRaw q).length + 1).sum =
        2 * (P.squaredTerms.map fun q => (encRaw q).length).sum + P.squaredTerms.length := by
      clear h1 h2 h3 h4
      induction P.squaredTerms with
      | nil => simp
      | cons q l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
    omega

/-! ### The size `Z` and the dimension -/

section Defs

variable (P : Problem) (η γ : ℚ) (L : ℕ)

/-- The size `Z = |x| + L + 4` of the input and the budget; every quantity of the argument is
between `2^-Z` and `2^(Z²)`. -/
def Zof : ℕ := sizeZ (P, η, γ) L

/-- The coordinates. -/
def csOf : List Crd := coordsL P.numVars P.degree (degs P)

/-- The dimension. -/
def Nof : ℕ := (csOf P).length

end Defs

/-! ### The size `Z` of a valid input -/

section Sizes

variable {P : Problem} {η γ : ℚ} {L : ℕ}

theorem length_encInput (P : Problem) (η γ : ℚ) : (encInput (P, η, γ)).length =
    2 * (encProblem P).length + 1 + (2 * (encRat η).length + 1 + (encRat γ).length) := by
  rw [SoS.Solver.PolyTime.encInput_apply]
  simp only [SoS.Solver.PolyTime.encInputM, Turing.MultiTapeTM.length_encPair]
  rw [length_encProblem]

theorem Zof_eq (P : Problem) (η γ : ℚ) (L : ℕ) :
    Zof P η γ L = (encInput (P, η, γ)).length + L + 4 := rfl

theorem four_le_Zof : 4 ≤ Zof P η γ L := by rw [Zof_eq]; omega

theorem lenP_le_Zof : (encProblem P).length ≤ Zof P η γ L := by
  rw [Zof_eq, length_encInput]; omega

theorem budget_le_Zof : L + 4 ≤ Zof P η γ L := by rw [Zof_eq]; omega

theorem η_le_Zof : (η : ℝ) ≤ 2 ^ Zof P η γ L := by
  refine (le_abs_self _).trans ((abs_le_two_pow_length η).trans (two_pow_le ?_))
  rw [Zof_eq, length_encInput]; omega

theorem γ_ge_Zof (hγ : 0 < γ) : 1 / 2 ^ Zof P η γ L ≤ (γ : ℝ) := by
  refine le_trans ?_ (two_pow_inv_le hγ)
  refine one_div_le_one_div_of_le (two_pow_pos' _) (two_pow_le ?_)
  rw [Zof_eq, length_encInput]; omega

/-- The products of the sets of inequalities have `∏ ‖fᵢ‖₂ ≥ 2^-Z`. -/
theorem one_div_two_pow_Zof_le_prod {S : Finset (Fin P.ineqList.length)}
    (hS : S ∈ sets P.ineqList P.degree) :
    1 / 2 ^ Zof P η γ L ≤ ∏ i ∈ S, coeffNorm (P.ineqList.get i) :=
  (one_div_le_one_div_of_le (two_pow_pos' _) (two_pow_le lenP_le_Zof)).trans
    (prod_bounds P (totalDegree_ne_zero_of_mem_sets hS)).2.2

/-- The nonzero equalities have `‖h‖₂ ≥ 2^-Z`. -/
theorem one_div_two_pow_Zof_le_coeffNorm {h : MvPolynomial (Fin P.numVars) ℝ}
    (hh : h ∈ P.eqList) (h0 : h ≠ 0) : 1 / 2 ^ Zof P η γ L ≤ coeffNorm h :=
  (one_div_le_one_div_of_le (two_pow_pos' _) (two_pow_le lenP_le_Zof)).trans
    ((eq_bounds P hh).2 h0)

/-- The objective has degree at most `ℓ`, as real polynomials. -/
theorem totalDegree_obj_le (hP : P.Valid) : ∀ q ∈ (P.linearTerm.toPoly P.numVars) ::
    P.squaredTerms.map fun q => (q.toPoly P.numVars), q.totalDegree ≤ P.degree := by
  intro q hq
  rcases List.mem_cons.1 hq with rfl | hq
  · exact hP.totalDegree_objective_le _ List.mem_cons_self
  · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact hP.totalDegree_objective_le _ (List.mem_cons_of_mem _ hq')

/-- The number of coordinates. -/
theorem length_coordsL_le (n ℓ : ℕ) (ds : List ℕ) :
    (coordsL n ℓ ds).length ≤ (n + 1) ^ ℓ * (1 + (ds.length + 1) ^ ℓ) := by
  have hall : ∀ D ≤ ℓ, (Mono.all n D).length ≤ (n + 1) ^ ℓ := fun D hD =>
    (Mono.length_all_le n D).trans (Nat.pow_le_pow_right (by omega) hD)
  rw [coordsL, List.length_append, List.length_map, List.length_flatMap]
  have h1 : ((Mono.all n ℓ).filter fun e => decide (e.sum ≠ 0)).length ≤ (n + 1) ^ ℓ :=
    (List.length_filter_le _ _).trans (hall ℓ le_rfl)
  have h2 : ((setsL ℓ ds).map fun v => ((Mono.all n (ℓ - dsum ds v)).map
      fun e => ((some v, e) : Crd)).length).sum ≤ (setsL ℓ ds).length * (n + 1) ^ ℓ := by
    have := List.sum_le_length_nsmul ((setsL ℓ ds).map fun v => ((Mono.all n (ℓ - dsum ds v)).map
      fun e => ((some v, e) : Crd)).length) ((n + 1) ^ ℓ) fun k hk => by
        obtain ⟨v, -, rfl⟩ := List.mem_map.1 hk
        rw [List.length_map]
        exact hall _ (Nat.sub_le _ _)
    simpa using this
  have h3 : (setsL ℓ ds).length ≤ (ds.length + 1) ^ ℓ :=
    (List.length_filter_le _ _).trans (Mono.length_all_le _ _)
  calc _ ≤ (n + 1) ^ ℓ + (setsL ℓ ds).length * (n + 1) ^ ℓ := add_le_add h1 h2
    _ ≤ (n + 1) ^ ℓ + (ds.length + 1) ^ ℓ * (n + 1) ^ ℓ := by gcongr
    _ = _ := by ring

theorem Nof_le (hbud : BudgetOK P L) : Nof P ≤ Zof P η γ L ^ 2 := by
  have he := hbud.enough
  have hL := budget_le_Zof (P := P) (η := η) (γ := γ) (L := L)
  have h := length_coordsL_le P.numVars P.degree (degs P)
  rw [Nof, csOf]
  calc _ ≤ (P.numVars + 1) ^ P.degree * (1 + ((degs P).length + 1) ^ P.degree) := h
    _ ≤ L * (1 + L) := by gcongr <;> [exact he.vars; exact he.ineqs]
    _ ≤ Zof P η γ L * Zof P η γ L := by gcongr <;> omega
    _ = _ := by ring

end Sizes

end SoS.Solver.Correctness
