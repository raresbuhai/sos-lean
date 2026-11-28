module

public import SumOfSquaresSolver.Algorithm.PolyTime.Oracle

/-!
# Polynomial time: the loop

Certificates for the rounded ellipsoid step and the loop of
`SumOfSquaresSolver/Algorithm/Loop.lean`, and the invariant that keeps the loop's states small:
every number is a multiple of `2^-p` at most `2^b` (`SoS.Solver.PolyTime.length_encState_le`).
-/

@[expose] public section

namespace SoS.Solver.PolyTime

open Turing.MultiTapeTM ComputableInPolyTime
open SoS.Solver.Encoding (encRat)
open SoS.Solver.Poly SoS.Solver.Coords SoS.Solver.Oracle SoS.Solver.Loop SoS.Solver.Core

variable {α : Type} {input : α ↪ List Bool}

/-! ### The loop -/

theorem roundP_polytime : ComputableInPolyTime (fun x : ℕ × ℚ => roundP x.1 x.2)
    (encPair encUnary encRat) encRat := by
  unfold roundP
  fun_prop

@[fun_prop]
theorem roundP' {f : α → ℕ} {g : α → ℚ} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encRat) :
    ComputableInPolyTime (fun a => roundP (f a) (g a)) input encRat :=
  roundP_polytime.comp (g := fun a => (f a, g a)) (hf.prod hg)

@[fun_prop]
theorem clamp' {f g : α → ℚ} (hf : ComputableInPolyTime f input encRat)
    (hg : ComputableInPolyTime g input encRat) :
    ComputableInPolyTime (fun a => clamp (f a) (g a)) input encRat := by
  unfold clamp
  fun_prop

theorem sqrtP_polytime : ComputableInPolyTime (fun x : ℕ × ℚ => sqrtP x.1 x.2)
    (encPair encUnary encRat) encRat := by
  have h4 : ∀ p : ℕ, (4 : ℚ) ^ p = 2 ^ p * 2 ^ p := fun p => by
    rw [← mul_pow]; norm_num
  have hfl : ComputableInPolyTime (fun x : ℕ × ℚ => ⌊x.2 * (2 ^ x.1 * 2 ^ x.1)⌋)
      (encPair encUnary encRat) encIntBin := by fun_prop
  have habs : ComputableInPolyTime (fun x : ℕ × ℚ => ⌊x.2 * (2 ^ x.1 * 2 ^ x.1)⌋.natAbs)
      (encPair encUnary encRat) encNat :=
    .of_tidy (ComputableTidilyInPolyTime.intBin_natAbs.comp (g := fun x : ℕ × ℚ =>
      ⌊x.2 * (2 ^ x.1 * 2 ^ x.1)⌋) hfl.tidy)
  have hsq : ComputableInPolyTime (fun x : ℕ × ℚ => (⌊x.2 * (2 ^ x.1 * 2 ^ x.1)⌋.natAbs).sqrt)
      (encPair encUnary encRat) encNat := binary_sqrt' habs
  have h : ComputableInPolyTime (fun x : ℕ × ℚ =>
      ((⌊x.2 * (2 ^ x.1 * 2 ^ x.1)⌋.natAbs).sqrt : ℚ) / 2 ^ x.1)
      (encPair encUnary encRat) encRat := by fun_prop
  simpa only [sqrtP, h4] using h

@[fun_prop]
theorem sqrtP' {f : α → ℕ} {g : α → ℚ} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encRat) :
    ComputableInPolyTime (fun a => sqrtP (f a) (g a)) input encRat :=
  sqrtP_polytime.comp (g := fun a => (f a, g a)) (hf.prod hg)

theorem dotL_polytime : ComputableInPolyTime (fun x : List ℚ × List ℚ => dotL x.1 x.2)
    (encPair encPt encPt) encRat := by
  have h : ComputableInPolyTime (fun x : List ℚ × List ℚ => ((x.1.zip x.2).map fun q =>
      q.1 * q.2).sum) (encPair encPt encPt) encRat := by
    have hz : ComputableInPolyTime (fun x : List ℚ × List ℚ => x.1.zip x.2) (encPair encPt encPt)
        (encList (encPair encRat encRat)) :=
      .of_tidy (ComputableTidilyInPolyTime.zip encRat encRat)
    have hm : ComputableInPolyTime (fun x : List ℚ × List ℚ => (x.1.zip x.2).map fun q =>
        q.1 * q.2) (encPair encPt encPt) encPt := mapWithInput hz (by fun_prop)
    fun_prop
  have heq : ∀ x : List ℚ × List ℚ, dotL x.1 x.2 = ((x.1.zip x.2).map fun q => q.1 * q.2).sum :=
    fun x => by rw [dotL, List.map_zip_eq_zipWith]; rfl
  simpa only [heq] using h

@[fun_prop]
theorem dotL' {f g : α → List ℚ} (hf : ComputableInPolyTime f input encPt)
    (hg : ComputableInPolyTime g input encPt) :
    ComputableInPolyTime (fun a => dotL (f a) (g a)) input encRat :=
  dotL_polytime.comp (g := fun a => (f a, g a)) (hf.prod hg)

@[fun_prop]
theorem mulVecL' {f : α → List (List ℚ)} {g : α → List ℚ}
    (hf : ComputableInPolyTime f input (encList encPt)) (hg : ComputableInPolyTime g input encPt) :
    ComputableInPolyTime (fun a => mulVecL (f a) (g a)) input encPt := by
  unfold mulVecL
  exact mapWithInput hf (by fun_prop)

@[fun_prop]
theorem sgn' {f : α → ℚ} (hf : ComputableInPolyTime f input encRat) :
    ComputableInPolyTime (fun a => sgn (f a)) input encRat := by
  unfold sgn
  exact ite_prop (by fun_prop) (const 1) (const (-1))

/-- The input of a step: `(N, p, B, c, a, P)`. -/
abbrev encStepIn : ℕ × ℕ × ℚ × List ℚ × List ℚ × List (List ℚ) ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encRat (encPair encPt (encPair encPt
    (encList encPt)))))

theorem stepL_polytime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℚ × List ℚ × List ℚ × List (List ℚ) =>
      stepL x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    encStepIn (encPair encPt (encList encPt)) := by
  unfold stepL
  have hPa : ComputableInPolyTime (fun x : ℕ × ℕ × ℚ × List ℚ × List ℚ × List (List ℚ) =>
      mulVecL x.2.2.2.2.2 x.2.2.2.2.1) encStepIn encPt := by fun_prop
  have hz1 : ComputableInPolyTime (fun x : ℕ × ℕ × ℚ × List ℚ × List ℚ × List (List ℚ) =>
      x.2.2.2.1.zip (mulVecL x.2.2.2.2.2 x.2.2.2.2.1)) encStepIn
      (encList (encPair encRat encRat)) :=
    .of_tidy ((ComputableTidilyInPolyTime.zip encRat encRat).comp
      (g := fun x : ℕ × ℕ × ℚ × List ℚ × List ℚ × List (List ℚ) =>
        (x.2.2.2.1, mulVecL x.2.2.2.2.2 x.2.2.2.2.1)) ((by fun_prop : ComputableInPolyTime
          (fun x : ℕ × ℕ × ℚ × List ℚ × List ℚ × List (List ℚ) => x.2.2.2.1) encStepIn
            encPt).prod hPa).tidy)
  have hz2 : ComputableInPolyTime (fun x : ℕ × ℕ × ℚ × List ℚ × List ℚ × List (List ℚ) =>
      x.2.2.2.2.2.zip (mulVecL x.2.2.2.2.2 x.2.2.2.2.1)) encStepIn
      (encList (encPair encPt encRat)) :=
    .of_tidy ((ComputableTidilyInPolyTime.zip encPt encRat).comp
      (g := fun x : ℕ × ℕ × ℚ × List ℚ × List ℚ × List (List ℚ) =>
        (x.2.2.2.2.2, mulVecL x.2.2.2.2.2 x.2.2.2.2.1)) ((by fun_prop : ComputableInPolyTime
          (fun x : ℕ × ℕ × ℚ × List ℚ × List ℚ × List (List ℚ) => x.2.2.2.2.2) encStepIn
            (encList encPt)).prod hPa).tidy)
  refine (mapWithInput hz1 (by fun_prop)).prod (mapWithInput hz2 ?_)
  have hz3 : ComputableInPolyTime (fun p : (ℕ × ℕ × ℚ × List ℚ × List ℚ × List (List ℚ)) ×
      (List ℚ × ℚ) => p.2.1.zip (mulVecL p.1.2.2.2.2.2 p.1.2.2.2.2.1))
      (encPair encStepIn (encPair encPt encRat)) (encList (encPair encRat encRat)) :=
    .of_tidy ((ComputableTidilyInPolyTime.zip encRat encRat).comp
      (g := fun p : (ℕ × ℕ × ℚ × List ℚ × List ℚ × List (List ℚ)) × (List ℚ × ℚ) =>
        (p.2.1, mulVecL p.1.2.2.2.2.2 p.1.2.2.2.2.1)) (by fun_prop : ComputableInPolyTime _ _
          (encPair encPt encPt)).tidy)
  exact mapWithInput hz3 (by fun_prop)

@[fun_prop]
theorem stepL' {f g : α → ℕ} {h : α → ℚ} {k l : α → List ℚ} {m : α → List (List ℚ)}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encUnary)
    (hh : ComputableInPolyTime h input encRat) (hk : ComputableInPolyTime k input encPt)
    (hl : ComputableInPolyTime l input encPt) (hm : ComputableInPolyTime m input (encList encPt)) :
    ComputableInPolyTime (fun a => stepL (f a) (g a) (h a) (k a) (l a) (m a)) input
      (encPair encPt (encList encPt)) :=
  stepL_polytime.comp (g := fun a => (f a, g a, h a, k a, l a, m a))
    (hf.prod (hg.prod (hh.prod (hk.prod (hl.prod hm)))))

/-- The parameters of the loop: the context, `N`, `p`, and `B`. -/
abbrev encLoopPar : Ctx × ℕ × ℕ × ℚ ↪ List Bool :=
  encPair encCtx (encPair encUnary (encPair encUnary encRat))

/-- The states of the loop. -/
abbrev encState : State ↪ List Bool :=
  encPair encPt (encPair (encList encPt) (encPair encBool encPt))

theorem loopStep_polytime : ComputableInPolyTime
    (fun x : (Ctx × ℕ × ℕ × ℚ) × State =>
      loopStep x.1.2.1 x.1.2.2.1 x.1.2.2.2 (ctxOracle x.1.1) (ctxObj x.1.1) x.2)
    (encPair encLoopPar encState) encState := by
  unfold loopStep better
  have ho : ComputableInPolyTime (fun x : (Ctx × ℕ × ℕ × ℚ) × State => ctxOracle x.1.1 x.2.1)
      (encPair encLoopPar encState) (encPair encBool encPt) :=
    oracle_polytime.comp (g := fun x : (Ctx × ℕ × ℕ × ℚ) × State => (x.1.1, x.2.1)) (by fun_prop)
  have hf1 : ComputableInPolyTime (fun x : (Ctx × ℕ × ℕ × ℚ) × State => ctxObj x.1.1 x.2.1)
      (encPair encLoopPar encState) encRat :=
    objVal_polytime.comp (g := fun x : (Ctx × ℕ × ℕ × ℚ) × State => (x.1.1, x.2.1)) (by fun_prop)
  have hf2 : ComputableInPolyTime (fun x : (Ctx × ℕ × ℕ × ℚ) × State => ctxObj x.1.1 x.2.2.2.2)
      (encPair encLoopPar encState) encRat :=
    objVal_polytime.comp (g := fun x : (Ctx × ℕ × ℕ × ℚ) × State => (x.1.1, x.2.2.2.2))
      (by fun_prop)
  have hst : ComputableInPolyTime (fun x : (Ctx × ℕ × ℕ × ℚ) × State =>
      stepL x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 (ctxOracle x.1.1 x.2.1).2 x.2.2.1)
      (encPair encLoopPar encState) (encPair encPt (encList encPt)) := by fun_prop
  have hb : ComputableInPolyTime (fun x : (Ctx × ℕ × ℕ × ℚ) × State =>
      ((ctxOracle x.1.1 x.2.1).1 && (!x.2.2.2.1 ||
        decide (ctxObj x.1.1 x.2.1 < ctxObj x.1.1 x.2.2.2.2))))
      (encPair encLoopPar encState) encBool := by fun_prop
  have hor : ComputableInPolyTime (fun x : (Ctx × ℕ × ℕ × ℚ) × State =>
      (x.2.2.2.1 || (ctxOracle x.1.1 x.2.1).1)) (encPair encLoopPar encState) encBool := by fun_prop
  have hbest : ComputableInPolyTime (fun x : (Ctx × ℕ × ℕ × ℚ) × State =>
      if ((ctxOracle x.1.1 x.2.1).1 && (!x.2.2.2.1 ||
        decide (ctxObj x.1.1 x.2.1 < ctxObj x.1.1 x.2.2.2.2))) then x.2.1 else x.2.2.2.2)
      (encPair encLoopPar encState) encPt := ite' hb (by fun_prop) (by fun_prop)
  exact hst.fst'.prod (hst.snd'.prod (hor.prod hbest))

/-! ### Sizes of the loop's states -/

/-- A small number: at most `2^b` in absolute value, and a multiple of `2^-p`. -/
def Small (p b : ℕ) (q : ℚ) : Prop := |q| ≤ 2 ^ b ∧ ∃ z : ℤ, q * 2 ^ p = z

theorem Small.lt {p b : ℕ} {q : ℚ} (h : Small p b q) :
    q.num.natAbs < 2 ^ (b + p + 1) ∧ q.den < 2 ^ (b + p + 1) := by
  obtain ⟨hq, z, hz⟩ := h
  have h2 : (0 : ℚ) < 2 ^ p := by positivity
  have hq' : q = z / 2 ^ p := by rw [← hz]; field_simp
  have hden : q.den ∣ 2 ^ p := by
    have := Rat.den_dvd z (2 ^ p)
    rw [Rat.divInt_eq_div] at this
    push_cast at this
    rw [← hq'] at this
    exact_mod_cast this
  have hden_le : q.den ≤ 2 ^ p := Nat.le_of_dvd (by positivity) hden
  have hlt : 2 ^ (b + p) < 2 ^ (b + p + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  constructor
  · have h1 : (q.num.natAbs : ℚ) = |q| * q.den := by
      rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul,
        abs_of_pos (by exact_mod_cast q.den_pos : (0 : ℚ) < q.den)]
    have h2 : (q.num.natAbs : ℚ) ≤ 2 ^ (b + p) := by
      rw [h1, pow_add]
      exact mul_le_mul hq (by exact_mod_cast hden_le) (by positivity) (by positivity)
    have : q.num.natAbs ≤ 2 ^ (b + p) := by exact_mod_cast h2
    omega
  · exact hden_le.trans_lt ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans_lt hlt)

theorem length_encRat_le_of_small {p b : ℕ} {q : ℚ} (h : Small p b q) :
    (encRat q).length ≤ 3 * (b + p) + 6 := by
  obtain ⟨h1, h2⟩ := h.lt
  have : (encRat q).length = (encPair encIntBin encNat (q.num, q.den)).length := rfl
  rw [this, length_encPair, length_encIntBin]
  have h3 := length_encNat_le_of_lt_two_pow h2
  have h4 : q.num.natAbs.size ≤ b + p + 1 := Nat.size_le.2 h1
  simp only at h3 h4 ⊢
  omega

theorem small_zero (p b : ℕ) : Small p b 0 := ⟨by simp, 0, by simp⟩

theorem small_two_pow {p b k : ℕ} (hk : k ≤ b) : Small p b (2 ^ k) := by
  refine ⟨?_, 2 ^ (k + p), by push_cast; ring⟩
  rw [abs_of_pos (by positivity)]
  exact pow_le_pow_right₀ (by norm_num) hk

theorem small_clamp_roundP (p b : ℕ) (y : ℚ) : Small p b (clamp (2 ^ b) (roundP p y)) := by
  refine ⟨abs_clamp_le (by positivity) _, ?_⟩
  have hr : ∃ z : ℤ, roundP p y * 2 ^ p = z := ⟨⌊y * 2 ^ p⌋, by rw [roundP]; field_simp⟩
  have hB : ∃ z : ℤ, (2 : ℚ) ^ b * 2 ^ p = z := ⟨2 ^ (b + p), by push_cast; ring⟩
  have hB' : ∃ z : ℤ, -(2 : ℚ) ^ b * 2 ^ p = z := by
    obtain ⟨z, hz⟩ := hB
    exact ⟨-z, by push_cast; rw [← hz]; ring⟩
  unfold clamp
  rcases le_total (2 ^ b) (roundP p y) with h | h
  · have h0 : (0 : ℚ) ≤ 2 ^ b := by positivity
    rw [min_eq_left h, max_eq_right (by linarith)]
    exact hB
  · rw [min_eq_right h]
    rcases le_total (-2 ^ b) (roundP p y) with h' | h'
    · rw [max_eq_right h']
      exact hr
    · rw [max_eq_left h']
      exact hB'

/-- The invariant of the loop's states: lists of at most `N` small numbers. -/
def Inv (N p b : ℕ) (s : State) : Prop :=
  s.1.length ≤ N ∧ (∀ q ∈ s.1, Small p b q) ∧ s.2.1.length ≤ N ∧
    (∀ row ∈ s.2.1, row.length ≤ N ∧ ∀ q ∈ row, Small p b q) ∧ s.2.2.2.length ≤ N ∧
    ∀ q ∈ s.2.2.2, Small p b q

theorem inv_loopStep {N p b : ℕ} (orc : List ℚ → Bool × List ℚ) (f : List ℚ → ℚ) {s : State}
    (h : Inv N p b s) : Inv N p b (loopStep N p (2 ^ b) orc f s) := by
  obtain ⟨hc, hcs, hP, hPs, hb, hbs⟩ := h
  simp only [loopStep, stepL]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_map, List.length_zip]
    omega
  · intro q hq
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hq
    exact small_clamp_roundP p b _
  · simp only [List.length_map, List.length_zip]
    omega
  · intro row hrow
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hrow
    refine ⟨?_, fun q hq => ?_⟩
    · simp only [List.length_map, List.length_zip]
      have := (hPs _ (List.of_mem_zip hx).1).1
      omega
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hq
      exact small_clamp_roundP p b _
  · split_ifs <;> assumption
  · split_ifs
    · exact hcs
    · exact hbs

theorem length_encPt_le {N p b : ℕ} {c : List ℚ} (hc : c.length ≤ N)
    (hcs : ∀ q ∈ c, Small p b q) : (encPt c).length ≤ N * (6 * (b + p) + 13) := by
  refine (length_encList_le encRat c (b := 3 * (b + p) + 6) fun q hq =>
    length_encRat_le_of_small (hcs q hq)).trans ?_
  have : 2 * (3 * (b + p) + 6) + 1 = 6 * (b + p) + 13 := by ring
  rw [this]
  exact Nat.mul_le_mul_right _ hc

/-- **The states are small.** -/
theorem length_encState_le {N p b : ℕ} {s : State} (h : Inv N p b s) :
    (encState s).length ≤ 10 * (N + 1) ^ 2 * (6 * (b + p) + 13) := by
  obtain ⟨hc, hcs, hP, hPs, hb, hbs⟩ := h
  have h1 := length_encPt_le hc hcs
  have h2 := length_encPt_le hb hbs
  have h3 : (encList encPt s.2.1).length ≤ N * (2 * (N * (6 * (b + p) + 13)) + 1) :=
    (length_encList_le encPt s.2.1 fun row hrow =>
      length_encPt_le (hPs row hrow).1 (hPs row hrow).2).trans (Nat.mul_le_mul_right _ hP)
  simp only [encState, length_encPair, encBool_apply, List.length_singleton]
  set e := 6 * (b + p) + 13
  have he : 1 ≤ e := by omega
  nlinarith

end SoS.Solver.PolyTime
