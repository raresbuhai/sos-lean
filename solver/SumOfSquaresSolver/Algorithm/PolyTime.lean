module

public import SumOfSquaresSolver.Algorithm.PolyTime.Loop

/-!
# The algorithm runs in polynomial time

Certificates (`Turing.MultiTapeTM.ComputableInPolyTime`) for the setup of
`SumOfSquaresSolver/Algorithm/Core.lean` (the sets, coordinates and set data, within the budget)
and for `SoS.Solver.Core.core` itself, ending with `SoS.Solver.PolyTime.core_polytime`. The
certificates for coordinates, the oracle and the loop are in
`SumOfSquaresSolver/Algorithm/PolyTime/`.
-/

@[expose] public section

namespace SoS.Solver.PolyTime

open Turing.MultiTapeTM ComputableInPolyTime
open SoS.Solver.Encoding (encRat)
open SoS.Solver.Poly SoS.Solver.Coords SoS.Solver.Oracle SoS.Solver.Loop SoS.Solver.Core

variable {α : Type} {input : α ↪ List Bool}

/-! ### The setup -/

/-- A unary natural, in binary. -/
theorem toBinary' {f : α → ℕ} (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime f input encNat :=
  .of_tidy (ComputableTidilyInPolyTime.unary_to_binary.comp (g := f) hf.tidy)

@[fun_prop]
theorem allBU' {f g h : α → ℕ} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encUnary) (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a => Mono.allB (f a) (g a) (h a)) input (encList encV) :=
  Mono.allB_polytime.comp (g := fun a => (f a, g a, h a)) (hf.prod (hg.prod hh))

/-- The budgeted monomials, with binary exponents. -/
theorem allBE' {f g h : α → ℕ} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encUnary) (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a => Mono.allB (f a) (g a) (h a)) input (encList encE) := by
  have h1 : ComputableInPolyTime (fun a => (Mono.allB (f a) (g a) (h a)).map fun e =>
      e.map fun k => k) input (encList encE) :=
    mapWithInput (allBU' hf hg hh) (mapWithInput (by fun_prop) (toBinary' (by fun_prop)))
  simpa only [List.map_id'] using h1

@[fun_prop]
theorem degCap' {f g : α → ℕ} {h : α → RawPoly} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encUnary) (hh : ComputableInPolyTime h input encRaw) :
    ComputableInPolyTime (fun a => degCap (f a) (g a) (h a)) input encUnary :=
  degCap_polytime.comp (g := fun a => (f a, g a, h a)) (hf.prod (hg.prod hh))

theorem dsum_polytime : ComputableInPolyTime (fun x : List ℕ × List ℕ => dsum x.1 x.2)
    (encPair encV encV) encNat := by
  unfold dsum
  have hm : ComputableInPolyTime (fun x : List ℕ × List ℕ =>
      (List.range x.1.length).map fun i => x.2.getD i 0 * x.1.getD i 0)
      (encPair encV encV) (encList encNat) :=
    mapWithInput (by fun_prop) (binary_mul' (toBinary' (by fun_prop)) (toBinary' (by fun_prop)))
  exact .of_tidy (ComputableTidilyInPolyTime.binary_sum.comp (g := fun x : List ℕ × List ℕ =>
    (List.range x.1.length).map fun i => x.2.getD i 0 * x.1.getD i 0) hm.tidy)

@[fun_prop]
theorem dsum' {f g : α → List ℕ} (hf : ComputableInPolyTime f input encV)
    (hg : ComputableInPolyTime g input encV) :
    ComputableInPolyTime (fun a => dsum (f a) (g a)) input encNat :=
  dsum_polytime.comp (g := fun a => (f a, g a)) (hf.prod hg)

/-- `ℓ - dsum ds v`, in unary. -/
theorem sub_dsum' {f : α → ℕ} {g h : α → List ℕ} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encV) (hh : ComputableInPolyTime h input encV) :
    ComputableInPolyTime (fun a => f a - dsum (g a) (h a)) input encUnary := by
  have h1 : ComputableInPolyTime (fun a => f a - min (f a) (dsum (g a) (h a))) input encUnary :=
    .of_tidy (ComputableTidilyInPolyTime.unary_sub.comp
      (g := fun a => (f a, min (f a) (dsum (g a) (h a))))
      (hf.prod (binary_min_unary' hf (dsum' hg hh))).tidy)
  have heq : ∀ a, f a - min (f a) (dsum (g a) (h a)) = f a - dsum (g a) (h a) := fun a => by
    rcases le_total (f a) (dsum (g a) (h a)) with h' | h'
    · rw [min_eq_left h']; omega
    · rw [min_eq_right h']
  simpa only [heq] using h1

theorem isSet_polytime : ComputableInPolyTime (fun x : ℕ × List ℕ × List ℕ => isSet x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encV encV)) encBool := by
  unfold isSet
  have hsum : ComputableInPolyTime (fun x : ℕ × List ℕ × List ℕ => x.2.2.sum)
      (encPair encUnary (encPair encV encV)) encNat := by
    have : ComputableInPolyTime (fun x : ℕ × List ℕ × List ℕ => x.2.2.map fun k => k)
        (encPair encUnary (encPair encV encV)) (encList encNat) :=
      mapWithInput (by fun_prop) (toBinary' (by fun_prop))
    have h2 := ComputableTidilyInPolyTime.binary_sum.comp (g := fun x : ℕ × List ℕ × List ℕ =>
      x.2.2.map fun k => k) this.tidy
    simpa only [List.map_id', Function.comp_def] using ComputableInPolyTime.of_tidy h2
  have h1 : ComputableInPolyTime (fun x : ℕ × List ℕ × List ℕ =>
      x.2.2.all fun a => decide (a ≤ 1)) (encPair encUnary (encPair encV encV)) encBool :=
    allWithInput (by fun_prop) (by fun_prop)
  have h3 : ComputableInPolyTime (fun x : ℕ × List ℕ × List ℕ =>
      (List.range x.2.1.length).all fun i => decide (x.2.2.getD i 0 = 0 ∨ x.2.1.getD i 0 ≠ 0))
      (encPair encUnary (encPair encV encV)) encBool :=
    allWithInput (by fun_prop) (by fun_prop)
  have h4 : ComputableInPolyTime (fun x : ℕ × List ℕ × List ℕ => decide (dsum x.2.1 x.2.2 ≤ x.1))
      (encPair encUnary (encPair encV encV)) encBool :=
    binary_le' (by fun_prop) (toBinary' (by fun_prop))
  fun_prop

theorem setsB_polytime : ComputableInPolyTime (fun x : ℕ × ℕ × List ℕ => setsB x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encV)) (encList encV) := by
  unfold setsB
  exact filterWithInput (by fun_prop) (isSet_polytime.comp
    (g := fun p : (ℕ × ℕ × List ℕ) × List ℕ => (p.1.2.1, p.1.2.2, p.2)) (by fun_prop))

@[fun_prop]
theorem setsB' {f g : α → ℕ} {h : α → List ℕ} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encUnary) (hh : ComputableInPolyTime h input encV) :
    ComputableInPolyTime (fun a => setsB (f a) (g a) (h a)) input (encList encV) :=
  setsB_polytime.comp (g := fun a => (f a, g a, h a)) (hf.prod (hg.prod hh))

theorem coordsB_polytime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List ℕ => coordsB x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary encV))) (encList encCrd) := by
  unfold coordsB
  have hm := allBE' (input := encPair encUnary (encPair encUnary (encPair encUnary encV)))
    (f := fun x : ℕ × ℕ × ℕ × List ℕ => x.1) (g := fun x => x.2.1) (h := fun x => x.2.2.1)
    (by fun_prop) (by fun_prop) (by fun_prop)
  have hf : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × List ℕ =>
      (Mono.allB x.1 x.2.1 x.2.2.1).filter fun e => decide (e.sum ≠ 0))
      (encPair encUnary (encPair encUnary (encPair encUnary encV))) (encList encE) :=
    filterWithInput hm (.of_tidy (ComputableTidilyInPolyTime.decide_ne
      (ComputableTidilyInPolyTime.binary_sum.comp
        (g := fun p : (ℕ × ℕ × ℕ × List ℕ) × List ℕ => p.2) (ComputableTidilyInPolyTime.snd _ _))
      (ComputableTidilyInPolyTime.const 0)))
  have h1 : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × List ℕ =>
      ((Mono.allB x.1 x.2.1 x.2.2.1).filter fun e => decide (e.sum ≠ 0)).map fun e => (none, e))
      (encPair encUnary (encPair encUnary (encPair encUnary encV))) (encList encCrd) :=
    mapWithInput hf (by fun_prop)
  have h2 : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × List ℕ =>
      (setsB x.1 x.2.2.1 x.2.2.2).flatMap fun v =>
        (Mono.allB x.1 x.2.1 (x.2.2.1 - dsum x.2.2.2 v)).map fun e => (some v, e))
      (encPair encUnary (encPair encUnary (encPair encUnary encV))) (encList encCrd) :=
    flatMapWithInput (by fun_prop) (mapWithInput (allBE' (by fun_prop) (by fun_prop)
      (sub_dsum' (by fun_prop) (by fun_prop) (by fun_prop))) (by fun_prop))
  fun_prop

theorem pick_polytime : ComputableInPolyTime (fun x : List RawPoly × List ℕ => pick x.1 x.2)
    (encPair (encList encRaw) encV) (encList encRaw) := by
  unfold pick
  have hf : ComputableInPolyTime (fun x : List RawPoly × List ℕ =>
      (List.range x.1.length).filter fun i => decide (x.2.getD i 0 = 1))
      (encPair (encList encRaw) encV) (encList encUnary) :=
    filterWithInput (by fun_prop) (by fun_prop)
  exact mapWithInput hf (by fun_prop)

@[fun_prop]
theorem pick' {f : α → List RawPoly} {g : α → List ℕ}
    (hf : ComputableInPolyTime f input (encList encRaw)) (hg : ComputableInPolyTime g input encV) :
    ComputableInPolyTime (fun a => pick (f a) (g a)) input (encList encRaw) :=
  pick_polytime.comp (g := fun a => (f a, g a)) (hf.prod hg)

theorem setDataB_polytime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List RawPoly × List ℕ => setDataB x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList encRaw) encV))))
    (encList encSD) := by
  unfold setDataB
  refine mapWithInput (by fun_prop) ?_
  have hD : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ × List RawPoly × List ℕ) × List ℕ =>
      p.1.2.2.1 - dsum p.1.2.2.2.2 p.2)
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList encRaw)
        encV)))) encV) encUnary := sub_dsum' (by fun_prop) (by fun_prop) (by fun_prop)
  have hnorm : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ × List RawPoly × List ℕ) × List ℕ =>
      (pick p.1.2.2.2.1 p.2).map (normSq p.1.2.1))
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList encRaw)
        encV)))) encV) encPt :=
    mapWithInput (by fun_prop) (by fun_prop)
  exact (by fun_prop : ComputableInPolyTime _ _ encV).prod
    ((allBE' (by fun_prop) (by fun_prop) (by fun_prop)).prod
      ((allBE' (by fun_prop) (by fun_prop) hD).prod
        ((prodRaw' (by fun_prop) (by fun_prop) (by fun_prop)).prod (rat_prod' hnorm))))

theorem eqDataB_polytime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List RawPoly => eqDataB x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encList encRaw)))) (encList encSD) := by
  unfold eqDataB
  have hf : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × List RawPoly =>
      x.2.2.2.filter fun p => decide (degCap x.2.1 (x.2.2.1 + 1) p ≤ x.2.2.1))
      (encPair encUnary (encPair encUnary (encPair encUnary (encList encRaw)))) (encList encRaw) :=
    filterWithInput (by fun_prop) (by fun_prop)
  refine mapWithInput hf ?_
  have hD : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ × List RawPoly) × RawPoly =>
      p.1.2.2.1 - degCap p.1.2.1 (p.1.2.2.1 + 1) p.2)
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encList encRaw)))) encRaw)
      encUnary := by fun_prop
  exact (by fun_prop : ComputableInPolyTime _ _ encV).prod
    ((by fun_prop : ComputableInPolyTime _ _ (encList encE)).prod
      ((allBE' (by fun_prop) (by fun_prop) hD).prod ((by fun_prop : ComputableInPolyTime _ _
        encRaw).prod (by fun_prop : ComputableInPolyTime _ _ encRat))))

/-! ### The algorithm -/

/-- Problems, with complexitylib's encodings (the same as `SoS.Solver.encProblem`). -/
abbrev encProblemM : Problem ↪ List Bool :=
  encPair encNat (encPair encNat (encPair (encPair (encList encRaw) (encList encRaw))
    (encPair encRaw (encList encRaw))))

/-- Inputs, with complexitylib's encodings (the same as `SoS.Solver.encInput`). -/
abbrev encInputM : Input ↪ List Bool := encPair encProblemM (encPair encRat encRat)

theorem encInput_apply (x : Input) : encInput x = encInputM x := rfl

/-- The inputs of `core`. -/
abbrev encCore : Input × ℕ ↪ List Bool := encPair encInputM encUnary

theorem sizeZ_polytime : ComputableInPolyTime (fun x : Input × ℕ => sizeZ x.1 x.2) encCore
    encUnary := by
  have h : ComputableInPolyTime (fun x : Input × ℕ => (encInputM x.1).length) encCore encUnary :=
    (encoding_length encInputM).comp (g := fun x : Input × ℕ => x.1) (fst _ _)
  have h2 : ComputableInPolyTime (fun x : Input × ℕ => (encInputM x.1).length + x.2 + 4) encCore
      encUnary := unary_add' (unary_add' h (snd _ _)) (const 4)
  have heq : (fun x : Input × ℕ => sizeZ x.1 x.2) = fun x => (encInputM x.1).length + x.2 + 4 := by
    funext x
    unfold sizeZ
    rw [encInput_apply]
  rw [heq]
  exact h2

theorem ctx_polytime : ComputableInPolyTime ctx encCore encCtx := by
  have hZ := sizeZ_polytime
  have hn : ComputableInPolyTime (fun x : Input × ℕ => min x.2 x.1.1.1) encCore encUnary :=
    binary_min_unary' (by fun_prop) (by fun_prop)
  have hl : ComputableInPolyTime (fun x : Input × ℕ => min x.2 x.1.1.2.1) encCore encUnary :=
    binary_min_unary' (by fun_prop) (by fun_prop)
  have hds : ComputableInPolyTime (fun x : Input × ℕ =>
      x.1.1.2.2.1.1.map (degCap (min x.2 x.1.1.1) (min x.2 x.1.1.2.1 + 1))) encCore encV :=
    mapWithInput (by fun_prop) (by fun_prop)
  have hcs : ComputableInPolyTime (fun x : Input × ℕ => coordsB x.2 (min x.2 x.1.1.1)
      (min x.2 x.1.1.2.1) (x.1.1.2.2.1.1.map (degCap (min x.2 x.1.1.1) (min x.2 x.1.1.2.1 + 1))))
      encCore (encList encCrd) :=
    coordsB_polytime.comp (g := fun x : Input × ℕ => (x.2, min x.2 x.1.1.1, min x.2 x.1.1.2.1,
      x.1.1.2.2.1.1.map (degCap (min x.2 x.1.1.1) (min x.2 x.1.1.2.1 + 1))))
      ((by fun_prop : ComputableInPolyTime (fun x : Input × ℕ => x.2) encCore encUnary).prod
        (hn.prod (hl.prod hds)))
  have hms : ComputableInPolyTime (fun x : Input × ℕ =>
      Mono.allB x.2 (min x.2 x.1.1.1) (min x.2 x.1.1.2.1 / 2)) encCore (encList encE) :=
    allBE' (by fun_prop) hn (.of_tidy ((ComputableTidilyInPolyTime.unary_div_const 2).comp
      (g := fun x : Input × ℕ => min x.2 x.1.1.2.1) hl.tidy))
  have hsd : ComputableInPolyTime (fun x : Input × ℕ => setDataB x.2 (min x.2 x.1.1.1)
      (min x.2 x.1.1.2.1) x.1.1.2.2.1.1
      (x.1.1.2.2.1.1.map (degCap (min x.2 x.1.1.1) (min x.2 x.1.1.2.1 + 1))))
      encCore (encList encSD) :=
    setDataB_polytime.comp (g := fun x : Input × ℕ => (x.2, min x.2 x.1.1.1, min x.2 x.1.1.2.1,
      x.1.1.2.2.1.1, x.1.1.2.2.1.1.map (degCap (min x.2 x.1.1.1) (min x.2 x.1.1.2.1 + 1))))
      ((by fun_prop : ComputableInPolyTime (fun x : Input × ℕ => x.2) encCore encUnary).prod
        (hn.prod (hl.prod ((by fun_prop : ComputableInPolyTime (fun x : Input × ℕ =>
          x.1.1.2.2.1.1) encCore (encList encRaw)).prod hds))))
  have hed : ComputableInPolyTime (fun x : Input × ℕ => eqDataB x.2 (min x.2 x.1.1.1)
      (min x.2 x.1.1.2.1) x.1.1.2.2.1.2) encCore (encList encSD) :=
    eqDataB_polytime.comp (g := fun x : Input × ℕ => (x.2, min x.2 x.1.1.1, min x.2 x.1.1.2.1,
      x.1.1.2.2.1.2))
      ((by fun_prop : ComputableInPolyTime (fun x : Input × ℕ => x.2) encCore encUnary).prod
        (hn.prod (hl.prod (by fun_prop : ComputableInPolyTime (fun x : Input × ℕ =>
          x.1.1.2.2.1.2) encCore (encList encRaw)))))
  have hsd' := listAppend' hsd hed
  have hτ : ComputableInPolyTime (fun x : Input × ℕ => (1 : ℚ) / 2 ^ (16 * sizeZ x.1 x.2 ^ 4))
      encCore encRat := by fun_prop
  have hR : ComputableInPolyTime (fun x : Input × ℕ => (2 : ℚ) ^ (3 * sizeZ x.1 x.2 ^ 2 + 1))
      encCore encRat := by fun_prop
  unfold ctx
  have hq0 : ComputableInPolyTime (fun x : Input × ℕ => x.1.1.2.2.2.1) encCore encRaw := by
    fun_prop
  have hqs : ComputableInPolyTime (fun x : Input × ℕ => x.1.1.2.2.2.2) encCore
      (encList encRaw) := by
    fun_prop
  have hη : ComputableInPolyTime (fun x : Input × ℕ => x.1.2.1 + x.1.2.2 / 2) encCore encRat := by
    fun_prop
  exact hn.prod (hcs.prod (hms.prod (hsd'.prod (hq0.prod (hqs.prod (hη.prod (hτ.prod hR)))))))

@[fun_prop]
theorem expK' {f g : α → ℕ} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a => expK (f a) (g a)) input encUnary := by
  unfold expK
  fun_prop

@[fun_prop]
theorem expP' {f g : α → ℕ} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a => expP (f a) (g a)) input encUnary := by
  unfold expP
  fun_prop

@[fun_prop]
theorem expB' {f g : α → ℕ} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a => expB (f a) (g a)) input encUnary := by
  unfold expB
  fun_prop

/-- The dimension `N`, in unary. -/
theorem dim_polytime : ComputableInPolyTime (fun x : Input × ℕ => (ctx x).2.1.length) encCore
    encUnary :=
  (length_list encCrd).comp (g := fun x : Input × ℕ => (ctx x).2.1) ctx_polytime.snd'.fst'

@[fun_prop]
theorem shape₀' {f : α → ℕ} {g : α → ℚ} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encRat) :
    ComputableInPolyTime (fun a => shape₀ (f a) (g a)) input (encList encPt) := by
  unfold shape₀
  exact mapWithInput (by fun_prop) (mapWithInput (by fun_prop) (by fun_prop))

theorem inv_init (N p b k : ℕ) (hk : k ≤ b) :
    Inv N p b (List.replicate N 0, shape₀ N (2 ^ k), false, List.replicate N 0) := by
  refine ⟨by simp, fun q hq => ?_, by simp [shape₀], fun row hrow => ?_, by simp, fun q hq => ?_⟩
  · rw [List.eq_of_mem_replicate hq]; exact small_zero p b
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hrow
    refine ⟨by simp, fun q hq => ?_⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hq
    split_ifs
    · exact small_two_pow hk
    · exact small_zero p b
  · rw [List.eq_of_mem_replicate hq]; exact small_zero p b

theorem init' {f g : α → ℕ} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a => ((List.replicate (f a) 0, shape₀ (f a) (2 ^ (8 * g a ^ 2)),
      false, List.replicate (f a) 0) : State)) input encState := by
  fun_prop

/-- **The loop runs in polynomial time.** -/
theorem finalState_polytime : ComputableInPolyTime finalState encCore encState := by
  have hctx := ctx_polytime
  have hN := dim_polytime
  have hZ := sizeZ_polytime
  have hK := expK' hZ hN
  have hP := expP' hZ hN
  have hB := expB' hZ hN
  have hpar : ComputableInPolyTime (fun x : Input × ℕ => (ctx x, (ctx x).2.1.length,
      expP (sizeZ x.1 x.2) (ctx x).2.1.length,
      (2 : ℚ) ^ expB (sizeZ x.1 x.2) (ctx x).2.1.length)) encCore encLoopPar :=
    hctx.prod (hN.prod (hP.prod (rat_two_pow' hB)))
  have hinit := init' hN hZ
  have hsize : PolyBounded (fun x : Input × ℕ => (encCore x).length) (fun x =>
      10 * ((ctx x).2.1.length + 1) ^ 2 * (6 * (expB (sizeZ x.1 x.2) (ctx x).2.1.length +
        expP (sizeZ x.1 x.2) (ctx x).2.1.length) + 13)) := by
    have h1 := hN.polyBounded
    have h2 := hB.polyBounded
    have h3 := hP.polyBounded
    exact ((PolyBounded.const 10).mul ((h1.add (.const 1)).pow 2)).mul
      (((PolyBounded.const 6).mul (h2.add h3)).add (.const 13))
  exact (iterateWith_spec (par := fun x : Input × ℕ => (ctx x, (ctx x).2.1.length,
      expP (sizeZ x.1 x.2) (ctx x).2.1.length, (2 : ℚ) ^ expB (sizeZ x.1 x.2) (ctx x).2.1.length))
    (count := fun x => expK (sizeZ x.1 x.2) (ctx x).2.1.length)
    (init := fun x => ((List.replicate (ctx x).2.1.length 0,
      shape₀ (ctx x).2.1.length (2 ^ (8 * sizeZ x.1 x.2 ^ 2)), false,
      List.replicate (ctx x).2.1.length 0) : State))
    (step := fun π s => loopStep π.2.1 π.2.2.1 π.2.2.2 (ctxOracle π.1) (ctxObj π.1) s)
    hpar hK hinit loopStep_polytime
    (fun x _ s => Inv (ctx x).2.1.length (expP (sizeZ x.1 x.2) (ctx x).2.1.length)
      (expB (sizeZ x.1 x.2) (ctx x).2.1.length) s)
    (fun x => inv_init _ _ _ _ (by unfold expB; omega))
    (fun x _ s _ h => inv_loopStep _ _ h) hsize
    (fun x _ s _ h => length_encState_le h)).1

/-- A unary list, in binary. -/
theorem listToBinary' {f : α → List ℕ} (hf : ComputableInPolyTime f input encV) :
    ComputableInPolyTime f input encE := by
  have h : ComputableInPolyTime (fun a => (f a).map fun k => k) input encE :=
    mapWithInput hf (toBinary' (by fun_prop))
  simpa only [List.map_id'] using h

@[fun_prop]
theorem gridL' {f : α → ℕ} {g : α → List ℕ} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encV) :
    ComputableInPolyTime (fun a => gridL (f a) (g a)) input encRat := by
  unfold gridL
  have hpow : ComputableInPolyTime (fun p : (α × ℕ) × ℕ => ((p.2 ^ p.1.2 : ℕ) : ℚ))
      (encPair (encPair input encUnary) encUnary) encRat :=
    rat_natCast' (binary_pow' (toBinary' (by fun_prop)) (by fun_prop))
  have hterm : ComputableInPolyTime (fun p : α × ℕ =>
      ((List.range (f p.1 + 1)).map fun t : ℕ => ((t ^ p.2 : ℕ) : ℚ)).sum / (f p.1 + 1))
      (encPair input encUnary) encRat := by
    have hl : ComputableInPolyTime (fun p : α × ℕ =>
        (List.range (f p.1 + 1)).map fun t : ℕ => ((t ^ p.2 : ℕ) : ℚ))
        (encPair input encUnary) encPt := mapWithInput (by fun_prop) hpow
    fun_prop
  have h : ComputableInPolyTime (fun a => ((g a).map fun k =>
      ((List.range (f a + 1)).map fun t : ℕ => ((t ^ k : ℕ) : ℚ)).sum / (f a + 1)).prod)
      input encRat := rat_prod' (mapWithInput hg hterm)
  simpa only [Nat.cast_pow] using h

theorem outputL_polytime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List Crd × List ℚ × ℚ => outputL x.1 x.2.1 x.2.2.1 x.2.2.2.1
      x.2.2.2.2.1 x.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList encCrd)
      (encPair encPt encRat))))) encRaw := by
  unfold outputL
  refine mapWithInput (allBU' (by fun_prop) (by fun_prop) (by fun_prop)) ?_
  have he := listToBinary' (input := encPair (encPair encUnary (encPair encUnary (encPair encUnary
    (encPair (encList encCrd) (encPair encPt encRat))))) encV)
    (f := fun p : (ℕ × ℕ × ℕ × List Crd × List ℚ × ℚ) × List ℕ => p.2) (by fun_prop)
  have hd : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ × List Crd × List ℚ × ℚ) × List ℕ =>
      p.1.2.2.1 / 2) (encPair (encPair encUnary (encPair encUnary (encPair encUnary
        (encPair (encList encCrd) (encPair encPt encRat))))) encV) encUnary :=
    .of_tidy ((ComputableTidilyInPolyTime.unary_div_const 2).comp
      (g := fun p : (ℕ × ℕ × ℕ × List Crd × List ℚ × ℚ) × List ℕ => p.1.2.2.1) (by fun_prop))
  exact he.prod (by fun_prop)

@[fun_prop]
theorem outputL' {f g h : α → ℕ} {k : α → List Crd} {l : α → List ℚ} {m : α → ℚ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encUnary)
    (hh : ComputableInPolyTime h input encUnary)
    (hk : ComputableInPolyTime k input (encList encCrd))
    (hl : ComputableInPolyTime l input encPt) (hm : ComputableInPolyTime m input encRat) :
    ComputableInPolyTime (fun a => outputL (f a) (g a) (h a) (k a) (l a) (m a)) input encRaw :=
  outputL_polytime.comp (g := fun a => (f a, g a, h a, k a, l a, m a))
    (hf.prod (hg.prod (hh.prod (hk.prod (hl.prod hm)))))

/-- **The algorithm runs in polynomial time**, in the input and the budget. -/
theorem core_polytimeM : ComputableInPolyTime core encCore (encOption encRaw) := by
  have hctx := ctx_polytime
  have hZ := sizeZ_polytime
  have hF := finalState_polytime
  have hl : ComputableInPolyTime (fun x : Input × ℕ => min x.2 x.1.1.2.1) encCore encUnary :=
    binary_min_unary' (by fun_prop) (by fun_prop)
  have hout : ComputableInPolyTime (fun x : Input × ℕ => outputL x.2 (ctx x).1
      (min x.2 x.1.1.2.1) (ctx x).2.1 (finalState x).2.2.2 (1 / 2 ^ (8 * sizeZ x.1 x.2 ^ 2)))
      encCore encRaw :=
    outputL' (snd _ _) hctx.fst' hl hctx.snd'.fst' hF.snd'.snd'.snd'
      (rat_div' (const 1) (rat_two_pow' (by fun_prop)))
  exact ite' hF.snd'.snd'.fst' ((optionSome encRaw).comp hout) (const none)

/-- **The algorithm runs in polynomial time**, with the encodings of `SoS.Solver`. -/
theorem core_polytime : ComputableInPolyTime core (encPair encInput encUnary) encOutput :=
  core_polytimeM.comp (g := id) (of_eq fun _ => rfl)

end SoS.Solver.PolyTime
