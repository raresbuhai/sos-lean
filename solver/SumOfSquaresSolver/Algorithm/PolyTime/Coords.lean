module

public import SumOfSquaresSolver.Algorithm.Core
public import Complexity.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
public import Complexity.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Polynomial time: encodings and coordinates

The encodings of the algorithm's data (exponent vectors in binary, `SoS.Solver.PolyTime.encE`;
indicator vectors of sets in unary, `SoS.Solver.PolyTime.encV`; coordinates,
`SoS.Solver.PolyTime.encCrd`; points and sparse vectors, `SoS.Solver.PolyTime.encPt`,
`SoS.Solver.PolyTime.encSp`), and certificates (`Turing.MultiTapeTM.ComputableInPolyTime`) for the
functions on coordinates and sparse vectors of `SumOfSquaresSolver/Algorithm/Coords.lean`.
-/

@[expose] public section

namespace SoS.Solver.PolyTime

open Turing.MultiTapeTM ComputableInPolyTime
open SoS.Solver.Encoding (encRat)
open SoS.Solver.Poly SoS.Solver.Coords SoS.Solver.Oracle SoS.Solver.Loop SoS.Solver.Core

variable {α : Type} {input : α ↪ List Bool}

/-- Exponent vectors, in binary. -/
abbrev encE : List ℕ ↪ List Bool := encList encNat

/-- Indicator vectors, in unary. -/
abbrev encV : List ℕ ↪ List Bool := encList encUnary

/-- Coordinates. -/
abbrev encCrd : Crd ↪ List Bool := encPair (encOption encV) encE

/-- Points and cuts. -/
abbrev encPt : List ℚ ↪ List Bool := encList encRat

/-- A case distinction on a decidable proposition. -/
theorem ite_prop {β : Type} {encB : β ↪ List Bool} {p : α → Prop} [DecidablePred p]
    {f g : α → β} (hp : ComputableInPolyTime (fun a => decide (p a)) input encBool)
    (hf : ComputableInPolyTime f input encB) (hg : ComputableInPolyTime g input encB) :
    ComputableInPolyTime (fun a => if p a then f a else g a) input encB := by
  have := ite' hp hf hg
  simpa only [decide_eq_true_eq] using this

/-- `List.idxOf` does not depend on the lawful equality test. -/
theorem idxOf_eq_dec {β : Type} [BEq β] [LawfulBEq β] [DecidableEq β] (a : β) (l : List β) :
    l.idxOf a = @List.idxOf β instBEqOfDecidableEq a l := by
  congr
  exact lawful_beq_subsingleton _ _

theorem val_polytime : ComputableInPolyTime (fun x : List Crd × List ℚ × Crd => val x.1 x.2.1 x.2.2)
    (encPair (encList encCrd) (encPair encPt encCrd)) encRat := by
  unfold val
  have hl : ComputableTidilyInPolyTime (fun x : List Crd × List ℚ × Crd => x.1)
      (encPair (encList encCrd) (encPair encPt encCrd)) (encList encCrd) :=
    ComputableTidilyInPolyTime.fst _ _
  have hx : ComputableTidilyInPolyTime (fun x : List Crd × List ℚ × Crd => x.2.1)
      (encPair (encList encCrd) (encPair encPt encCrd)) encPt :=
    (ComputableTidilyInPolyTime.snd _ _).fst'
  have hc : ComputableTidilyInPolyTime (fun x : List Crd × List ℚ × Crd => x.2.2)
      (encPair (encList encCrd) (encPair encPt encCrd)) encCrd :=
    (ComputableTidilyInPolyTime.snd _ _).snd'
  have hidx : ComputableTidilyInPolyTime (fun x : List Crd × List ℚ × Crd => x.1.idxOf x.2.2)
      (encPair (encList encCrd) (encPair encPt encCrd)) encUnary := by
    have heq : (fun x : List Crd × List ℚ × Crd => x.1.idxOf x.2.2) =
        fun x => @List.idxOf Crd instBEqOfDecidableEq x.2.2 x.1 :=
      funext fun x => idxOf_eq_dec _ _
    rw [heq]
    exact ComputableTidilyInPolyTime.idxOfWithInput (encA := encCrd) hl hc
  have hget : ComputableInPolyTime (fun x : List Crd × List ℚ × Crd =>
      x.2.1.getD (x.1.idxOf x.2.2) 0) (encPair (encList encCrd) (encPair encPt encCrd)) encRat :=
    .of_tidy ((ComputableTidilyInPolyTime.listGetD (encA := encRat) (encL := encList encRat) 0).comp
      (g := fun x : List Crd × List ℚ × Crd => (x.2.1, x.1.idxOf x.2.2)) (hx.prod hidx))
  exact ite_prop (decide_mem (encA := encCrd) (.of_tidy hl) (.of_tidy hc)) hget (const 0)

@[fun_prop]
theorem val' {f : α → List Crd} {g : α → List ℚ} {h : α → Crd}
    (hf : ComputableInPolyTime f input (encList encCrd)) (hg : ComputableInPolyTime g input encPt)
    (hh : ComputableInPolyTime h input encCrd) :
    ComputableInPolyTime (fun a => val (f a) (g a) (h a)) input encRat :=
  val_polytime.comp (g := fun a => (f a, g a, h a)) (hf.prod (hg.prod hh))

theorem yv_polytime : ComputableInPolyTime
    (fun x : List Crd × List ℚ × List ℕ => yv x.1 x.2.1 x.2.2)
    (encPair (encList encCrd) (encPair encPt encE)) encRat := by
  unfold yv
  have hs : ComputableInPolyTime (fun x : List Crd × List ℚ × List ℕ => x.2.2.sum)
      (encPair (encList encCrd) (encPair encPt encE)) encNat :=
    .of_tidy (ComputableTidilyInPolyTime.binary_sum.comp (g := fun x : List Crd × List ℚ × List ℕ =>
      x.2.2) ((ComputableTidilyInPolyTime.snd _ _).snd'))
  have hv : ComputableInPolyTime (fun x : List Crd × List ℚ × List ℕ =>
      val x.1 x.2.1 (none, x.2.2)) (encPair (encList encCrd) (encPair encPt encE)) encRat :=
    val' (fst _ _) ((snd _ _).fst') ((const none).prod ((snd _ _).snd'))
  exact ite_prop (by fun_prop) (const 1) hv

@[fun_prop]
theorem yv' {f : α → List Crd} {g : α → List ℚ} {h : α → List ℕ}
    (hf : ComputableInPolyTime f input (encList encCrd)) (hg : ComputableInPolyTime g input encPt)
    (hh : ComputableInPolyTime h input encE) :
    ComputableInPolyTime (fun a => yv (f a) (g a) (h a)) input encRat :=
  yv_polytime.comp (g := fun a => (f a, g a, h a)) (hf.prod (hg.prod hh))

theorem wv_polytime : ComputableInPolyTime
    (fun x : List Crd × List ℚ × List ℕ × List ℕ => wv x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair (encList encCrd) (encPair encPt (encPair encV encE))) encRat := by
  unfold wv
  exact val' (fst _ _) ((snd _ _).fst') ((optionSome _ |>.comp (g := fun x : List Crd × List ℚ ×
    List ℕ × List ℕ => x.2.2.1) ((snd _ _).snd'.fst')).prod ((snd _ _).snd'.snd'))

@[fun_prop]
theorem wv' {f : α → List Crd} {g : α → List ℚ} {h k : α → List ℕ}
    (hf : ComputableInPolyTime f input (encList encCrd)) (hg : ComputableInPolyTime g input encPt)
    (hh : ComputableInPolyTime h input encV) (hk : ComputableInPolyTime k input encE) :
    ComputableInPolyTime (fun a => wv (f a) (g a) (h a) (k a)) input encRat :=
  wv_polytime.comp (g := fun a => (f a, g a, h a, k a)) (hf.prod (hg.prod (hh.prod hk)))

/-- Sparse vectors. -/
abbrev encSp : Sp ↪ List Bool := encList (encPair encCrd encRat)

theorem spAt_polytime : ComputableInPolyTime (fun x : Sp × Crd => spAt x.1 x.2)
    (encPair encSp encCrd) encRat := by
  unfold spAt
  have h : ComputableInPolyTime (fun x : Sp × Crd => x.1.filter fun q => decide (q.1 = x.2))
      (encPair encSp encCrd) encSp :=
    filterWithInput (by fun_prop) (by fun_prop)
  fun_prop

@[fun_prop]
theorem spAt' {f : α → Sp} {g : α → Crd} (hf : ComputableInPolyTime f input encSp)
    (hg : ComputableInPolyTime g input encCrd) :
    ComputableInPolyTime (fun a => spAt (f a) (g a)) input encRat :=
  spAt_polytime.comp (g := fun a => (f a, g a)) (hf.prod hg)

theorem dense_polytime : ComputableInPolyTime (fun x : List Crd × Sp => dense x.1 x.2)
    (encPair (encList encCrd) encSp) encPt := by
  unfold dense
  exact mapWithInput (by fun_prop) (by fun_prop)

@[fun_prop]
theorem dense' {f : α → List Crd} {g : α → Sp} (hf : ComputableInPolyTime f input (encList encCrd))
    (hg : ComputableInPolyTime g input encSp) :
    ComputableInPolyTime (fun a => dense (f a) (g a)) input encPt :=
  dense_polytime.comp (g := fun a => (f a, g a)) (hf.prod hg)

theorem scale_polytime : ComputableInPolyTime (fun x : ℚ × Sp => scale x.1 x.2)
    (encPair encRat encSp) encSp := by
  unfold scale
  exact mapWithInput (by fun_prop) (by fun_prop)

@[fun_prop]
theorem scale' {f : α → ℚ} {g : α → Sp} (hf : ComputableInPolyTime f input encRat)
    (hg : ComputableInPolyTime g input encSp) :
    ComputableInPolyTime (fun a => scale (f a) (g a)) input encSp :=
  scale_polytime.comp (g := fun a => (f a, g a)) (hf.prod hg)

theorem spY_polytime : ComputableInPolyTime (fun x : ℕ × RawPoly => spY x.1 x.2)
    (encPair encUnary encRaw) encSp := by
  unfold spY
  exact mapWithInput (by fun_prop) (by fun_prop)

@[fun_prop]
theorem spY' {f : α → ℕ} {g : α → RawPoly} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encRaw) :
    ComputableInPolyTime (fun a => spY (f a) (g a)) input encSp :=
  spY_polytime.comp (g := fun a => (f a, g a)) (hf.prod hg)

theorem spW_polytime : ComputableInPolyTime (fun x : ℕ × List ℕ × RawPoly => spW x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encV encRaw)) encSp := by
  unfold spW
  exact mapWithInput (by fun_prop) (by fun_prop)

@[fun_prop]
theorem spW' {f : α → ℕ} {g : α → List ℕ} {h : α → RawPoly}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encV)
    (hh : ComputableInPolyTime h input encRaw) :
    ComputableInPolyTime (fun a => spW (f a) (g a) (h a)) input encSp :=
  spW_polytime.comp (g := fun a => (f a, g a, h a)) (hf.prod (hg.prod hh))

theorem evalY_polytime : ComputableInPolyTime
    (fun x : ℕ × List Crd × List ℚ × RawPoly => evalY x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair (encList encCrd) (encPair encPt encRaw))) encRat := by
  unfold evalY
  have h : ComputableInPolyTime (fun x : ℕ × List Crd × List ℚ × RawPoly =>
      x.2.2.2.map fun t => t.2 * yv x.2.1 x.2.2.1 (expo x.1 t.1))
      (encPair encUnary (encPair (encList encCrd) (encPair encPt encRaw))) encPt :=
    mapWithInput (by fun_prop) (by fun_prop)
  fun_prop

@[fun_prop]
theorem evalY' {f : α → ℕ} {g : α → List Crd} {h : α → List ℚ} {k : α → RawPoly}
    (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input (encList encCrd))
    (hh : ComputableInPolyTime h input encPt) (hk : ComputableInPolyTime k input encRaw) :
    ComputableInPolyTime (fun a => evalY (f a) (g a) (h a) (k a)) input encRat :=
  evalY_polytime.comp (g := fun a => (f a, g a, h a, k a)) (hf.prod (hg.prod (hh.prod hk)))

theorem polyRaw_polytime : ComputableInPolyTime (fun x : List (List ℕ) × List ℚ => polyRaw x.1 x.2)
    (encPair (encList encE) encPt) encRaw := by
  unfold polyRaw
  fun_prop

@[fun_prop]
theorem polyRaw' {f : α → List (List ℕ)} {g : α → List ℚ}
    (hf : ComputableInPolyTime f input (encList encE)) (hg : ComputableInPolyTime g input encPt) :
    ComputableInPolyTime (fun a => polyRaw (f a) (g a)) input encRaw :=
  polyRaw_polytime.comp (g := fun a => (f a, g a)) (hf.prod hg)

theorem mulRaw_polytime :
    ComputableInPolyTime (fun x : ℕ × RawPoly × RawPoly => mulRaw x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encRaw encRaw)) encRaw := by
  unfold mulRaw
  exact flatMapWithInput (by fun_prop) (mapWithInput (by fun_prop) (by fun_prop))

@[fun_prop]
theorem mulRaw' {f : α → ℕ} {g h : α → RawPoly}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encRaw)
    (hh : ComputableInPolyTime h input encRaw) :
    ComputableInPolyTime (fun a => mulRaw (f a) (g a) (h a)) input encRaw :=
  mulRaw_polytime.comp (g := fun a => (f a, g a, h a)) (hf.prod (hg.prod hh))

end SoS.Solver.PolyTime
