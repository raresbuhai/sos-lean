module

public import SumOfSquaresSolver.Algorithm.PolyTime.Coords

/-!
# Polynomial time: the oracle

Certificates for the tests and cuts of `SumOfSquaresSolver/Algorithm/Oracle.lean` and for the
oracle.
-/

@[expose] public section

namespace SoS.Solver.PolyTime

open Turing.MultiTapeTM ComputableInPolyTime
open SoS.Solver.Encoding (encRat)
open SoS.Solver.Poly SoS.Solver.Coords SoS.Solver.Oracle SoS.Solver.Loop SoS.Solver.Core

variable {α : Type} {input : α ↪ List Bool}

/-! ### The oracle -/

@[fun_prop]
theorem unitVec' {f g : α → ℕ} {h : α → ℚ} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encUnary) (hh : ComputableInPolyTime h input encRat) :
    ComputableInPolyTime (fun a => unitVec (f a) (g a) (h a)) input encPt := by
  unfold unitVec
  exact mapWithInput (by fun_prop) (by fun_prop)

theorem orDef_polytime : ComputableInPolyTime orDef encPt encPt := by
  unfold orDef
  have hall : ComputableInPolyTime (fun a : List ℚ => a.all fun q => decide (q = 0)) encPt
      encBool :=
    allWithInput (by fun_prop) (by fun_prop)
  exact ite' hall (unitVec' (by fun_prop) (const 0) (const 1)) id'

@[fun_prop]
theorem orDef' {f : α → List ℚ} (hf : ComputableInPolyTime f input encPt) :
    ComputableInPolyTime (fun a => orDef (f a)) input encPt :=
  orDef_polytime.comp (g := f) hf

theorem boxCuts_polytime : ComputableInPolyTime (fun x : ℚ × List ℚ => boxCuts x.1 x.2)
    (encPair encRat encPt) (encList encPt) := by
  unfold boxCuts
  have hz : ComputableInPolyTime (fun x : ℚ × List ℚ => x.2.zipIdx) (encPair encRat encPt)
      (encList (encPair encRat encUnary)) :=
    .of_tidy ((ComputableTidilyInPolyTime.zipIdx encRat).comp (g := fun x : ℚ × List ℚ => x.2)
      (ComputableTidilyInPolyTime.snd _ _))
  have hf : ComputableInPolyTime (fun x : ℚ × List ℚ =>
      x.2.zipIdx.filter fun p => decide (x.1 < |p.1|)) (encPair encRat encPt)
      (encList (encPair encRat encUnary)) :=
    filterWithInput hz (by fun_prop)
  exact mapWithInput hf (by fun_prop)

@[fun_prop]
theorem boxCuts' {f : α → ℚ} {g : α → List ℚ} (hf : ComputableInPolyTime f input encRat)
    (hg : ComputableInPolyTime g input encPt) :
    ComputableInPolyTime (fun a => boxCuts (f a) (g a)) input (encList encPt) :=
  boxCuts_polytime.comp (g := fun a => (f a, g a)) (hf.prod hg)

/-- The moment matrix of the moments of a point. -/
theorem momRowsY_polytime : ComputableInPolyTime
    (fun x : (ℕ × List Crd × List ℚ) × ℚ × List (List ℕ) =>
      momRows x.1.1 (yv x.1.2.1 x.1.2.2) x.2.1 x.2.2)
    (encPair (encPair encUnary (encPair (encList encCrd) encPt)) (encPair encRat (encList encE)))
    (encList encPt) := by
  unfold momRows
  exact mapWithInput (by fun_prop) (mapWithInput (by fun_prop) (by fun_prop))

/-- The moment matrix of an auxiliary sequence of a point. -/
theorem momRowsW_polytime : ComputableInPolyTime
    (fun x : (ℕ × List Crd × List ℚ × List ℕ) × ℚ × List (List ℕ) =>
      momRows x.1.1 (wv x.1.2.1 x.1.2.2.1 x.1.2.2.2) x.2.1 x.2.2)
    (encPair (encPair encUnary (encPair (encList encCrd) (encPair encPt encV)))
      (encPair encRat (encList encE))) (encList encPt) := by
  unfold momRows
  exact mapWithInput (by fun_prop) (mapWithInput (by fun_prop) (by fun_prop))

theorem sqRaw_polytime : ComputableInPolyTime
    (fun x : ℕ × List (List ℕ) × List ℤ => sqRaw x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair (encList encE) (encList encIntBin))) encRaw := by
  unfold sqRaw
  have hw : ComputableInPolyTime (fun x : ℕ × List (List ℕ) × List ℤ =>
      x.2.2.map (Int.cast : ℤ → ℚ))
      (encPair encUnary (encPair (encList encE) (encList encIntBin))) encPt :=
    mapWithInput (by fun_prop) (by fun_prop)
  fun_prop

@[fun_prop]
theorem sqRaw' {f : α → ℕ} {g : α → List (List ℕ)} {h : α → List ℤ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input (encList encE))
    (hh : ComputableInPolyTime h input (encList encIntBin)) :
    ComputableInPolyTime (fun a => sqRaw (f a) (g a) (h a)) input encRaw :=
  sqRaw_polytime.comp (g := fun a => (f a, g a, h a)) (hf.prod (hg.prod hh))

@[fun_prop]
theorem pdTestRat' {f : α → List (List ℚ)} (hf : ComputableInPolyTime f input (encList encPt)) :
    ComputableInPolyTime (fun a => PDTestRat.test (f a)) input (encOption (encList encIntBin)) :=
  PDTestRat.test_polytime.comp (g := f) hf

/-- The input of a positive definiteness test of the moments: `(n, cs, τ, ms, c)`. -/
abbrev encPsdY : ℕ × List Crd × ℚ × List (List ℕ) × List ℚ ↪ List Bool :=
  encPair encUnary (encPair (encList encCrd) (encPair encRat (encPair (encList encE) encPt)))

theorem psdYCuts_polytime : ComputableInPolyTime
    (fun x : ℕ × List Crd × ℚ × List (List ℕ) × List ℚ =>
      psdYCuts x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) encPsdY (encList encPt) := by
  unfold psdYCuts
  have hrows : ComputableInPolyTime (fun x : ℕ × List Crd × ℚ × List (List ℕ) × List ℚ =>
      momRows x.1 (yv x.2.1 x.2.2.2.2) x.2.2.1 x.2.2.2.1) encPsdY (encList encPt) :=
    momRowsY_polytime.comp (g := fun x : ℕ × List Crd × ℚ × List (List ℕ) × List ℚ =>
      ((x.1, x.2.1, x.2.2.2.2), x.2.2.1, x.2.2.2.1)) (by fun_prop)
  have htest := pdTestRat' hrows
  have hbody : ComputableInPolyTime (fun p : (ℕ × List Crd × ℚ × List (List ℕ) × List ℚ) ×
      List ℤ => [orDef (dense p.1.2.1 (scale (-1) (spY p.1.1 (sqRaw p.1.1 p.1.2.2.2.1 p.2))))])
      (encPair encPsdY (encList encIntBin)) (encList encPt) := by fun_prop
  exact .of_tidy (ComputableTidilyInPolyTime.optionElimWithInput htest.tidy
    (ComputableTidilyInPolyTime.const []) hbody.tidy)

/-- The input of a positive definiteness test of an auxiliary sequence: `(n, cs, τ, v, ms, c)`. -/
abbrev encPsdW : ℕ × List Crd × ℚ × List ℕ × List (List ℕ) × List ℚ ↪ List Bool :=
  encPair encUnary (encPair (encList encCrd) (encPair encRat (encPair encV
    (encPair (encList encE) encPt))))

theorem psdWCuts_polytime : ComputableInPolyTime
    (fun x : ℕ × List Crd × ℚ × List ℕ × List (List ℕ) × List ℚ =>
      psdWCuts x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) encPsdW (encList encPt) := by
  unfold psdWCuts
  have hrows : ComputableInPolyTime (fun x : ℕ × List Crd × ℚ × List ℕ × List (List ℕ) × List ℚ =>
      momRows x.1 (wv x.2.1 x.2.2.2.2.2 x.2.2.2.1) x.2.2.1 x.2.2.2.2.1) encPsdW (encList encPt) :=
    momRowsW_polytime.comp (g := fun x : ℕ × List Crd × ℚ × List ℕ × List (List ℕ) × List ℚ =>
      ((x.1, x.2.1, x.2.2.2.2.2, x.2.2.2.1), x.2.2.1, x.2.2.2.2.1)) (by fun_prop)
  have htest := pdTestRat' hrows
  have hbody : ComputableInPolyTime (fun p : (ℕ × List Crd × ℚ × List ℕ × List (List ℕ) ×
      List ℚ) × List ℤ => [orDef (dense p.1.2.1 (scale (-1) (spW p.1.1 p.1.2.2.2.1
        (sqRaw p.1.1 p.1.2.2.2.2.1 p.2))))])
      (encPair encPsdW (encList encIntBin)) (encList encPt) := by fun_prop
  exact .of_tidy (ComputableTidilyInPolyTime.optionElimWithInput htest.tidy
    (ComputableTidilyInPolyTime.const []) hbody.tidy)

theorem resid_polytime : ComputableInPolyTime
    (fun x : ℕ × List Crd × List ℚ × List ℕ × RawPoly × List ℕ =>
      resid x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    (encPair encUnary (encPair (encList encCrd) (encPair encPt (encPair encV
      (encPair encRaw encE))))) encRat := by
  unfold resid
  fun_prop

@[fun_prop]
theorem resid' {f : α → ℕ} {g : α → List Crd} {h : α → List ℚ} {k : α → List ℕ}
    {l : α → RawPoly} {m : α → List ℕ} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input (encList encCrd)) (hh : ComputableInPolyTime h input encPt)
    (hk : ComputableInPolyTime k input encV) (hl : ComputableInPolyTime l input encRaw)
    (hm : ComputableInPolyTime m input encE) :
    ComputableInPolyTime (fun a => resid (f a) (g a) (h a) (k a) (l a) (m a)) input encRat :=
  resid_polytime.comp (g := fun a => (f a, g a, h a, k a, l a, m a))
    (hf.prod (hg.prod (hh.prod (hk.prod (hl.prod hm)))))

theorem distSp_polytime : ComputableInPolyTime
    (fun x : ℕ × List Crd × List ℚ × List ℕ × RawPoly × List (List ℕ) =>
      distSp x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    (encPair encUnary (encPair (encList encCrd) (encPair encPt (encPair encV
      (encPair encRaw (encList encE)))))) encSp := by
  unfold distSp
  exact flatMapWithInput (by fun_prop) (by fun_prop)

@[fun_prop]
theorem distSp' {f : α → ℕ} {g : α → List Crd} {h : α → List ℚ} {k : α → List ℕ}
    {l : α → RawPoly} {m : α → List (List ℕ)} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input (encList encCrd)) (hh : ComputableInPolyTime h input encPt)
    (hk : ComputableInPolyTime k input encV) (hl : ComputableInPolyTime l input encRaw)
    (hm : ComputableInPolyTime m input (encList encE)) :
    ComputableInPolyTime (fun a => distSp (f a) (g a) (h a) (k a) (l a) (m a)) input encSp :=
  distSp_polytime.comp (g := fun a => (f a, g a, h a, k a, l a, m a))
    (hf.prod (hg.prod (hh.prod (hk.prod (hl.prod hm)))))

theorem distCuts_polytime : ComputableInPolyTime
    (fun x : ℕ × List Crd × ℚ × List ℚ × List ℕ × List (List ℕ) × RawPoly × ℚ =>
      distCuts x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2)
    (encPair encUnary (encPair (encList encCrd) (encPair encRat (encPair encPt (encPair encV
      (encPair (encList encE) (encPair encRaw encRat))))))) (encList encPt) := by
  unfold distCuts
  have hsum : ComputableInPolyTime
      (fun x : ℕ × List Crd × ℚ × List ℚ × List ℕ × List (List ℕ) × RawPoly × ℚ =>
        (x.2.2.2.2.2.1.map fun e => resid x.1 x.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.2.1 e ^ 2))
      (encPair encUnary (encPair (encList encCrd) (encPair encRat (encPair encPt (encPair encV
        (encPair (encList encE) (encPair encRaw encRat))))))) encPt :=
    mapWithInput (by fun_prop) (by fun_prop)
  exact ite_prop (by fun_prop) (by fun_prop) (const [])

@[fun_prop]
theorem psdYCuts' {f : α → ℕ} {g : α → List Crd} {h : α → ℚ} {k : α → List (List ℕ)}
    {l : α → List ℚ} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input (encList encCrd)) (hh : ComputableInPolyTime h input encRat)
    (hk : ComputableInPolyTime k input (encList encE)) (hl : ComputableInPolyTime l input encPt) :
    ComputableInPolyTime (fun a => psdYCuts (f a) (g a) (h a) (k a) (l a)) input (encList encPt) :=
  psdYCuts_polytime.comp (g := fun a => (f a, g a, h a, k a, l a))
    (hf.prod (hg.prod (hh.prod (hk.prod hl))))

@[fun_prop]
theorem psdWCuts' {f : α → ℕ} {g : α → List Crd} {h : α → ℚ} {k : α → List ℕ}
    {m : α → List (List ℕ)} {l : α → List ℚ} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input (encList encCrd)) (hh : ComputableInPolyTime h input encRat)
    (hk : ComputableInPolyTime k input encV) (hm : ComputableInPolyTime m input (encList encE))
    (hl : ComputableInPolyTime l input encPt) :
    ComputableInPolyTime (fun a => psdWCuts (f a) (g a) (h a) (k a) (m a) (l a)) input
      (encList encPt) :=
  psdWCuts_polytime.comp (g := fun a => (f a, g a, h a, k a, m a, l a))
    (hf.prod (hg.prod (hh.prod (hk.prod (hm.prod hl)))))

@[fun_prop]
theorem distCuts' {f : α → ℕ} {g : α → List Crd} {h : α → ℚ} {k : α → List ℚ} {l : α → List ℕ}
    {m : α → List (List ℕ)} {o : α → RawPoly} {r : α → ℚ}
    (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input (encList encCrd)) (hh : ComputableInPolyTime h input encRat)
    (hk : ComputableInPolyTime k input encPt) (hl : ComputableInPolyTime l input encV)
    (hm : ComputableInPolyTime m input (encList encE)) (ho : ComputableInPolyTime o input encRaw)
    (hr : ComputableInPolyTime r input encRat) :
    ComputableInPolyTime (fun a => distCuts (f a) (g a) (h a) (k a) (l a) (m a) (o a) (r a)) input
      (encList encPt) :=
  distCuts_polytime.comp (g := fun a => (f a, g a, h a, k a, l a, m a, o a, r a))
    (hf.prod (hg.prod (hh.prod (hk.prod (hl.prod (hm.prod (ho.prod hr)))))))

/-- The data of a set. -/
abbrev encSD : SetData ↪ List Bool :=
  encPair encV (encPair (encList encE) (encPair (encList encE) (encPair encRaw encRat)))

/-- Contexts of the loop. -/
abbrev encCtx : Ctx ↪ List Bool :=
  encPair encUnary (encPair (encList encCrd) (encPair (encList encE) (encPair (encList encSD)
    (encPair encRaw (encPair (encList encRaw) (encPair encRat (encPair encRat encRat)))))))

theorem cuts_polytime : ComputableInPolyTime
    (fun x : Ctx × List ℚ => cuts x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.2.2.1
      x.1.2.2.2.2.2.2.2.1 x.1.2.2.2.2.2.2.2.2 x.2) (encPair encCtx encPt) (encList encPt) := by
  unfold cuts
  have h1 : ComputableInPolyTime (fun x : Ctx × List ℚ =>
      x.1.2.2.2.1.flatMap fun d => psdWCuts x.1.1 x.1.2.1 x.1.2.2.2.2.2.2.2.1 d.1 d.2.1 x.2)
      (encPair encCtx encPt) (encList encPt) :=
    flatMapWithInput (by fun_prop) (by fun_prop)
  have h2 : ComputableInPolyTime (fun x : Ctx × List ℚ =>
      x.1.2.2.2.1.flatMap fun d => distCuts x.1.1 x.1.2.1 x.1.2.2.2.2.2.2.1 x.2 d.1 d.2.2.1
        d.2.2.2.1 d.2.2.2.2)
      (encPair encCtx encPt) (encList encPt) :=
    flatMapWithInput (by fun_prop) (by fun_prop)
  fun_prop

theorem objVal_polytime : ComputableInPolyTime (fun x : Ctx × List ℚ => ctxObj x.1 x.2)
    (encPair encCtx encPt) encRat := by
  unfold ctxObj objVal
  have h : ComputableInPolyTime (fun x : Ctx × List ℚ =>
      x.1.2.2.2.2.2.1.map fun q => evalY x.1.1 x.1.2.1 x.2 q ^ 2)
      (encPair encCtx encPt) encPt :=
    mapWithInput (by fun_prop) (by fun_prop)
  fun_prop

theorem objSp_polytime : ComputableInPolyTime
    (fun x : Ctx × List ℚ => objSp x.1.1 x.1.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2.1 x.2)
    (encPair encCtx encPt) encSp := by
  unfold objSp
  have h : ComputableInPolyTime (fun x : Ctx × List ℚ =>
      x.1.2.2.2.2.2.1.flatMap fun q => scale (2 * evalY x.1.1 x.1.2.1 x.2 q) (spY x.1.1 q))
      (encPair encCtx encPt) encSp :=
    flatMapWithInput (by fun_prop) (by fun_prop)
  fun_prop

/-- **The oracle runs in polynomial time.** -/
theorem oracle_polytime : ComputableInPolyTime (fun x : Ctx × List ℚ => ctxOracle x.1 x.2)
    (encPair encCtx encPt) (encPair encBool encPt) := by
  unfold ctxOracle oracle
  have hc := cuts_polytime
  have ho := objSp_polytime
  have hempty : ComputableInPolyTime (fun x : Ctx × List ℚ => (cuts x.1.1 x.1.2.1 x.1.2.2.1
      x.1.2.2.2.1 x.1.2.2.2.2.2.2.1 x.1.2.2.2.2.2.2.2.1 x.1.2.2.2.2.2.2.2.2 x.2).isEmpty)
      (encPair encCtx encPt) encBool := by fun_prop
  refine ite' hempty ((const true).prod (by fun_prop)) ((const false).prod (by fun_prop))

end SoS.Solver.PolyTime
