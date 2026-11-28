module

public import SumOfSquaresSolver.Prover.Defs
public import SumOfSquaresSolver.Algorithm.PolyTime

/-!
# The prover runs in polynomial time

Certificates (`Turing.MultiTapeTM.ComputableInPolyTime`) for the functions of
`SumOfSquaresSolver/Prover/Defs.lean`, in the input and a unary budget, ending with
`SoS.Solver.Prover.proverCore_polytime`. The solver on the reduced problem is
`SoS.Solver.PolyTime.core_polytime`, composed with the reduced problem, the accuracies, and the
budget `L' = (|P'| + 4)³`, written in unary in time polynomial in `|P'|`
(`Turing.MultiTapeTM.ComputableInPolyTime.encoding_length`), and mapped by the output with
`Turing.MultiTapeTM.ComputableInPolyTime.optionMapWithInput`. Every list is built by maps over
budgeted lists (`SoS.Solver.Mono.allB`, `SoS.Solver.Core.setsB`, `SoS.Solver.Poly.prodRaw`) and
ranges of lengths of such lists, so no loop is needed beyond those of the solver; the offsets
`zOff` and `wOff` of the variables are lengths of concatenations of such lists, so they are
computed in unary.

The certificates of the parts (`SoS.Solver.Prover.ProverTime`) use cslib-frontier's encodings, as
`SoS.Solver.PolyTime.core_polytimeM` does; they agree with those of `SoS.Solver` by `rfl`.
-/

@[expose] public section

namespace SoS.Solver.Prover

open Turing.MultiTapeTM ComputableInPolyTime
open SoS.Solver.Encoding (encRat)
open SoS.Solver.Poly SoS.Solver.Coords SoS.Solver.PolyTime

namespace ProverTime

open SoS.Solver.Core

variable {α : Type} {input : α ↪ List Bool} {f : α → Input × ℕ}

/-! ### The problem, within the budget -/

theorem budget' (hf : ComputableInPolyTime f input encCore) :
    ComputableInPolyTime (fun a => (f a).2) input encUnary := by
  fun_prop

theorem ineqs' (hf : ComputableInPolyTime f input encCore) :
    ComputableInPolyTime (fun a => (f a).1.1.ineqs) input (encList encRaw) := by
  fun_prop

theorem eqs' (hf : ComputableInPolyTime f input encCore) :
    ComputableInPolyTime (fun a => (f a).1.1.eqs) input (encList encRaw) := by
  fun_prop

@[fun_prop]
theorem nV' (hf : ComputableInPolyTime f input encCore) :
    ComputableInPolyTime (fun a => nV (f a)) input encUnary := by
  unfold nV
  exact binary_min_unary' (by fun_prop) (by fun_prop)

@[fun_prop]
theorem deg' (hf : ComputableInPolyTime f input encCore) :
    ComputableInPolyTime (fun a => deg (f a)) input encUnary := by
  unfold deg
  exact binary_min_unary' (by fun_prop) (by fun_prop)

@[fun_prop]
theorem ds' (hf : ComputableInPolyTime f input encCore) :
    ComputableInPolyTime (fun a => ds (f a)) input encV := by
  unfold ds
  exact mapWithInput (ineqs' hf) (degCap' (nV' (by fun_prop)) (by fun_prop) (by fun_prop))

@[fun_prop]
theorem blocks' (hf : ComputableInPolyTime f input encCore) :
    ComputableInPolyTime (fun a => blocks (f a)) input (encList encV) := by
  unfold blocks
  exact cons' (const []) (setsB' (budget' hf) (deg' hf) (ds' hf))

@[fun_prop]
theorem blk' {k : α → ℕ} (hf : ComputableInPolyTime f input encCore)
    (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a => blk (f a) (k a)) input encV := by
  unfold blk
  exact listGetDWithInput (blocks' hf) hk []

@[fun_prop]
theorem idx' {v : α → List ℕ} (hf : ComputableInPolyTime f input encCore)
    (hv : ComputableInPolyTime v input encV) :
    ComputableInPolyTime (fun a => idx (f a) (v a)) input encV := by
  unfold idx
  exact filterWithInput (unary_range' ((length_list encRaw).comp (ineqs' hf))) (by fun_prop)

@[fun_prop]
theorem ms' {v : α → List ℕ} (hf : ComputableInPolyTime f input encCore)
    (hv : ComputableInPolyTime v input encV) :
    ComputableInPolyTime (fun a => ms (f a) (v a)) input (encList encE) := by
  unfold ms
  exact allBE' (budget' hf) (nV' hf) (.of_tidy ((ComputableTidilyInPolyTime.unary_div_const 2).comp
    (sub_dsum' (deg' hf) (ds' hf) hv).tidy))

@[fun_prop]
theorem prodOf' {v : α → List ℕ} (hf : ComputableInPolyTime f input encCore)
    (hv : ComputableInPolyTime v input encV) :
    ComputableInPolyTime (fun a => prodOf (f a) (v a)) input encRaw := by
  unfold prodOf
  exact prodRaw' (nV' hf) (budget' hf) (pick' (ineqs' hf) hv)

@[fun_prop]
theorem gsz' {k : α → ℕ} (hf : ComputableInPolyTime f input encCore)
    (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a => gsz (f a) (k a)) input encUnary := by
  unfold gsz
  exact (length_list encE).comp (ms' hf (blk' hf hk))

@[fun_prop]
theorem eqP' {j : α → ℕ} (hf : ComputableInPolyTime f input encCore)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a => eqP (f a) (j a)) input encRaw := by
  unfold eqP
  exact listGetDWithInput (eqs' hf) hj []

@[fun_prop]
theorem eqDeg' {j : α → ℕ} (hf : ComputableInPolyTime f input encCore)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a => eqDeg (f a) (j a)) input encUnary := by
  unfold eqDeg
  exact degCap' (nV' hf) (unary_add' (deg' hf) (const 1)) (eqP' hf hj)

@[fun_prop]
theorem mr' {j : α → ℕ} (hf : ComputableInPolyTime f input encCore)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a => mr (f a) (j a)) input (encList encE) := by
  unfold mr
  exact ite_prop (unary_le' (eqDeg' hf hj) (deg' hf))
    (allBE' (budget' hf) (nV' hf) (unary_sub' (deg' hf) (eqDeg' hf hj))) (const [])

/-! ### The variables of the reduced problem -/

/-- The offset `zOff x k` is the length of the concatenated exponent vectors of the blocks before
`k`, so it is computed in unary. -/
theorem zOff_eq (x : Input × ℕ) (k : ℕ) :
    zOff x k = ((List.range k).flatMap fun k' => ms x (blk x k')).length := by
  rw [List.length_flatMap]
  rfl

@[fun_prop]
theorem zOff' {k : α → ℕ} (hf : ComputableInPolyTime f input encCore)
    (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a => zOff (f a) (k a)) input encUnary := by
  simp only [zOff_eq]
  exact (length_list encE).comp (flatMapWithInput (unary_range' hk)
    (ms' (by fun_prop) (blk' (by fun_prop) (by fun_prop))))

@[fun_prop]
theorem nZ' (hf : ComputableInPolyTime f input encCore) :
    ComputableInPolyTime (fun a => nZ (f a)) input encUnary := by
  unfold nZ
  exact zOff' hf ((length_list encV).comp (blocks' hf))

/-- The offset `wOff x j`, as `nZ x` plus a length. -/
theorem wOff_eq (x : Input × ℕ) (j : ℕ) :
    wOff x j = nZ x + ((List.range j).flatMap (mr x)).length := by
  rw [List.length_flatMap]
  rfl

@[fun_prop]
theorem wOff' {j : α → ℕ} (hf : ComputableInPolyTime f input encCore)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a => wOff (f a) (j a)) input encUnary := by
  simp only [wOff_eq]
  exact unary_add' (nZ' hf) ((length_list encE).comp (flatMapWithInput (unary_range' hj)
    (mr' (by fun_prop) (by fun_prop))))

@[fun_prop]
theorem nVars' (hf : ComputableInPolyTime f input encCore) :
    ComputableInPolyTime (fun a => nVars (f a)) input encUnary := by
  unfold nVars
  exact wOff' hf ((length_list encRaw).comp (eqs' hf))

/-- `1` if `i = p`, else `0`, in binary. -/
theorem indicator' {i p : α → ℕ} (hi : ComputableInPolyTime i input encUnary)
    (hp : ComputableInPolyTime p input encUnary) :
    ComputableInPolyTime (fun a => if i a = p a then 1 else 0) input encNat :=
  ite_prop (decide_eq' hi hp) (const 1) (const 0)

@[fun_prop]
theorem pairV' {N p q : α → ℕ} (hN : ComputableInPolyTime N input encUnary)
    (hp : ComputableInPolyTime p input encUnary) (hq : ComputableInPolyTime q input encUnary) :
    ComputableInPolyTime (fun a => pairV (N a) (p a) (q a)) input encE := by
  unfold pairV
  exact mapWithInput (unary_range' hN) (binary_add' (indicator' (snd _ _) (by fun_prop))
    (indicator' (snd _ _) (by fun_prop)))

@[fun_prop]
theorem unitV' {N p : α → ℕ} (hN : ComputableInPolyTime N input encUnary)
    (hp : ComputableInPolyTime p input encUnary) :
    ComputableInPolyTime (fun a => unitV (N a) (p a)) input encE := by
  unfold unitV
  exact mapWithInput (unary_range' hN) (indicator' (snd _ _) (by fun_prop))

/-! ### The reduced problem -/

theorem sizeZ' (hf : ComputableInPolyTime f input encCore) :
    ComputableInPolyTime (fun a => sizeZ (f a).1 (f a).2) input encUnary :=
  sizeZ_polytime.comp hf

@[fun_prop]
theorem mu' (hf : ComputableInPolyTime f input encCore) :
    ComputableInPolyTime (fun a => mu (f a)) input encRat := by
  unfold mu
  have hZ := sizeZ' hf
  fun_prop

@[fun_prop]
theorem tgt' (hf : ComputableInPolyTime f input encCore) :
    ComputableInPolyTime (fun a => tgt (f a)) input encRaw := by
  unfold tgt
  exact listAppend' (listAppend' (by fun_prop) (cons' ((const []).prod (by fun_prop)) (const [])))
    (mapWithInput (ms' hf (const [])) ((addE' (nV' (by fun_prop)) (snd _ _) (snd _ _)).prod
      (rat_neg' (mu' (by fun_prop)))))

@[fun_prop]
theorem alphas' (hf : ComputableInPolyTime f input encCore) :
    ComputableInPolyTime (fun a => alphas (f a)) input (encList encE) := by
  unfold alphas
  exact allBE' (budget' hf) (nV' hf) (deg' hf)

@[fun_prop]
theorem zCoef' {e : α → List ℕ} {k i j : α → ℕ} (hf : ComputableInPolyTime f input encCore)
    (he : ComputableInPolyTime e input encE) (hk : ComputableInPolyTime k input encUnary)
    (hi : ComputableInPolyTime i input encUnary) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a => zCoef (f a) (e a) (k a) (i a) (j a)) input encRat := by
  unfold zCoef
  have hm := ms' hf (blk' hf hk)
  exact coeff' (nV' hf) (shift' (nV' hf) (addE' (nV' hf) (listGetDWithInput hm hi [])
    (listGetDWithInput hm hj [])) (prodOf' hf (blk' hf hk))) he

@[fun_prop]
theorem wCoef' {e : α → List ℕ} {j i : α → ℕ} (hf : ComputableInPolyTime f input encCore)
    (he : ComputableInPolyTime e input encE) (hj : ComputableInPolyTime j input encUnary)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a => wCoef (f a) (e a) (j a) (i a)) input encRat := by
  unfold wCoef
  exact coeff' (nV' hf) (shift' (nV' hf) (listGetDWithInput (mr' hf hj) hi []) (eqP' hf hj)) he

/-- The equality `h_α`. -/
theorem hEq_polytime : ComputableInPolyTime (fun p : (Input × ℕ) × List ℕ => hEq p.1 p.2)
    (encPair encCore encE) encRaw := by
  unfold hEq
  refine listAppend' (listAppend' ?_ ?_) (cons' ((const []).prod (rat_neg' (coeff' (nV' (fst _ _))
    (tgt' (fst _ _)) (snd _ _)))) (const []))
  · refine flatMapWithInput (unary_range' ((length_list encV).comp (blocks' (fst _ _)))) ?_
    refine flatMapWithInput (unary_range' (gsz' (by fun_prop) (by fun_prop))) ?_
    refine mapWithInput (unary_range' (gsz' (by fun_prop) (by fun_prop))) ?_
    exact (pairV' (nVars' (by fun_prop)) (unary_add' (zOff' (by fun_prop) (by fun_prop))
      (by fun_prop)) (unary_add' (zOff' (by fun_prop) (by fun_prop)) (by fun_prop))).prod
      (zCoef' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
  · refine flatMapWithInput (unary_range' ((length_list encRaw).comp (eqs' (fst _ _)))) ?_
    refine mapWithInput (unary_range' ((length_list encE).comp (mr' (by fun_prop)
      (by fun_prop)))) ?_
    exact (unitV' (nVars' (by fun_prop)) (unary_add' (wOff' (by fun_prop) (by fun_prop))
      (by fun_prop))).prod (wCoef' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))

@[fun_prop]
theorem hEq' {e : α → List ℕ} (hf : ComputableInPolyTime f input encCore)
    (he : ComputableInPolyTime e input encE) :
    ComputableInPolyTime (fun a => hEq (f a) (e a)) input encRaw :=
  hEq_polytime.comp (g := fun a => (f a, e a)) (hf.prod he)

@[fun_prop]
theorem bigB' (hf : ComputableInPolyTime f input encCore) :
    ComputableInPolyTime (fun a => bigB (f a)) input encRat := by
  unfold bigB
  have hZ := sizeZ' hf
  fun_prop

@[fun_prop]
theorem ballR' (hf : ComputableInPolyTime f input encCore) :
    ComputableInPolyTime (fun a => ballR (f a)) input encRaw := by
  unfold ballR
  exact cons' ((const []).prod (bigB' hf)) (mapWithInput (unary_range' (nVars' hf))
    ((pairV' (nVars' (by fun_prop)) (snd _ _) (snd _ _)).prod (const (-1))))

/-- The reduced problem, with cslib-frontier's encodings. -/
theorem reduced_polytimeM : ComputableInPolyTime reduced encCore encProblemM := by
  change ComputableInPolyTime (fun x => (nVars x, 2, ([ballR x], (alphas x).map (hEq x)),
    (([] : RawPoly), ([] : List RawPoly)))) _ _
  exact (toBinary' (nVars' id')).prod ((const 2).prod (((cons' (ballR' id') (const [])).prod
    (mapWithInput (alphas' id') hEq_polytime)).prod (const ([], []))))

@[fun_prop]
theorem rawAbs1' {p : α → RawPoly} (hp : ComputableInPolyTime p input encRaw) :
    ComputableInPolyTime (fun a => rawAbs1 (p a)) input encRat := by
  unfold rawAbs1
  exact rat_sum' (mapWithInput hp (rat_abs' (by fun_prop)))

/-- The accuracy `η`, with cslib-frontier's encodings. -/
theorem eta_polytimeM : ComputableInPolyTime eta encCore encRat := by
  change ComputableInPolyTime (fun x => mu x /
    (2 * ((alphas x).map fun α => rawAbs1 (hEq x α)).sum + 2)) _ _
  exact rat_div' (mu' id') (rat_add' (rat_mul' (const 2) (rat_sum' (mapWithInput (alphas' id')
    (rawAbs1' hEq_polytime)))) (const 2))

/-! ### The output -/

variable {M : α → RawPoly}

@[fun_prop]
theorem readQ' {k i j : α → ℕ} (hf : ComputableInPolyTime f input encCore)
    (hM : ComputableInPolyTime M input encRaw) (hk : ComputableInPolyTime k input encUnary)
    (hi : ComputableInPolyTime i input encUnary) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a => readQ (f a) (M a) (k a) (i a) (j a)) input encRat := by
  unfold readQ
  exact coeff' (nVars' hf) hM (pairV' (nVars' hf) (unary_add' (zOff' hf hk) hi)
    (unary_add' (zOff' hf hk) hj))

@[fun_prop]
theorem readR' {j i : α → ℕ} (hf : ComputableInPolyTime f input encCore)
    (hM : ComputableInPolyTime M input encRaw) (hj : ComputableInPolyTime j input encUnary)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a => readR (f a) (M a) (j a) (i a)) input encRat := by
  unfold readR
  exact coeff' (nVars' hf) hM (unitV' (nVars' hf) (unary_add' (wOff' hf hj) hi))

/-- The residual. -/
theorem resid_polytime : ComputableInPolyTime (fun p : (Input × ℕ) × RawPoly => resid p.1 p.2)
    (encPair encCore encRaw) encRaw := by
  unfold resid
  refine listAppend' (listAppend' (tgt' (fst _ _)) ?_) ?_
  · refine flatMapWithInput (unary_range' ((length_list encV).comp (blocks' (fst _ _)))) ?_
    refine flatMapWithInput (unary_range' (gsz' (by fun_prop) (by fun_prop))) ?_
    refine flatMapWithInput (unary_range' (gsz' (by fun_prop) (by fun_prop))) ?_
    refine mapWithInput (shift' (nV' (by fun_prop)) (addE' (nV' (by fun_prop))
      (listGetDWithInput (ms' (by fun_prop) (blk' (by fun_prop) (by fun_prop))) (by fun_prop) [])
      (listGetDWithInput (ms' (by fun_prop) (blk' (by fun_prop) (by fun_prop))) (by fun_prop) []))
      (prodOf' (by fun_prop) (blk' (by fun_prop) (by fun_prop)))) ?_
    refine (snd _ _).fst'.prod (rat_mul' (rat_neg' ?_) (snd _ _).snd')
    exact readQ' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  · refine flatMapWithInput (unary_range' ((length_list encRaw).comp (eqs' (fst _ _)))) ?_
    refine flatMapWithInput (unary_range' ((length_list encE).comp (mr' (by fun_prop)
      (by fun_prop)))) ?_
    refine mapWithInput (shift' (nV' (by fun_prop)) (listGetDWithInput (mr' (by fun_prop)
      (by fun_prop)) (by fun_prop) []) (eqP' (by fun_prop) (by fun_prop))) ?_
    refine (snd _ _).fst'.prod (rat_mul' (rat_neg' ?_) (snd _ _).snd')
    exact readR' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

@[fun_prop]
theorem resid' (hf : ComputableInPolyTime f input encCore)
    (hM : ComputableInPolyTime M input encRaw) :
    ComputableInPolyTime (fun a => resid (f a) (M a)) input encRaw :=
  resid_polytime.comp (g := fun a => (f a, M a)) (hf.prod hM)

@[fun_prop]
theorem pairSums' {n : α → ℕ} {l : α → List (List ℕ)} (hn : ComputableInPolyTime n input encUnary)
    (hl : ComputableInPolyTime l input (encList encE)) :
    ComputableInPolyTime (fun a => pairSums (n a) (l a)) input (encList encE) := by
  unfold pairSums
  exact flatMapWithInput hl (mapWithInput (by fun_prop)
    (addE' (by fun_prop) (by fun_prop) (by fun_prop)))

@[fun_prop]
theorem spread' {i j : α → ℕ} (hf : ComputableInPolyTime f input encCore)
    (hM : ComputableInPolyTime M input encRaw) (hi : ComputableInPolyTime i input encUnary)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a => spread (f a) (M a) (i a) (j a)) input encRat := by
  unfold spread
  have hms := ms' hf (const [])
  have he := addE' (nV' hf) (listGetDWithInput hms hi []) (listGetDWithInput hms hj [])
  have hc : ComputableInPolyTime (fun a => (pairSums (nV (f a)) (ms (f a) [])).count
      (addE (nV (f a)) ((ms (f a) []).getD (i a) []) ((ms (f a) []).getD (j a) []))) input
      encUnary := by
    simp only [List.count_eq_countP]
    exact countPWithInput (pairSums' (nV' hf) hms) (beq (snd _ _) (by fun_prop))
  exact rat_div' (coeff' (nV' hf) (resid' hf hM) he) (rat_natCast' (toBinary' hc))

@[fun_prop]
theorem gramRows' {k : α → ℕ} (hf : ComputableInPolyTime f input encCore)
    (hM : ComputableInPolyTime M input encRaw) (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a => gramRows (f a) (M a) (k a)) input (encList encPt) := by
  unfold gramRows
  refine mapWithInput (unary_range' (gsz' hf hk)) (mapWithInput (unary_range' (gsz' (by fun_prop)
    (by fun_prop))) ?_)
  exact rat_add' (readQ' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
    (ite_prop (decide_eq' (by fun_prop) (const 0)) (rat_add' (ite_prop (decide_eq' (by fun_prop)
      (by fun_prop)) (mu' (by fun_prop)) (const 0)) (spread' (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop))) (const 0))

@[fun_prop]
theorem multRaw' {j : α → ℕ} (hf : ComputableInPolyTime f input encCore)
    (hM : ComputableInPolyTime M input encRaw) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a => multRaw (f a) (M a) (j a)) input encRaw := by
  unfold multRaw
  exact mapWithInput (unary_range' ((length_list encE).comp (mr' hf hj)))
    ((listGetDWithInput (mr' (by fun_prop) (by fun_prop)) (snd _ _) []).prod
      (readR' (by fun_prop) (by fun_prop) (by fun_prop) (snd _ _)))

/-- Proof data, with cslib-frontier's encodings (the same as `SoS.Solver.encProofData`). -/
abbrev encProofDataM : ProofData ↪ List Bool :=
  encPair (encList (encPair encE (encPair (encList encE) (encList encPt)))) (encList encRaw)

/-- The output, with cslib-frontier's encodings. -/
theorem extract_polytimeM :
    ComputableInPolyTime (fun p : (Input × ℕ) × RawPoly => extract p.1 p.2)
      (encPair encCore encRaw) encProofDataM := by
  unfold extract
  refine (mapWithInput (unary_range' ((length_list encV).comp (blocks' (fst _ _)))) ?_).prod
    (mapWithInput (unary_range' ((length_list encRaw).comp (eqs' (fst _ _))))
      (multRaw' (by fun_prop) (by fun_prop) (by fun_prop)))
  exact (listToBinary' (idx' (by fun_prop) (blk' (by fun_prop) (by fun_prop)))).prod
    ((ms' (by fun_prop) (blk' (by fun_prop) (by fun_prop))).prod
      (gramRows' (by fun_prop) (by fun_prop) (by fun_prop)))

end ProverTime

/-- The reduced problem runs in polynomial time. -/
theorem reduced_polytime :
    ComputableInPolyTime reduced (encPair encInput encUnary) encProblem :=
  ProverTime.reduced_polytimeM.comp (g := id) (of_eq fun _ => rfl)

/-- The accuracy `η` of the solver on the reduced problem. -/
theorem eta_polytime : ComputableInPolyTime eta (encPair encInput encUnary) encRat :=
  ProverTime.eta_polytimeM.comp (g := id) (of_eq fun _ => rfl)

/-- The budget `L' = (|P'| + 4)³`, in unary. -/
theorem budgetR_polytime :
    ComputableInPolyTime budgetR (encPair encInput encUnary) encUnary := by
  have h := (encoding_length encProblem).comp reduced_polytime
  change ComputableInPolyTime (fun x => ((encProblem (reduced x)).length + 4) ^ 3) _ _
  exact (unary_pow 3).comp (unary_add' h (const 4))

/-- The output, from the input, the budget, and the pseudo-moments. -/
theorem extract_polytime :
    ComputableInPolyTime (fun p : (Input × ℕ) × RawPoly => extract p.1 p.2)
      (encPair (encPair encInput encUnary) encRawPoly) encProofData :=
  ProverTime.extract_polytimeM.comp (g := id) (of_eq fun _ => rfl)

/-- **The prover runs in polynomial time**, in the input and the budget. -/
theorem proverCore_polytime :
    ComputableInPolyTime proverCore (encPair encInput encUnary) encProverOutput := by
  have hin : ComputableInPolyTime (fun x : Input × ℕ => ((reduced x, eta x, eta x), budgetR x))
      (encPair encInput encUnary) (encPair encInput encUnary) :=
    (reduced_polytime.prod (eta_polytime.prod eta_polytime)).prod budgetR_polytime
  have hcore := core_polytime.comp hin
  rw [Function.comp_def] at hcore
  have h := optionMapWithInput hcore extract_polytime
  have e : proverCore = fun x =>
      (Core.core ((reduced x, eta x, eta x), budgetR x)).map (extract x) := by
    funext x
    rw [proverCore]
  rw [e]
  exact h

end SoS.Solver.Prover
