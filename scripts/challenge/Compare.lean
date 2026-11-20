import Lean

/-!
# Comparing a challenge with the library, without building or exporting

Run as `lake env lean --run scripts/challenge/Compare.lean <challenge module> <solution module>
<comparator.json>` from the package that builds both. It loads the two modules' `.olean` files
into separate environments and checks what `lake comparator` checks of the statements: each
theorem of `comparator.json` has the same type in both, and every constant these types use,
recursively through types and values, is the same constant in both (up to metadata, which the
exporter drops). Unlike the comparator, it reports every mismatch, with the first differing
subterm, and it does not check the proofs or their axioms. It is a fast diagnostic for
regenerating a challenge; `lake comparator` is the check.
-/

open Lean

partial def stripMData (e : Expr) : Expr :=
  e.replace fun
    | .mdata _ b => some (stripMData b)
    | _ => none

def normalize : ConstantInfo → ConstantInfo
  | .axiomInfo v => .axiomInfo { v with type := stripMData v.type }
  | .defnInfo v => .defnInfo { v with type := stripMData v.type, value := stripMData v.value }
  | .thmInfo v => .thmInfo { v with type := stripMData v.type, value := stripMData v.value }
  | .opaqueInfo v => .opaqueInfo { v with type := stripMData v.type, value := stripMData v.value }
  | .quotInfo v => .quotInfo { v with type := stripMData v.type }
  | .inductInfo v => .inductInfo { v with type := stripMData v.type }
  | .ctorInfo v => .ctorInfo { v with type := stripMData v.type }
  | .recInfo v => .recInfo { v with
      type := stripMData v.type
      rules := v.rules.map fun r => { r with rhs := stripMData r.rhs } }

/-- The constants a constant refers to, as the comparator follows them. -/
def usedConsts (info : ConstantInfo) : Array Name := Id.run do
  let mut out := info.type.getUsedConstants.push info.name
  if let some v := info.value? (allowOpaque := true) then out := out ++ v.getUsedConstants
  match info with
  | .inductInfo i => out := out ++ i.ctors.toArray ++ i.all.toArray
  | .ctorInfo i => out := out.push i.induct
  | .recInfo i => for r in i.rules do out := out.push r.ctor ++ r.rhs.getUsedConstants
  | _ => pure ()
  return out

/-- The first pair of subterms where `a` and `b` differ. -/
partial def firstDiff (a b : Expr) : Expr × Expr :=
  if a == b then (a, b) else
  match a, b with
  | .app f x, .app g y => if f == g then firstDiff x y else if x == y then firstDiff f g else (a, b)
  | .lam _ t x _, .lam _ s y _ | .forallE _ t x _, .forallE _ s y _ =>
    if t == s then firstDiff x y else firstDiff t s
  | .letE _ t v x _, .letE _ s w y _ =>
    if t != s then firstDiff t s else if v != w then firstDiff v w else firstDiff x y
  | .proj _ _ x, .proj _ _ y => firstDiff x y
  | _, _ => (a, b)

def short (e : Expr) : String :=
  let s := toString e
  if s.length > 400 then (s.take 400).toString ++ " …" else s

/-- The modules that `m` imports, transitively, including `m`. -/
partial def importClosure (env : Environment) (m : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut work := #[m]
  while !work.isEmpty do
    let m := work.back!
    work := work.pop
    if seen.contains m then continue
    seen := seen.insert m
    if let some idx := env.getModuleIdx? m then
      for imp in env.header.moduleData[idx.toNat]!.imports do
        work := work.push imp.module
  return seen

def moduleOf (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).map (env.header.moduleNames[·.toNat]!)

/-- When the challenge's subterm is headed by a constant that the library file of `n` does not
import, the instance to erase in that file's block. -/
def hint (challenge solution : Environment) (n : Name) (x : Expr) : String :=
  match x.getAppFn.constName?, moduleOf solution n with
  | some f, some m =>
    match moduleOf challenge f with
    | some fm =>
      -- Only for a constant of both, such as a Mathlib instance.
      if !solution.contains f || (importClosure solution m).contains fm then "" else
        s!"\n      hint: `{m}` does not import `{fm}`, which declares `{f}`: add \
          \"{m}\": [\"{f}\"] to `erased_instances` in scripts/challenge/generate.py"
    | none => ""
  | _, _ => ""

def describe (c s : ConstantInfo) (hintFor : Expr → String := fun _ => "") : String := Id.run do
  if c.levelParams != s.levelParams then
    return s!"universe parameters {c.levelParams} vs {s.levelParams}"
  if c.type != s.type then
    let (x, y) := firstDiff c.type s.type
    return s!"types differ at\n      challenge: {short x}\n      library:   {short y}{hintFor x}"
  match c.value? (allowOpaque := true), s.value? (allowOpaque := true) with
  | some v, some w =>
    if v != w then
      let (x, y) := firstDiff v w
      return s!"values differ at\n      challenge: {short x}\n      library:   {short y}{hintFor x}"
  | _, _ => pure ()
  match c, s with
  | .defnInfo d, .defnInfo e =>
    if d.hints != e.hints then
      let h : ReducibilityHints → String
        | .opaque => "opaque" | .abbrev => "abbrev" | .regular n => s!"regular {n}"
      return s!"reducibility hints {h d.hints} vs {h e.hints}"
    if d.safety != e.safety then return "safety differs"
  | _, _ => pure ()
  return "the constants differ (kind or other fields)"

unsafe def main (args : List String) : IO UInt32 := do
  let [challengeMod, solutionMod, configFile] := args
    | throw <| IO.userError "usage: Compare.lean <challenge> <solution> <comparator.json>"
  initSearchPath (← findSysroot)
  let cfg ← IO.ofExcept <| Json.parse (← IO.FS.readFile configFile)
  let theorems ← IO.ofExcept <| cfg.getObjValAs? (Array String) "theorem_names"
  let theorems := theorems.map String.toName
  let challenge ← importModules #[{ module := challengeMod.toName }] {}
  let solution ← importModules #[{ module := solutionMod.toName }] {}
  let mut work : Array Name := #[]
  let mut failures : Array String := #[]
  for t in theorems do
    match challenge.find? t, solution.find? t with
    | some (.thmInfo c), some (.thmInfo s) =>
      let c := normalize (.thmInfo c)
      let s := normalize (.thmInfo s)
      if c.levelParams != s.levelParams || c.type != s.type then
        failures := failures.push s!"statement of {t}: {describe c s}"
      work := work ++ c.type.getUsedConstants
    | none, _ => failures := failures.push s!"{t}: not in the challenge"
    | _, none => failures := failures.push s!"{t}: not in the library"
    | _, _ => failures := failures.push s!"{t}: not a theorem in both"
  let mut checked : NameSet := theorems.foldl (·.insert ·) {}
  let mut count := 0
  while !work.isEmpty do
    let n := work.back!
    work := work.pop
    if checked.contains n then continue
    checked := checked.insert n
    count := count + 1
    match challenge.find? n, solution.find? n with
    | some c, some s =>
      let c := normalize c
      let s := normalize s
      if c == s then
        for d in usedConsts s do
          unless checked.contains d do work := work.push d
      else
        failures := failures.push s!"{n}: {describe c s (hint challenge solution n)}"
    | none, _ => failures := failures.push s!"{n}: used by the statements, not in the challenge"
    | _, none => failures := failures.push s!"{n}: used by the statements, not in the library"
  if failures.isEmpty then
    IO.println s!"OK: {theorems.size} statements and the {count} constants they use agree"
    return 0
  else
    IO.println s!"{failures.size} mismatches ({theorems.size} statements, {count} constants):"
    for f in failures do IO.println s!"  {f}"
    return 1
