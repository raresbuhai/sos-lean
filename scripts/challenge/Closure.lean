import Lean

/-!
# The definitions behind a list of theorem statements

Run as `lake env lean --run scripts/challenge/Closure.lean <module> <names> <out.json>
[--allow <module>]... [--namespaces <file>] [--footprint-with-theorems]` from the package that
builds `<module>`. It imports `<module>`, resolves each name in the file `<names>` (one per
line), and writes to `<out.json>`:

* `cited`: for each name, whether it exists, its kind, module, and declaration range;
* `closure`: every project constant that the statements use, recursively through the types and
  values of the project definitions they use, with kind, module, and range;
* `targets`: the project theorems in the closure that become theorem targets of the comparator,
  which compares their statements but not their proofs: the named theorems that definitions use,
  and the auxiliary proofs (`foo._proof_1`) whose terms reach a private constant other than
  through targets. The closure follows only their statements;
* `origins`: the declarations that first created an auxiliary proof or matcher the closure uses,
  when the user of the auxiliary constant is another declaration (Lean caches these per file);
* `allowedUsed`: the constants of the `--allow` modules, beyond Lean and Mathlib, that the
  statements rest on through types and the values of definitions;
* `external`: constants from modules that are neither trusted nor part of the project;
* `trustedNamespaces`: the names in `<file>` that are namespaces of trusted constants;
* `imports`: a minimal set of trusted modules whose imports cover the trusted modules that the
  files of the copied declarations import (with `--footprint-with-theorems`, also the files of the
  statements), together with the `--allow` modules.

A module is trusted when it belongs to Lean, Std, Mathlib, or Mathlib's dependencies, or when one of
the `--allow` modules imports it (transitively); it belongs to the project when its name starts
with `SumOfSquares`, `SumOfSquaresSolver`, or `TauCeti`.
-/

open Lean

/-- The roots of the modules a reader of a challenge trusts. -/
def trustedRoots : List Name :=
  [`Init, `Lean, `Std, `Lake, `Mathlib, `Batteries, `Aesop, `Qq, `Plausible, `ProofWidgets,
   `ImportGraph, `LeanSearchClient]

/-- The roots of the project's modules. -/
def projectRoots : List Name := [`SumOfSquares, `SumOfSquaresSolver, `TauCeti]

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

/-- The constants a constant refers to, as the comparator follows them. -/
def usedConsts (info : ConstantInfo) : Array Name := Id.run do
  let mut out := info.type.getUsedConstants
  if let some v := info.value? (allowOpaque := true) then out := out ++ v.getUsedConstants
  match info with
  | .inductInfo i => out := out ++ i.ctors.toArray ++ i.all.toArray
  | .ctorInfo i => out := out.push i.induct
  | .recInfo i => for r in i.rules do out := out.push r.ctor ++ r.rhs.getUsedConstants
  | _ => pure ()
  return out

/-- The names of the leading `∀` binders of a type. -/
def binderNames : Expr → Array String
  | .forallE n _ b _ => #[n.toString] ++ binderNames b
  | .mdata _ e => binderNames e
  | _ => #[]

/-- Whether `n` is an auxiliary constant that Lean names after a declaration, and if so that
declaration: those it creates while elaborating it (`foo._proof_1`, `foo.match_1`, `foo._f`, the
syntax `foo._auto_1` of a default tactic argument, ...), and the equation lemmas `foo.eq_1`,
`foo.eq_def`, which it creates when a copied proof unfolds `foo`. -/
def auxParent? (n : Name) : Option Name :=
  match n with
  | .str p s =>
    if s.startsWith "_proof_" || s.startsWith "match_" || s == "_f" || s.startsWith "_sunfold"
        || s.startsWith "_unary" || s.startsWith "_mutual" || s.startsWith "proof_"
        || s.startsWith "_auto_" || s == "eq_def"
        || (s.startsWith "eq_" && s.length > 3 && (s.drop 3).all Char.isDigit) then
      some p
    else none
  | _ => none

def rangeJson (r? : Option DeclarationRanges) : Json :=
  match r? with
  | some r => Json.mkObj [("line", r.range.pos.line), ("col", r.range.pos.column),
      ("endLine", r.range.endPos.line), ("endCol", r.range.endPos.column),
      ("selLine", r.selectionRange.pos.line), ("selCol", r.selectionRange.pos.column),
      ("selEndCol", r.selectionRange.endPos.column)]
  | none => Json.null

/-- Whether the project theorem `t` becomes a theorem target (see `main`). Theorems do not
refer to themselves, so the recursion terminates. -/
partial def targetOf (env : Environment) (isProject : Name → Bool) (cited : Array Name)
    (memo : IO.Ref (NameMap Bool)) (t : Name) : IO Bool := do
  let some (.thmInfo v) := env.find? t | return false
  -- A named theorem that a definition uses: stated once, before that definition.
  if cited.contains t then return true
  if (auxParent? t).isNone then return true
  if let some b := (← memo.get).find? t then return b
  -- Search the value through project constants, without entering theorems: a target is cut, and
  -- the value of a theorem that is not a target reaches no private constant.
  let mut seen : NameSet := {}
  let mut work := v.value.getUsedConstants
  let mut found := false
  while !work.isEmpty && !found do
    let c := work.back!
    work := work.pop
    if seen.contains c || !isProject c then continue
    seen := seen.insert c
    if isPrivateName c then
      found := true
    else if let some info := env.find? c then
      match info with
      | .thmInfo _ => discard <| targetOf env isProject cited memo c
      | _ => work := work ++ usedConsts info
  memo.modify (·.insert t found)
  return found

/-- The modules that `roots` import, transitively, including `roots`. -/
partial def importClosure (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut work := roots
  while !work.isEmpty do
    let m := work.back!
    work := work.pop
    if seen.contains m then continue
    seen := seen.insert m
    if let some idx := env.getModuleIdx? m then
      for imp in env.header.moduleData[idx.toNat]!.imports do
        work := work.push imp.module
  return seen

unsafe def main (args : List String) : IO Unit := do
  let modName :: namesFile :: outFile :: rest := args
    | throw <| IO.userError "usage: Closure.lean <module> <names> <out.json> [--allow <module>]..."
  let rec allowed : List String → List Name
    | "--allow" :: m :: rest => m.toName :: allowed rest
    | _ :: rest => allowed rest
    | [] => []
  let rec withTheorems : List String → Bool
    | "--footprint-with-theorems" :: _ => true
    | _ :: rest => withTheorems rest
    | [] => false
  let rec nsFile? : List String → Option String
    | "--namespaces" :: f :: _ => some f
    | _ :: rest => nsFile? rest
    | [] => none
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := modName.toName }] {} (loadExts := true)
  let allowedMods := importClosure env (allowed rest).toArray
  let modOf (c : Name) : Option Name :=
    (env.getModuleIdxFor? c).map (env.header.moduleNames[·.toNat]!)
  let classify (c : Name) : String :=
    match modOf c with
    | none => "trusted"
    | some m =>
      if trustedRoots.any (·.isPrefixOf m) || allowedMods.contains m then "trusted"
      else if projectRoots.any (·.isPrefixOf m) then "project"
      else "external"
  let names := (← IO.FS.lines namesFile).filter (·.trimAscii.toString ≠ "")
    |>.map (·.trimAscii.toString.toName)
  -- The project theorems that become theorem targets of the comparator, which compares their
  -- statements but not their proofs: the named ones (a challenge states them, rather than copying
  -- their proofs and everything those use), and the auxiliary proofs whose terms reach a private
  -- constant other than through targets (a challenge cannot declare a private constant of another
  -- module).
  let memo ← IO.mkRef ({} : NameMap Bool)
  let isTarget (c : Name) : IO Bool :=
    targetOf env (classify · == "project") names memo c
  -- Breadth-first through the project constants; only the statements of targets.
  let mut seen : NameSet := {}
  let mut work : Array Name := #[]
  for n in names do
    if let some info := env.find? n then
      work := work ++ info.type.getUsedConstants
  let mut closure : Array Name := #[]
  let mut external : Array Name := #[]
  let mut targets : Array Name := #[]
  while !work.isEmpty do
    let c := work.back!
    work := work.pop
    if seen.contains c then continue
    seen := seen.insert c
    match classify c with
    | "project" =>
      closure := closure.push c
      if let some info := env.find? c then
        if ← isTarget c then
          targets := targets.push c
          work := work ++ info.type.getUsedConstants
        else
          for d in usedConsts info do
            unless seen.contains d do work := work.push d
    | "external" => external := external.push c
    | _ => pure ()
  -- The constants of the `--allow` modules (beyond Mathlib and Lean) that the statements rest on,
  -- through types and the values of definitions: what a reader accepts from those modules.
  let isAllowedOnly (c : Name) : Bool := match modOf c with
    | some m => allowedMods.contains m && !trustedRoots.any (·.isPrefixOf m)
    | none => false
  let mut allowedUsed : Array Name := #[]
  let mut aSeen : NameSet := {}
  let mut aWork : Array Name := closure.foldl (init := #[]) fun acc c =>
    match env.find? c with
    | some (.thmInfo v) => acc ++ v.type.getUsedConstants
    | some info => acc ++ usedConsts info
    | none => acc
  while !aWork.isEmpty do
    let c := aWork.back!
    aWork := aWork.pop
    if aSeen.contains c || !isAllowedOnly c then continue
    aSeen := aSeen.insert c
    if let some info := env.find? c then
      match info with
      | .thmInfo v => aWork := aWork ++ v.type.getUsedConstants
      | _ =>
        if !c.isInternalDetail && (auxParent? c).isNone then allowedUsed := allowedUsed.push c
        aWork := aWork ++ usedConsts info
  let inClosure := closure.foldl (·.insert ·) ({} : NameSet)
  -- Auxiliary constants whose parent is not in the closure: its parent created it first. A named
  -- statement creates its own (the syntax of a default tactic argument, `foo._auto_1`).
  let mut origins : Array Name := #[]
  for c in closure do
    if let some p := auxParent? c then
      unless inClosure.contains p || origins.contains p || names.contains p do
        origins := origins.push p
  let modIdx (c : Name) : Nat := (env.getModuleIdxFor? c).map (·.toNat) |>.getD 0
  let sortByModule (cs : Array Name) := cs.qsort fun a b =>
    modIdx a < modIdx b || (modIdx a == modIdx b && Name.lt a b)
  -- The candidate namespaces that trusted modules declare.
  let mut trustedNamespaces : Array Name := #[]
  if let some f := nsFile? rest then
    let candidates := (← IO.FS.lines f).filter (·.trimAscii.toString ≠ "")
      |>.map (·.trimAscii.toString.toName)
    let wanted := candidates.foldl (·.insert ·) ({} : NameSet)
    -- A namespace of the trusted modules is a proper prefix of one of their constants.
    let mut found : NameSet := {}
    for (c, _) in env.constants.map₁.toArray do
      if classify c == "trusted" then
        let mut p := c.getPrefix
        while !p.isAnonymous do
          if wanted.contains p then found := found.insert p
          p := p.getPrefix
    trustedNamespaces := candidates.filter found.contains
  -- The trusted modules to import: a minimal set covering the trusted modules that the files of
  -- the copied declarations (and, with `--footprint-with-theorems`, of the statements) import.
  let mut footprint : Array Name := (closure ++ origins).filterMap modOf
  if withTheorems rest then
    footprint := footprint ++ names.filterMap modOf
  let allowedArr := (allowed rest).toArray
  let used := importClosure env (footprint ++ allowedArr)
  let trustedUsed := used.toList.toArray.filter fun m =>
    trustedRoots.any (·.isPrefixOf m) || allowedMods.contains m
  let mut imported : NameSet := {}
  for m in trustedUsed do
    if let some idx := env.getModuleIdx? m then
      for imp in env.header.moduleData[idx.toNat]!.imports do
        imported := imported.insert imp.module
  let imports := (trustedUsed.filter (!imported.contains ·)).qsort Name.lt
  let ctx : Core.Context := { fileName := "<closure>", fileMap := default }
  let (out, _) ← (do
    let constJson (c : Name) : CoreM Json := do
      let info? := env.find? c
      return Json.mkObj [("name", toJson c),
        ("kind", info?.map kindOf |>.getD "missing"),
        ("module", toJson (modOf c)), ("private", isPrivateName c),
        ("auxParent", toJson (auxParent? c)),
        ("range", rangeJson (← findDeclarationRanges? c))]
    let cited ← names.mapM fun n => do
      let some info := env.find? n | return Json.mkObj [("name", toJson n), ("found", false)]
      let j ← constJson n
      -- The names of the statement's binders: the `variable`s that Lean included in it, which a
      -- binder found only by instance resolution (`{mΩ : MeasurableSpace Ω}`) is among.
      return (j.setObjVal! "found" true).setObjVal! "binders" (toJson (binderNames info.type))
    return Json.mkObj [
      ("modules", toJson (env.header.moduleNames.filter fun m => classify' m == "project")),
      ("cited", Json.arr cited),
      ("closure", Json.arr (← (sortByModule closure).mapM constJson)),
      ("origins", Json.arr (← (sortByModule origins).mapM constJson)),
      ("external", Json.arr (← (sortByModule external).mapM constJson)),
      ("targets", Json.arr (← (sortByModule targets).mapM constJson)),
      ("allowedUsed", toJson ((sortByModule allowedUsed).map fun c =>
        Json.mkObj [("name", toJson c), ("kind", (env.find? c).map kindOf |>.getD ""),
          ("module", toJson (modOf c))])),
      ("trustedNamespaces", toJson trustedNamespaces),
      ("imports", toJson imports)]
    : CoreM Json).toIO ctx { env }
  IO.FS.writeFile outFile out.pretty
where
  classify' (m : Name) : String :=
    if trustedRoots.any (·.isPrefixOf m) then "trusted"
    else if projectRoots.any (·.isPrefixOf m) then "project" else "external"
