import Lean

/-!
# Constants that the library and a dependency both declare

Run as `lake env lean --run scripts/clashes/Clashes.lean <lib dir>:<root module> … -- <dep dir> …`
(`scripts/clashes/check.sh` passes the directories). It reads `.olean` files only, without
importing them: the modules of the library are the import closure of each root module, within
its library directory, and the modules of the dependencies are every `.olean` under the given
directories. It prints each constant that a library module and a dependency module both
declare, since a project importing both fails with "environment already contains", and exits
with status `1` if there is one. Names that Lean generates on demand (congruence and equation
lemmas) and private names are skipped. Unreadable `.olean` files, such as outputs of an older
toolchain, are skipped. Only built dependency modules are seen.
-/

open Lean System

/-- Whether Lean generates `n` on demand, so that several modules may hold it. -/
def isGenerated (n : Name) : Bool :=
  match n with
  | .str _ s => s == "congr_simp" || s == "eq_def" || s == "eq_unfold" ||
      (s.startsWith "eq_" && (s.drop 3).all Char.isDigit && s.length > 3)
  | _ => false

def readNames? (f : FilePath) : IO (Option (Array Name × Array Name)) := do
  try
    let (md, _) ← readModuleData f
    return some (md.imports.map (·.module), md.constNames)
  catch _ =>
    return none

/-- The modules under `dir` that `root` imports, transitively, and their constants. -/
partial def closure (dir : FilePath) (root : Name) : IO (Std.HashMap Name Name) := do
  let rec go (todo : List Name) (seen : NameSet) (acc : Std.HashMap Name Name) :
      IO (Std.HashMap Name Name) := do
    match todo with
    | [] => return acc
    | m :: rest =>
      if seen.contains m || m.getRoot != root.getRoot then go rest seen acc else
      let some (imps, names) ← readNames? (modToFilePath dir m "olean")
        | throw <| IO.userError s!"cannot read the built module {m} in {dir}; build it first"
      let acc := names.foldl (fun a n => a.insert n m) acc
      go (imps.toList ++ rest) (seen.insert m) acc
  go [root] {} {}

partial def oleans (dir : FilePath) : IO (Array FilePath) := do
  let mut out := #[]
  for e in ← dir.readDir do
    if ← e.path.isDir then
      out := out ++ (← oleans e.path)
    else if e.path.extension == some "olean" then
      out := out.push e.path
  return out

def main (args : List String) : IO UInt32 := do
  let (libs, deps) := args.span (· != "--")
  let mut ours : Std.HashMap Name Name := {}
  for l in libs do
    let some (dir, root) := (match l.splitOn ":" with
      | [d, r] => some (d, r.toName)
      | _ => none)
      | throw <| IO.userError s!"expected <lib dir>:<root module>, got {l}"
    for (n, m) in ← closure dir root do
      ours := ours.insert n m
  let mut hits : Array String := #[]
  for d in deps.drop 1 do
    if !(← FilePath.isDir d) then continue
    for f in ← oleans d do
      let some (_, names) ← readNames? f | continue
      for n in names do
        if n.isInternalDetail || isGenerated n then continue
        if let some m := ours[n]? then
          hits := hits.push s!"{n}: {m} and {f}"
  for h in hits.qsort (· < ·) do
    IO.println h
  if hits.isEmpty then
    IO.println s!"no clashes: {ours.size} constants of the library"
    return 0
  IO.eprintln s!"{hits.size} constants of the library are also declared by a dependency"
  return 1
