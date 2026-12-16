import Lean.Replay

/-!
# Full Kernel Replay for `FeedbackDMC` (including `RateChecks` base if passed)

Run with:
  `lake env lean -j1 -DwarningAsError=true --run ReplayFeedbackDMC.lean FeedbackDMC`
after building the library (`lake --wfail build`).

Loads every `.olean` / `.olean.server` / `.olean.private` in `FeedbackDMC` (and recursively checks
every `.lean` file under `FeedbackDMC/` is imported), creates a fresh kernel environment containing
ONLY external imports (Mathlib + RateChecks), replays EVERY local declaration in the Lean 4 kernel,
and walks the complete transitive dependency closure (including private proof terms) to verify
exclusively `[propext, Classical.choice, Quot.sound]`.
-/

open Lean

def auditDependencies (env : Kernel.Environment) (roots : Array Name) : IO Unit := do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut todo := roots
  let mut seen : Std.HashSet Name := {}
  let mut found : NameSet := {}
  while let some name := todo.back? do
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some ci := env.find? name | throw (IO.userError s!"missing dependency {name}")
    if let .axiomInfo _ := ci then
      unless allowed.contains name do throw (IO.userError s!"unexpected axiom dependency {name}")
      found := found.insert name
    for dep in ci.getUsedConstantsAsSet do
      unless seen.contains dep do todo := todo.push dep
  IO.println s!"Dependency closure: {seen.size} declarations, axioms: {found.toList}"

partial def collectLeanModules (dir : System.FilePath) (prefixName : Name) : IO (Array Name) := do
  let mut acc : Array Name := #[]
  for entry in ← dir.readDir do
    let p := entry.path
    if ← p.isDir then
      let sub ← collectLeanModules p (prefixName ++ entry.fileName.toName)
      acc := acc ++ sub
    else if p.extension == some "lean" then
      let some stem := p.fileStem | throw (IO.userError s!"no module name for {p}")
      acc := acc.push (prefixName ++ stem.toName)
  return acc

def main (args : List String) : IO Unit := do
  let [arg] := args | throw (IO.userError "expected library root name (FeedbackDMC or RateChecks)")
  unless arg == "FeedbackDMC" || arg == "RateChecks" do
    throw (IO.userError s!"unexpected library name {arg}")
  let root := arg.toName
  let projects := #[root]
  initSearchPath (← findSysroot)
  let mut mods := #[root]
  let mut deps : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut generated := 0
  let mut index := 0
  while index < mods.size do
    let mod := mods[index]!
    index := index + 1
    let file ← findOLean mod
    let mut files := #[file]
    for level in [OLeanLevel.server, OLeanLevel.private] do
      let extra := level.adjustFileName file
      if ← extra.pathExists then files := files.push extra
    let parts ← readModuleDataParts files
    let some (data, _) := parts.back? | throw (IO.userError s!"missing module {mod}")
    let some (header, _) := parts[0]? | throw (IO.userError s!"missing header {mod}")
    for imp in header.imports do
      if projects.any (·.isPrefixOf imp.module) then
        unless mods.contains imp.module do mods := mods.push imp.module
      else
        unless deps.any (·.module == imp.module) do
          deps := deps.push { module := imp.module }
    IO.println s!"{mod}   {data.constants.size} entries"
    for ci in data.constants do
      let s := ci.name.getString!
      let isCompilerHelper :=
        (ci.isPartial && !ci.isUnsafe && s == "_unsafe_rec") ||
        (s == "_impl" && ci.name.getPrefix.getString! == "ctorIdx")
      if isCompilerHelper then
        generated := generated + 1
        continue
      if ci.isUnsafe || ci.isPartial then
        throw (IO.userError s!"unexpected unsafe/partial declaration {ci.name}")
      if let .axiomInfo _ := ci then
        throw (IO.userError s!"local postulate {ci.name}")
      if let some other := decls[ci.name]? then
        unless ci.type == other.type do throw (IO.userError s!"conflict {ci.name}")
      decls := decls.insert ci.name ci
  if decls.isEmpty then throw (IO.userError "empty library")
  let onDisk ← collectLeanModules arg root
  for name in onDisk do
    unless mods.contains name do throw (IO.userError s!"unimported module {name}")
  let base ← importModules deps {} 0
  for mod in mods do
    if (base.getModuleIdx? mod).isSome then throw (IO.userError s!"preloaded module {mod}")
  let checked ← base.toKernelEnv.replay decls
  let mut count := 0
  for (name, ci) in decls do
    let some actual := checked.find? name | throw (IO.userError s!"missing {name}")
    unless ci.type == actual.type do throw (IO.userError s!"type mismatch {name}")
    if let .thmInfo _ := ci then count := count + 1
  IO.println s!"Excluded {generated} compiler-generated helpers (_unsafe_rec or ctorIdx._impl)"
  auditDependencies checked (decls.toList.toArray.map Prod.fst)
  IO.println s!"PASS  {mods.size} modules, {decls.size} declarations, {count} theorem entries"
