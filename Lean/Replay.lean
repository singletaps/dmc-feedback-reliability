import Lean.Replay

/-!
# Replay the local proofs

Run with `lake env lean --run Replay.lean RateChecks` after building the library.
This is a standalone verification program. It loads the project files once, creates
a kernel environment from external imports only and replays the local declarations.
It uses Lean's kernel and does not rebuild the dependencies.
-/

open Lean

/-- Walk the types and values of all replayed constants, including private proof terms.
No stored dependency summaries are used for this check. -/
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
      unless allowed.contains name do throw (IO.userError s!"unexpected dependency {name}")
      found := found.insert name
    for dep in ci.getUsedConstantsAsSet do
      unless seen.contains dep do todo := todo.push dep
  IO.println s!"Dependency closure  {seen.size} declarations, axioms {found.toList}"

def main (args : List String) : IO Unit := do
  let [arg] := args | throw (IO.userError "expected the library name")
  unless arg == "RateChecks" do throw (IO.userError "expected RateChecks")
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
      -- Recursive definitions have compiler-generated executable helpers.
      -- As in Lean.Replay, these have no role in checking proof terms.
      if ci.isPartial && !ci.isUnsafe && ci.name.getString! == "_unsafe_rec" then
        generated := generated + 1
        continue
      if ci.isUnsafe || ci.isPartial then
        throw (IO.userError s!"unexpected declaration {ci.name}")
      if let .axiomInfo _ := ci then throw (IO.userError s!"local postulate {ci.name}")
      if let some other := decls[ci.name]? then
        unless ci.type == other.type do throw (IO.userError s!"conflict {ci.name}")
      decls := decls.insert ci.name ci
  if decls.isEmpty then throw (IO.userError "empty library")
  for folder in ["RateChecks"] do
    for entry in ← System.FilePath.readDir folder do
      if entry.path.extension == some "lean" then
        let some stem := entry.path.fileStem | throw (IO.userError "no module name")
        let name := (folder.replace "/" ".").toName ++ stem.toName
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
  IO.println s!"Excluded {generated} compiler-generated recursion helpers"
  auditDependencies checked (decls.toList.toArray.map Prod.fst)
  IO.println s!"PASS  {mods.size} modules, {decls.size} declarations, {count} theorem entries"
