import Lean.Replay

/-!
# Local dependency edges of the review snapshot

Use from Lean/ with `lake env lean -j1 -DwarningAsError=true --run ../review/Trace.lean`.
This exports a graph for navigation. The kernel replay in verify_all.sh is separate.
The three-part olean loading pattern is adapted from ReplayFeedbackDMC.lean.
-/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let roots := #[`FeedbackDMC, `RateChecks]
  let mut mods := roots
  let mut ciMap : Std.HashMap Name (Name × ConstantInfo) := {}
  let mut i := 0
  while i < mods.size do
    let mod := mods[i]!
    i := i + 1
    let file ← findOLean mod
    let mut files := #[file]
    for level in [OLeanLevel.server, OLeanLevel.private] do
      let extra := level.adjustFileName file
      if ← extra.pathExists then files := files.push extra
    let parts ← readModuleDataParts files
    let some (header, _) := parts[0]? | throw (IO.userError s!"no header {mod}")
    let some (data, _) := parts.back? | throw (IO.userError s!"no data {mod}")
    for imp in header.imports do
      if roots.any (·.isPrefixOf imp.module) && !mods.contains imp.module then
        mods := mods.push imp.module
    for ci in data.constants do ciMap := ciMap.insert ci.name (mod,ci)
  for (name, (mod, ci)) in ciMap do
    let kind := if ci.isTheorem then "thm" else "other"
    let typeDeps := ci.type.getUsedConstantsAsSet.toList.filter (ciMap.contains ·)
    let allDeps := ci.getUsedConstantsAsSet.toList.filter (ciMap.contains ·)
    let names := fun l : List Name => String.intercalate " " (l.map Name.toString)
    IO.println s!"{mod}\t{kind}\t{name}\t{names typeDeps}\t{names allDeps}"
