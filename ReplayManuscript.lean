import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts

/-!
# Kernel replay of the compiled project

After building, use `lake env lean --run ReplayManuscript.lean`.
The starting environment contains only the external dependencies. Read
the modules reachable from Paper in dependency order, including private
data, and submit their constants back to Lean's own kernel using the
replay API used by leanchecker. This is a second kernel pass, not an
independent implementation of the kernel.

The only allowed replay exclusions are generated partial _unsafe_rec
auxiliaries of existing definitions. The script rejects references to them
from any other declaration. When an equation theorem occurs more than once,
Lean checks it by name and type. We additionally replay every later proof
under a fresh name, without retaining these extra names in the environment.
Local axiom declarations are rejected. Run VerifyManuscript.lean for the
transitive axiom check.
-/
set_option autoImplicit false
open Lean

private def localModule (m : Name) : Bool :=
  [`Paper, `SSE, `SSEID, `Binding, `Solutions, `Definitions].any (·.isPrefixOf m)

private structure Graph where
  seen : NameSet := {}
  external : Array Import := #[]
  order : Array (Name × ModuleData) := #[]
  deriving Inhabited

private partial def visit (n : Name) (g : Graph) : IO Graph := do
  if g.seen.contains n then return g
  let mut g := { g with seen := g.seen.insert n }
  if !localModule n then
    return { g with external := g.external.push {module := n} }
  let f ← findOLean n
  let mut files := #[f]
  for level in [OLeanLevel.server, .private] do
    let path := level.adjustFileName f
    if ← path.pathExists then files := files.push path
  let parts ← readModuleDataParts files
  let some (dat, _) := parts.back? | throw <| IO.userError s!"No module data for {n}"
  for dep in dat.imports do g ← visit dep.module g
  return {g with order := g.order.push (n,dat)}

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let g ← visit `Paper {}
  IO.println s!"Reading {g.external.size} external roots for {g.order.size} project modules."
  let mut env ← importModules g.external {}
  for m in env.header.moduleNames do
    if localModule m then throw <| IO.userError s!"Unexpected project import {m}"
  let mut total := 0
  let mut theorems := 0
  let mut skipped := 0
  let mut repeated := 0
  let mut shared := 0
  let mut localNames : NameSet := {}
  let mut omitted : NameSet := {}
  for (_,dat) in g.order do
    for ci in dat.constants do
      if ci.isUnsafe || ci.isPartial then
        unless ci.isPartial && ci.name.getString! == "_unsafe_rec" do
          throw <| IO.userError s!"Unexpected replay exclusion {ci.name}"
        omitted := omitted.insert ci.name
        skipped := skipped + 1
  let mut index := 0
  for (m,dat) in g.order do
    let mut names : Std.HashMap Name ConstantInfo := {}
    let mut again : Array TheoremVal := #[]
    for ci in dat.constants do
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"Local axiom in {m}: {ci.name}"
      unless omitted.contains ci.name do
        for dep in ci.getUsedConstantsAsSet do
          if omitted.contains dep then
            throw <| IO.userError s!"Excluded dependency {dep} in {ci.name}"
      if names.contains ci.name then
        throw <| IO.userError s!"Duplicate declaration within {m}: {ci.name}"
      if (env.toKernelEnv.find? ci.name).isSome then
        let .thmInfo t := ci | throw <| IO.userError s!"Repeated non-theorem {ci.name}"
        if !localNames.contains ci.name then
          shared := shared + 1
          IO.println s!"Also present among dependencies: {ci.name} in {m}"
        again := again.push t
      localNames := localNames.insert ci.name
      total := total + 1
      names := names.insert ci.name ci
    try
      env ← env.replay names
      for t in again do
        repeated := repeated + 1
        let alias := Name.num `ManuscriptReplay.extra repeated
        if (env.toKernelEnv.find? alias).isSome then
          throw <| IO.userError s!"Expected fresh name {alias}"
        let renamed : TheoremVal := {t with name := alias, all := [alias]}
        let extra : Std.HashMap Name ConstantInfo := ({} : Std.HashMap Name ConstantInfo).insert
          alias (.thmInfo renamed)
        let tested ← env.replay extra
        let some (.thmInfo checked) := tested.toKernelEnv.find? alias |
          throw <| IO.userError s!"Missing replay of {t.name}"
        unless checked.type == t.type && checked.value == t.value do
          throw <| IO.userError s!"Changed replay of {t.name}"
    catch ex =>
      throw <| IO.userError s!"Failed at {m}: {ex}"
    for ci in dat.constants do
      if let .thmInfo t := ci then
        let some (.thmInfo u) := env.toKernelEnv.find? t.name |
          throw <| IO.userError s!"Missing theorem {t.name}"
        unless t.type == u.type && t.levelParams == u.levelParams do
          throw <| IO.userError s!"Type changed for {t.name}"
        theorems := theorems + 1
    index := index + 1
    if index % 100 == 0 || m == `Solutions.Sol_WilliamsSSE_direct then
      IO.println s!"{index}/{g.order.size} through {m} ({theorems} theorem constants)"
      (← IO.getStdout).flush
  for n in omitted do
    let some (.defnInfo _) := env.toKernelEnv.find? n.getPrefix |
      throw <| IO.userError s!"Missing checked parent of {n}"
  IO.println s!"Replayed {repeated} repeated theorem proofs under fresh names."
  IO.println s!"Repeated within the project: {repeated - shared}. Also present among dependencies: {shared}."
  IO.println s!"Only partial _unsafe_rec helpers excluded, no incoming references from checked declarations."
  if theorems == 0 then throw <| IO.userError "No theorem constants found."
  IO.println s!"Kernel replay complete. Modules {index}, constants {total}, theorem constants {theorems}, unsafe or partial declarations excluded {skipped}."
