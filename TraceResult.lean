import Lean.CoreM
import Lean.Util.FoldConsts

/-!
# Following a theorem through compiled declarations

Run after building Paper. Without arguments this lists the size of the local
dependency closure of selected results. With one fully qualified name it
lists the declarations used by that result. With two it prints a shortest
chain of references from the first name to the second, when one exists.
With `--edges` it prints one tab-separated row per declaration, with its
name, its module, the declaration kind and the names of its direct local
references. The order of rows and of references is unspecified.

The edges are Lean's ConstantInfo.getUsedConstantsAsSet restricted to this
project. Both statements and values count. The closure includes the root,
private declarations and generated constants. A generated equation theorem
can occur in multiple modules. Its type must agree in all occurrences. We
count its name once, assign it to the first module in the traversal and take
the union of the references of all its proofs. Imported library terms lie
outside this inventory. The kernel replay and the axiom audit run separately.
-/
set_option autoImplicit false
open Lean

private def localModule (m : Name) : Bool :=
  [`Paper, `SSE, `SSEID, `Binding, `Solutions, `Definitions].any (·.isPrefixOf m)

private structure Graph where
  seen : NameSet := {}
  order : Array (Name × ModuleData) := #[]
  deriving Inhabited

private partial def visit (n : Name) (g : Graph) : IO Graph := do
  if g.seen.contains n then return g
  let mut g := { g with seen := g.seen.insert n }
  if !localModule n then
    return g
  let f ← findOLean n
  let mut files := #[f]
  for level in [OLeanLevel.server, .private] do
    let path := level.adjustFileName f
    if ← path.pathExists then files := files.push path
  let parts ← readModuleDataParts files
  let some (dat, _) := parts.back? | throw <| IO.userError s!"No module data for {n}"
  for dep in dat.imports do g ← visit dep.module g
  return {g with order := g.order.push (n,dat)}

private structure LocalInfo where
  owner : Name
  theoremFlag : Bool
  isUnsafe : Bool
  isPartial : Bool
  refs : Array Name

private abbrev Index := Std.HashMap Name LocalInfo

private def collectIndex (g : Graph) : IO Index := do
  let mut owners : Std.HashMap Name ConstantInfo := {}
  for (_, dat) in g.order do
    for c in dat.constants do
      if let some prev := owners[c.name]? then
        match prev, c with
        | .thmInfo t, .thmInfo u =>
          unless t.type == u.type && t.levelParams == u.levelParams do
            throw <| IO.userError s!"Different versions of {c.name}"
        | _, _ => throw <| IO.userError s!"Repeated non-theorem {c.name}"
      owners := owners.insert c.name c
  let mut idx : Index := {}
  for (m, dat) in g.order do
    for c in dat.constants do
      let prior := idx[c.name]?
      let owner := (prior.map (·.owner)).getD m
      let mut next : Array Name := (prior.map (·.refs)).getD #[]
      for dep in c.getUsedConstantsAsSet do
        if owners.contains dep && dep != c.name && !(prior.any (·.refs.contains dep)) then
          next := next.push dep
      let theoremFlag := match c with
        | .thmInfo _ => true
        | _ => false
      idx := idx.insert c.name ⟨owner,theoremFlag,c.isUnsafe,c.isPartial,next⟩
  return idx

private structure Reach where
  order : Array Name
  parent : Std.HashMap Name Name
  owners : Std.HashSet Name
  theoremCount : Nat

private def closure (idx : Index) (root : Name) : IO Reach := do
  let mut order := #[root]
  let mut parent : Std.HashMap Name Name := {}
  parent := parent.insert root root
  let mut owners : Std.HashSet Name := {}
  let mut theoremCount := 0
  let mut i := 0
  while hi : i < order.size do
    let name := order[i]
    let some info := idx[name]? | throw <| IO.userError s!"Unknown local declaration {name}"
    owners := owners.insert info.owner
    if info.theoremFlag then theoremCount := theoremCount + 1
    for dep in info.refs do
      unless parent.contains dep do
        parent := parent.insert dep name
        order := order.push dep
    i := i + 1
  return ⟨order,parent,owners,theoremCount⟩

private def describe (idx : Index) (name : Name) : IO Unit := do
  let some info := idx[name]? | throw <| IO.userError s!"Unknown local declaration {name}"
  let k := if info.theoremFlag then "theorem" else "other"
  IO.println s!"{info.owner}\t{k}\t{name}"

private def route (idx : Index) (root goal : Name) : IO Unit := do
  unless idx.contains goal do
    throw <| IO.userError s!"Unknown local declaration {goal}"
  let r ← closure idx root
  unless r.parent.contains goal do
    IO.println s!"No local reference path from {root} to {goal}."
    return
  let mut path := [goal]
  let mut name := goal
  while name != root do
    let some prev := r.parent[name]? | throw <| IO.userError s!"Missing predecessor of {name}"
    name := prev
    path := name :: path
  for n in path do describe idx n

private def results : List Name := [
  `WilliamsSSE.strongShiftEquivalence_decidable,
  `WilliamsSSE.Paper.Conjugacy.classification,
  `WilliamsSSE.Paper.Conjugacy.SFT.computable_lists,
  `WilliamsSSE.Paper.Conjugacy.mixing_paths,
  `WilliamsSSE.Paper.Conjugacy.least_period_cut,
  `WilliamsSSE.Paper.PeriodEstimate.orbit_estimate,
  `WilliamsSSE.Paper.Machine.Bit.Tapes.Language.encoded,
  `WilliamsSSE.Paper.ShortLag.binary_lag,
  `WilliamsSSE.Paper.Machine.Bit.BinaryChecker.verified_language,
  `SSEID.Circuit.Encoding.result,
  `SSEID.Protocol.Wire.Framed.privacy,
  `SSEID.Protocol.Wire.Framed.framed_identification,
  `SSEID.Circuit.Messages.sequential,
  `SSEID.Circuit.Messages.identification,
  `SSEID.Circuit.History.framed_view,
  `SSEID.Circuit.OneProtocol.certificate_gap,
  `SSEID.Circuit.OneProtocol.checked_identification,
  `WilliamsSSE.Paper.main_results]

private def summary (idx : Index) : IO Unit := do
  IO.println "root\tmodules\tconstants\ttheorems\tSSEID names"
  for name in results do
    let r ← closure idx name
    let mut idCount := 0
    for n in r.order do
      if (`SSEID).isPrefixOf n then idCount := idCount + 1
    IO.println s!"{name}\t{r.owners.size}\t{r.order.size}\t{r.theoremCount}\t{idCount}"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let idx ← collectIndex (← visit `Paper {})
  match args with
  | [] => summary idx
  | ["--edges"] =>
    for (name, entry) in idx do
      let kind := if entry.isUnsafe then "unsafe" else if entry.isPartial then "partial"
        else if entry.theoremFlag then "theorem" else "other"
      let fields := [name.toString, entry.owner.toString, kind] ++ entry.refs.toList.map Name.toString
      IO.println (String.intercalate "\t" fields)
  | [name] =>
    for n in (← closure idx name.toName).order do describe idx n
  | [root, goal] => route idx root.toName goal.toName
  | _ => throw <| IO.userError "Use zero, one or two declaration names."
