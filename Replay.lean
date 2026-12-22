import Lean

/-! Run this checker separately for each module to preserve Lean's scoping of
private auxiliary definitions. Only that module's original imports are trusted
during its replay. The project is checked in dependency order. -/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Tree}] {}
  if args == ["--list"] then
    for name in env.header.moduleNames do
      if (`Tree).isPrefixOf name then IO.println name
    return
  if args == ["--axioms"] then
    let mut state : Lean.CollectAxioms.State := {}
    let mut count := 0
    for i in [:env.header.moduleNames.size] do
      if (`Tree).isPrefixOf env.header.moduleNames[i]! then
        for ci in env.header.moduleData[i]!.constants do
          if let .thmInfo _ := ci then
            state := (((Lean.CollectAxioms.collect ci.name).run env).run state).2
            count := count + 1
    for ax in state.axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throw <| IO.userError s!"unexpected axiom {ax}"
    unless count > 0 do throw <| IO.userError "empty audit"
    IO.println s!"Transitive axioms of {count} project theorems (including generated lemmas): {state.axioms}"
    return
  let [mod] := args | throw <| IO.userError "one module name required"
  let target := mod.toName
  unless (`Tree).isPrefixOf target do throw <| IO.userError "not a project module"
  let some i := env.header.moduleNames.idxOf? target | throw <| IO.userError "unknown module"
  let md := env.header.moduleData[i]!
  let base ← importModules md.imports {}
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  for ci in md.constants do
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"unexpected declaration {ci.name}"
    if let .axiomInfo _ := ci then throw <| IO.userError s!"new axiom {ci.name}"
    if base.contains ci.name then throw <| IO.userError s!"already present: {ci.name}"
    fresh := fresh.insert ci.name ci
  let checked ← Lean.Environment.replay fresh base
  for (n,_) in fresh.toList do
    unless checked.contains n do throw <| IO.userError s!"missing declaration {n}"
  IO.println s!"Replayed {fresh.size} declarations in {target}"
