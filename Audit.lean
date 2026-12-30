import Research.Circuits.ReaderAsymptotic

/- Diagnostic only. Walk imported bodies directly, independently of the
   exported axiom summaries used by #print axioms. No declarations added. -/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut todo : Array Name := #[]
  let mut projects : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    IO.println s!"module {m}"
    if m.getRoot == `Research then
      projects := projects + 1
      for c in data.constants do
        todo := todo.push c.name
        if let .thmInfo _ := c then
          IO.println s!"theorem {c.name}"
  unless projects == 23 do
    throwError "unexpected number of project imports: {projects}"
  let roots := todo.size
  let mut seen : Std.HashSet Name := {}
  let mut axioms : NameSet := {}
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    unless seen.contains name do
      seen := seen.insert name
      let some c := env.find? name | throwError "missing declaration {name}"
      if let .axiomInfo _ := c then
        axioms := axioms.insert name
        unless [`propext, `Classical.choice, `Quot.sound].contains name do
          throwError "unexpected axiom {name}"
      for dep in c.getUsedConstantsAsSet do
        unless seen.contains dep do
          todo := todo.push dep
  IO.println s!"closure {projects} {roots} {seen.size}"
  for ax in axioms do
    IO.println s!"axiom {ax}"

