import Lean
import Lean.Replay

/-!
This is a consumer of the built library. No proof imports this file.
Use `lake env lean --run Replay.lean` for the full kernel check or pass
`--inventory` to inspect local term dependencies without replaying them.
-/
open Lean

namespace Verification

def roots : Array Name := #[
  `Physics.determination, `Limits.right_limit, `Limits.Spherical.mass,
  `Limits.Static.deSitter_lap, `Limits.Static.criteria, `Limits.Static.slow_limit,
  `Limits.Static.poisson_from_tree, `Limits.Static.vacuum_lap, `Limits.Particle.trajectory_iff,
  `Limits.Slow.solution_iff, `Limits.Slow.spin_to_slow]

abbrev Owners := Std.HashMap Name Name
abbrev Entries := Std.HashMap Name ConstantInfo

/-- Record owners using the files imported into this environment. The
kernel sees generated auxiliaries, so counting text declarations would
not give the same inventory. -/
def localEntries (env : Environment) : IO Owners := do
  let src : System.FilePath := "."
  let out : System.FilePath := ".lake/build/lib/lean"
  let mut modules : Std.HashSet Name := {}
  let mut owners : Owners := {}
  let mut generated := 0
  for f in (← (src / "Physics").walkDir) ++ #[src / "Determination.lean",src / "Limits.lean"] do
    if f.extension != some "lean" then continue
    let m ← moduleNameOfFileName f (some src)
    let some i := env.getModuleIdx? m | throw <| IO.userError s!"unimported source {f}"
    let expected := modToFilePath out m "olean"
    unless (← IO.FS.realPath (← findOLean m)) == (← IO.FS.realPath expected) do
      throw <| IO.userError s!"unexpected object for {m}"
    if modules.contains m then throw <| IO.userError s!"duplicate module {m}"
    modules := modules.insert m
    for ci in env.header.moduleData[i.toNat]!.constants do
      let n := ci.name
      if let .axiomInfo _ := ci then throw <| IO.userError s!"local axiom {n}"
      -- Recursive Lean functions can have a compiler-generated implementation.
      -- Only the safe parent participates in proof replay.
      if ci.isUnsafe || ci.isPartial then
        let some orig := Compiler.isUnsafeRecName? n | throw <| IO.userError s!"unsafe or partial declaration {n}"
        let some (.defnInfo d) := env.find? orig | throw <| IO.userError s!"missing parent {orig}"
        unless d.safety == .safe && env.getModuleIdxFor? orig == some i do throw <| IO.userError s!"invalid generated companion {n}"
        generated := generated + 1
        continue
      if owners.contains n then throw <| IO.userError s!"duplicate local name {n}"
      unless env.getModuleIdxFor? n == some i do
        throw <| IO.userError s!"owner mismatch {m} {n}"
      owners := owners.insert n m
  for f in ← out.walkDir do
    if f.extension == some "olean" then
      let m ← moduleNameOfFileName f (some out)
      unless modules.contains m do throw <| IO.userError s!"object without a source {f}"
  let populated := owners.valuesArray
  for m in modules do
    unless populated.contains m do
      throw <| IO.userError s!"no declarations in {m}"
  IO.println s!"local modules {modules.size}, safe declarations {owners.size}, excluded compiled companions {generated}"
  return owners

/-- Follow types and bodies, including opaque bodies, constructors and
mutual inductive blocks. In local mode, stop at library boundaries. -/
def closure (env : Kernel.Environment) (roots : Array Name)
    (localOnly : Option Owners := none) : IO Entries := do
  let mut seen : Entries := {}
  let mut todo := roots.toList
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    if let some owners := localOnly then
      if !owners.contains n then continue
    let some ci := env.find? n | throw <| IO.userError s!"missing constant {n}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"unsafe or partial dependency {n}"
    if let .axiomInfo _ := ci then
      unless #[`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"unexpected axiom {n}"
    seen := seen.insert n ci
    for k in ci.getUsedConstantsAsSet do todo := k :: todo
    if let .inductInfo v := ci then todo := v.all ++ todo
  return seen

def stats (env : Kernel.Environment) (owners : Owners) (what : String) (roots : Array Name)
    (excluded : Array Name := #[]) : IO Entries := do
  for n in roots ++ excluded do
    unless owners.contains n do throw <| IO.userError s!"missing audit name {n}"
  let reached ← closure env roots (some owners)
  for n in excluded do
    if reached.contains n then throw <| IO.userError s!"{what} refers to {n}"
  let mut used : Std.HashSet Name := {}
  for (n,_) in reached do used := used.insert owners[n]!
  IO.println s!"{what}  roots {roots.size}  local declarations {reached.size}  files {used.size}"
  return reached

/-- Check the public roots, separation of inputs from outputs and module coverage. -/
def inspect (env : Kernel.Environment) (owners : Owners) : IO Unit := do
  for n in roots do
    let some (.thmInfo _) := env.find? n | throw <| IO.userError s!"expected theorem {n}"
    let expected := if n == `Physics.determination then `Determination else `Limits
    unless owners[n]? == some expected do throw <| IO.userError s!"unexpected owner of {n}"
  let some (.thmInfo th) := env.find? `Physics.determination | throw <| IO.userError "missing determination"
  unless th.value.isAppOf `Physics.Result.mk do throw <| IO.userError "expected Result.mk"
  -- Inspect the first constructor argument itself. Projecting from the complete
  -- result would reach all of its proofs, including the contextual argument.
  let some direct := th.value.getAppArgs[0]!.constName? | throw <| IO.userError "expected named direct proof"
  let _ ← stats env owners "full cubes" #[direct]
    #[`Foundation.Root.Consequence.MU, `Physics.physicalModels, `Equilibrium.Heat.answers]
  let _ ← stats env owners "equations"
    #[`Physics.test, `Physics.source, `Physics.raw, `Physics.models, `Physics.rows, `Physics.joint,
      `Physics.geometric, `Physics.physicalModels, `Physics.readings, `Physics.separates]
    #[`Foundation.Root.Consequence.MU, `Physics.pair, `Physics.values, `Physics.atScale,
      `Physics.determinedLaw, `Equilibrium.Heat.fixedLaw, `Equilibrium.selectedLaw, `Equilibrium.answer,
      `Single.ground, `Equilibrium.Heat.resolved, `Dynamics.SolutionLaw.weyl, `Single.standard,
      `Observables.massiveCovariances, `Single.Dimension.fourPass]
  let _ ← stats env owners "contextual inputs"
    #[`Physics.source, `Physics.rows, `Physics.geometric, `Physics.physicalModels, `Physics.readings]
    #[`Physics.cube, `Physics.allWords, `Physics.raw]
  let main ← stats env owners "determination" #[`Physics.determination]
  let all ← stats env owners "determination and limits" roots
  let mut used : Std.HashSet Name := {}
  for (n,_) in main do used := used.insert owners[n]!
  for m in owners.valuesArray do
    if m != `Limits && !used.contains m then
      throw <| IO.userError s!"no determination proof path into {m}"
  IO.println s!"additional declarations used by the limits {all.size-main.size}"

/-- A successful control, followed by the same proof with a wrong
conclusion and a missing constant. All three run in the rebuilt kernel.
None of these declarations is added to the imported library. -/
def controls (env : Kernel.Environment) : IO Unit := do
  let some (.thmInfo th) := env.find? `Physics.determination
    | throw <| IO.userError "missing headline"
  let n := `Verification.control
  let clone : TheoremVal := {th with name := n, all := [n]}
  let check := fun v => env.addDeclCore 0 0 (.thmDecl v) (cancelTk? := none)
  unless (check clone).isOk do throw <| IO.userError "positive control failed"
  match check {clone with type := mkConst `False} with
  | .error (.declTypeMismatch ..) => pure ()
  | _ => throw <| IO.userError "expected a type mismatch"
  let missing := `Verification.absent
  match check {clone with value := mkConst missing} with
  | .error (.unknownConstant _ k) =>
    unless k == missing do throw <| IO.userError s!"unexpected missing name {k}"
  | _ => throw <| IO.userError "expected a missing dependency"
  IO.println "controls passed  original accepted, false conclusion and missing reference rejected"

def verify (inventory : Bool) : IO Unit := do
  initSearchPath (← findSysroot)
  let e ← importModules #[{module := `Limits}] {} 0
  let owners ← localEntries e
  let env := e.toKernelEnv
  inspect env owners
  if inventory then
    IO.println "inventory only, no kernel replay requested"
    return
  let selected ← closure env owners.keysArray
  let mut axioms := #[]
  for (n,ci) in selected do
    if let .axiomInfo _ := ci then axioms := axioms.push n
  unless axioms.size == 3 do throw <| IO.userError s!"unexpected axiom count {axioms.size}"
  IO.println s!"axioms {axioms.qsort Name.lt}"
  IO.println s!"replaying {selected.size} declarations including library dependencies"
  (← IO.getStdout).flush
  let clean ← mkEmptyEnvironment
  let fresh ← clean.toKernelEnv.replay selected
  for (n,_) in selected do
    unless (fresh.find? n).isSome do throw <| IO.userError s!"missing after replay {n}"
  controls fresh
  IO.println s!"kernel replay passed  {selected.size} declarations from an empty environment"

end Verification

def main (args : List String) : IO Unit := do
  match args with
  | [] => Verification.verify false
  | ["--inventory"] => Verification.verify true
  | _ => throw <| IO.userError "expected no arguments or --inventory"
