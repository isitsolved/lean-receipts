import Lean.Replay
import Lean.CoreM

/-! Kernel replay utility. This executable is separate from every proof module.
Load only the external dependencies, then replay the local modules in
dependency order. All project modules use ordinary single-part oleans. -/
open Lean

def replayLocal (env : Environment) (mod : Name) : IO Environment := do
  let file ← findOLean mod
  if ← (OLeanLevel.server.adjustFileName file).pathExists then
    throw (IO.userError s!"Expected a single-part olean for {mod}")
  let (data, _) ← readModuleData file
  let mut decls := {}
  for name in data.constNames, ci in data.constants do
    decls := decls.insert name ci
  IO.println s!"Replaying {mod} ({data.constNames.size} declarations)"
  (← IO.getStdout).flush
  let checked ← env.replay decls
  -- Replay adds constants directly to the kernel, outside the elaborator's
  -- async constant table. Check their presence via the kernel lookup.
  for ci in data.constants do
    if !ci.isUnsafe && !ci.isPartial && (checked.toKernelEnv.find? ci.name).isNone then
      throw (IO.userError s!"Failed to recover {ci.name} after replaying {mod}")
  return checked

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let some path := args.head? | throw (IO.userError "Pass the module list file.")
  let mods := ((← IO.FS.readFile path).splitOn "\n").map (fun x => x.trimAscii.toString.toName)
  let mut env ← importModules #[{module := `Mathlib.Algebra.BigOperators.Fin},
      {module := `Mathlib.Combinatorics.SimpleGraph.Acyclic},
      {module := `Mathlib.Tactic.Linarith}, {module := `Std}] {}
  let some goal := args[1]? | throw (IO.userError "Pass the expected theorem name.")
  if (env.toKernelEnv.find? goal.toName).isSome then
    throw (IO.userError s!"Target {goal} was already imported")
  let mut count := 0
  for mod in mods do
    if !mod.isAnonymous then
      env ← replayLocal env mod
      count := count+1
  let some (.thmInfo _) := env.toKernelEnv.find? goal.toName | throw (IO.userError s!"Missing theorem {goal}")
  IO.println s!"PASS: {count} local modules, reached {goal}"
