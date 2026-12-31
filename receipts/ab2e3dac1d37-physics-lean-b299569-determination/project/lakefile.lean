import Lake
open Lake DSL

package Physics where
  leanOptions := #[⟨`warningAsError, true⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

lean_lib Physics where
  globs := #[.submodules `Physics]

@[default_target] lean_lib Determination
@[default_target] lean_lib Limits

/-- Optional first-run acceleration with the official Mathlib cache. -/
script cacheDeps do
  let mut names : Array String := #[]
  for f in (← System.FilePath.walkDir "Physics") ++ #[⟨"Determination.lean"⟩, ⟨"Limits.lean"⟩] do
    if f.extension != some "lean" then continue
    for line in ← IO.FS.lines f do
      if line.startsWith "import Mathlib." then
        let mod := ((line.drop 7).takeWhile (· != ' ')).trimAscii.toString
        if !names.contains mod then names := names.push mod
  if names.isEmpty then throw <| IO.userError "No Mathlib imports"
  IO.println s!"Preparing {names.size} direct Mathlib imports"
  let child ← IO.Process.spawn {cmd := "lake", args := #["exe", "cache", "get"] ++ names.qsort (· < ·)}
  child.wait

/-- Build the proof, test its public statements and check it in an empty kernel. -/
script verify do
  for args in #[#["build"],
      #["env", "lean", "-j1", "-DwarningAsError=true", "Checks.lean"],
      #["env", "lean", "-j1", "-DwarningAsError=true", "--run", "Replay.lean"]] do
    let child ← IO.Process.spawn {cmd := "lake", args}
    let code ← child.wait
    if code != 0 then return code
  return 0
