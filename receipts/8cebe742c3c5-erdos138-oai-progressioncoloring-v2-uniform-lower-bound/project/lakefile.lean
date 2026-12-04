import Lake
open Lake DSL

-- Minimal rebuild of openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a, lean/OAI/Combinatorics/ProgressionColoring
-- (the 115-module import closure of Main.lean), unchanged, against the same Mathlib pin.
package OAI138 where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

@[default_target] lean_lib OAI where
  roots := #[`OAI.Combinatorics.ProgressionColoring.Main]
  globs := #[.submodules `OAI]
