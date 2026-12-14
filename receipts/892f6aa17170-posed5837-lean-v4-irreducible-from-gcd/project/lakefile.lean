import Lake
open Lake DSL

package posed5837 where
  moreLeanArgs := #["-s65536"]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.33.1"

@[default_target]
lean_lib Posed5837 where
  roots := #[`Posed5837]
  globs := #[.andSubmodules `Posed5837]
