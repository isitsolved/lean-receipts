import Lake
open Lake DSL
package morse785
require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.10.0"
@[default_target] lean_lib Morse785 where
  roots := #[`MorseBase, `MorseCert, `Morse785]

