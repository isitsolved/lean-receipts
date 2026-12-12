import Hobbs.R2.HBatch00
import Hobbs.R2.HBatch01
import Hobbs.R2.HBatch02
import Hobbs.R2.HBatch03
import Hobbs.R2.HBatch04
import Hobbs.R2.HBatch05
import Hobbs.R2.HBatch06
import Hobbs.R2.HBatch07
import Hobbs.R2.HBatch08
import Hobbs.R2.HBatch09
import Hobbs.R2.HBatch10
import Hobbs.R2.HBatch11
import Hobbs.R2.HBatch12
import Hobbs.R2.HBatch13
import Hobbs.R2.HBatch14
import Hobbs.R2.HBatch15
import Hobbs.R2.HBatch16
import Hobbs.R2.HBatch17
import Hobbs.R2.HBatch18
import Hobbs.R2.HBatch19
import Hobbs.R2.HBatch20

/-! Every displayed word has been checked against its own ring equations. -/
namespace Hobbs.RimWord.Model

theorem merge {l : List (Word × Bool)} {ls : List (List (Word × Bool))}
    (h : Refuted l) (t : Refuted ls.flatten) : Refuted ((l::ls).flatten) := by
  intro x m
  rcases List.mem_append.mp m with m|m
  · exact h x m
  · exact t x m

theorem refuted : Refuted table :=
  merge rules00 $
  merge rules01 $
  merge rules02 $
  merge rules03 $
  merge rules04 $
  merge rules05 $
  merge rules06 $
  merge rules07 $
  merge rules08 $
  merge rules09 $
  merge rules10 $
  merge rules11 $
  merge rules12 $
  merge rules13 $
  merge rules14 $
  merge rules15 $
  merge rules16 $
  merge rules17 $
  merge rules18 $
  merge rules19 $
  merge rules20 $
  (show Refuted (([] : List (List (Word × Bool))).flatten) from fun _ h => by contradiction)

theorem all_cases {z : Word} {flag : Bool} (h : (z,flag) ∈ table) : ¬ Possible z flag :=
  refuted (z,flag) h

#print axioms all_cases
end Hobbs.RimWord.Model
