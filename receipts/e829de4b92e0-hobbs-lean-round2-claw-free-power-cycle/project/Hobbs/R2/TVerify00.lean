import Hobbs.R2.TBatch00
import Hobbs.R2.TPatterns
namespace Hobbs.MiddleGraph
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option Elab.async false

def q000 : List (Band × Band) := [([0,1,2,3],[0,2,3,1]),([0,1,2,4],[0,2,3,1]),([3,4],[0,1]),([0,5,2,3],[0,2,3,1]),([0,5,2,4],[0,2,3,1]),([1,5],[2,3])]
theorem shape000 : Checks d00 2 0 0 plan000 :=
  inspect_sound (p := c00) (q := q000) (by decide +kernel)

def q001 : List (Band × Band) := [([0,1,3,2],[0,2,1,3]),([0,1,4],[0,2,1]),([2,3,4],[0,3,1]),([0,5,2],[0,2,3]),([0,5,3,4],[0,2,3,1]),([1,5,2,4],[1,2,3,0]),([1,5,3],[1,2,3])]
theorem shape001 : Checks d00 2 0 1 plan001 :=
  inspect_sound (p := c00) (q := q001) (by decide +kernel)

def q002 : List (Band × Band) := [([0,3,2,1],[0,1,3,2]),([0,4],[0,1]),([1,2,3,4],[0,2,3,1]),([0,3,5,1],[0,1,3,2]),([1,5,3,4],[0,2,3,1]),([2,5],[2,3])]
theorem shape002 : Checks d00 2 1 1 plan002 :=
  inspect_sound (p := c00) (q := q002) (by decide +kernel)

def q003 : List (Band × Band) := [([0,2,1],[0,1,2]),([0,4,3],[0,1,3]),([1,2,4,3],[0,2,1,3]),([0,4,5,1],[0,1,3,2]),([0,2,5,3],[0,1,2,3]),([1,5,3],[0,2,3]),([2,5,4],[1,2,3])]
theorem shape003 : Checks d00 2 1 2 plan003 :=
  inspect_sound (p := c00) (q := q003) (by decide +kernel)

def q004 : List (Band × Band) := [([0,1,2,3],[0,2,3,1]),([0,1,2,4],[0,2,3,1]),([3,4],[0,1]),([0,5,2,3],[0,2,3,1]),([0,5,2,4],[0,2,3,1]),([1,5],[2,3])]
theorem shape004 : Checks d01 2 0 0 plan004 :=
  inspect_sound (p := c01) (q := q004) (by decide +kernel)

def q005 : List (Band × Band) := [([0,1,3,2],[0,2,1,3]),([0,1,4],[0,2,1]),([2,3,4],[0,3,1]),([0,5,2],[0,2,3]),([0,5,3,4],[0,2,3,1]),([1,5,2,4],[1,2,3,0]),([1,5,3],[1,2,3])]
theorem shape005 : Checks d01 2 0 1 plan005 :=
  inspect_sound (p := c01) (q := q005) (by decide +kernel)

def q006 : List (Band × Band) := [([0,1,2,3],[0,4,5,1]),([0,1,2,5,6,4],[0,4,5,1,3,2]),([0,1,2,5,7,4],[0,4,5,1,3,2]),([3,5,6,4],[0,1,3,2]),([3,5,7,4],[0,1,3,2]),([6,7],[2,3]),([0,8,2,3],[0,4,5,1]),([0,8,2,5,6,4],[0,4,5,1,3,2]),([0,8,2,5,7,4],[0,4,5,1,3,2]),([1,8],[4,5])]
theorem shape006 : Checks d02 4 0 0 plan006 :=
  inspect_sound (p := c02) (q := q006) (by decide +kernel)

end Hobbs.MiddleGraph
