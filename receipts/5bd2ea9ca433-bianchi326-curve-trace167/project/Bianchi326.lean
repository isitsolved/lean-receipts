import Std
namespace Bianchi326
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
def vectors : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => [0,1,2].flatMap fun h => (vectors n).map (h :: ·)
def evaluate (c v : List Nat) := ((List.zipWith (· * ·) c v).sum) % 3
def surviving (n : Nat) (rows : List (List Nat × Nat)) :=
  (vectors n).filter fun c => c.find? (· != 0) == some 1 &&
    rows.all (fun (v,b) => (if evaluate c v == 0 then 0 else 1) == b)
def cubicRows : List (List Nat × Nat) := [([1, 1, 1],0),([0, 0, 1],0),([1, 2, 2],0),([2, 0, 0],0),([1, 2, 0],0),([0, 0, 0],0),([1, 0, 1],1),([0, 2, 1],1),([1, 0, 2],1),([2, 0, 1],0),([2, 2, 1],0),([0, 2, 1],0),([1, 0, 1],0),([2, 0, 0],1),([1, 2, 0],1)]
def resolventRows : List (List Nat × Nat) := [([0, 0, 0, 1, 0],0),([0, 0, 1, 0, 0],0),([0, 2, 1, 1, 0],0),([0, 2, 1, 2, 0],0),([0, 2, 2, 1, 0],0),([0, 0, 0, 0, 0],0),([0, 2, 0, 2, 1],1),([0, 2, 0, 2, 2],1),([0, 2, 2, 0, 1],1),([0, 2, 2, 0, 2],1),([1, 2, 0, 0, 1],1),([2, 2, 1, 1, 2],1),([0, 1, 1, 1, 0],0),([0, 0, 2, 2, 0],0),([0, 1, 1, 0, 0],0),([0, 1, 0, 1, 0],0),([2, 1, 1, 0, 2],1),([1, 1, 0, 2, 1],1),([1, 1, 2, 0, 1],1),([2, 1, 0, 1, 2],1)]
theorem cubic_screen : surviving 3 cubicRows = [] := by decide +kernel
theorem resolvent_screen : surviving 5 resolventRows = [[0,0,0,0,1],[1,0,0,0,1]] := by decide +kernel
theorem separator : (surviving 5 resolventRows).map (fun c => evaluate c [1,1,1,0,0]) = [0,1] := by decide +kernel
def multiplicity (r : Nat) := if r == 0 then 1 else if (List.range 84).any (fun y => y*y%167 == r) then 2 else 0
def points := 1 + ((List.range 167).map fun x => multiplicity ((x^3+116*x+30)%167)).sum
theorem count167 : points = 164 := by decide +kernel
theorem curve_trace167 : 167 + 1 - points = 4 := by decide +kernel
#print axioms resolvent_screen
#print axioms curve_trace167
end Bianchi326
