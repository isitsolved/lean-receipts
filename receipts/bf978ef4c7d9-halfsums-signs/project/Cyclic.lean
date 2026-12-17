import Field8
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
namespace Local73
open Fano8 Fano8.F

abbrev Vec := F × F × F
def w := elt 2
def start : Vec := (1,0,0)
def companion (a b : F) (p : Vec) : Vec :=
  (p.2.2, p.1 + b*p.2.2, p.2.1 + a*p.2.2)
def cub (a b t : F) := t*t*t + a*t*t + b*t + 1
theorem good :
    w*w*w = w+1 ∧ (∀ t : F, cub 0 w t ≠ 0) ∧
    (∀ t : F, cub w (power w 5) t ≠ 0) := by decide +kernel

def orbit (a b : F) : Nat → Vec
| 0 => start
| n+1 => companion a b (orbit a b n)
def normalize (p : Vec) : Vec :=
  let (x,y,z) := p
  let c := inv (if x ≠ 0 then x else if y ≠ 0 then y else z)
  (c*x,c*y,c*z)
def list73 := List.range 73
def cycle (a b : F) :=
  let pts := list73.map (fun n => normalize (orbit a b n))
  orbit a b 73 = start ∧ pts.Nodup ∧ (0,0,0) ∉ pts
instance (a b : F) : Decidable (cycle a b) := by unfold cycle; infer_instance

theorem three : cycle 0 w := by decide +kernel
theorem five : cycle w (power w 5) := by decide +kernel

def shifts := [0,10,19,37,42,58,66,70,72]
def base := list73.filter fun i => decide ((orbit 0 w ((73-i)%73)).2.2 = 0)
theorem orientation : base = shifts := by decide +kernel

def differences := shifts.flatMap fun i => shifts.map fun j => (i+73-j)%73
theorem differenceSet :
    differences.Perm (List.replicate 8 0 ++ list73) := by decide +kernel

def rowSum (g : Nat → Int) (s : List Nat) := (s.map g).sum
theorem sumPerm (a b : List Int) (p : a.Perm b) : a.sum = b.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
theorem compose (g : Nat → Int) :
    rowSum g differences = 8*g 0 + rowSum g list73 := by
  have h := sumPerm _ _ (differenceSet.map g)
  unfold rowSum
  rw [h, List.map_append, List.sum_append]
  congr 1
  change g 0 + (g 0 + (g 0 + (g 0 + (g 0 + (g 0 + (g 0 + (g 0 + 0))))))) = _
  omega

theorem halfInverse (g : Nat → Int) (tr : rowSum g list73 = 0)
    (y : Int) (h : 2*y = rowSum g differences) : y = 4*g 0 := by
  rw [compose,tr] at h
  omega

def ternary : Nat → Nat
  | 0 => 1
  | n+1 => (3 * ternary n)%293
theorem period :
    ((List.range 292).map ternary).Nodup ∧ ternary 292 = 1 ∧
    ([(0:Nat),73,146,219].map ternary).Perm [1,138,155,292] := by decide +kernel
#print axioms good
#print axioms three
#print axioms five
#print axioms orientation
#print axioms differenceSet
#print axioms sumPerm
#print axioms compose
#print axioms halfInverse
#print axioms period
end Local73
