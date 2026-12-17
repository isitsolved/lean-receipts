import Field8
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace BinaryPlane
open Fano8
open Fano8.F

inductive Point where
| a : F → F → Point
| b : F → Point
| top : Point
deriving DecidableEq

inductive Line where
| affine : F → F → Line
| side : F → Line
| base : Line
deriving DecidableEq

def entries : Point → F × F × F
| .a x y => (1,x,y)
| .b y => (0,1,y)
| .top => (0,0,1)

def coeff : Line → F × F × F
| .affine u v => (u,v,1)
| .side u => (u,1,0)
| .base => (1,0,0)

def incident (p : Point) (l : Line) : Prop :=
  let (a,b,c) := entries p
  let (u,v,w) := coeff l
  a*u + b*v + c*w = 0

def elts := [elt 0,elt 1,elt 2,elt 3,elt 4,elt 5,elt 6,elt 7]

def points : Line → List Point
| .affine u v => .b v :: elts.map (fun x => .a x (u+x*v))
| .side u => .top :: elts.map (.a u)
| .base => .top :: elts.map .b

theorem cover : ∀ x : F, x ∈ elts := by decide +kernel
theorem unique : elts.Nodup := by decide +kernel

theorem coords (p : Point) (l : Line) : p ∈ points l ↔ incident p l := by
  have ar : ∀ x y : F, x+y=0 ↔ y=x := by decide +kernel
  have a0 : ∀ x : F, x+0=x := by decide +kernel
  have z0 : ∀ x : F, 0+x=x := by decide +kernel
  have m0 : ∀ x : F, x*0=0 := by decide +kernel
  have n0 : ∀ x : F, 0*x=0 := by decide +kernel
  have m1 : ∀ x : F, x*1=x := by decide +kernel
  have n1 : ∀ x : F, 1*x=x := by decide +kernel
  have nz1 : (1:F) ≠ 0 := by decide +kernel
  cases p <;> cases l <;>
    simp [points, incident, entries, coeff, List.mem_map, cover,
      m0, n0, m1, n1, a0, z0, ar, nz1, eq_comm]

theorem nine (l : Line) : (points l).length = 9 ∧ (points l).Nodup := by
  cases l with
  | affine u v =>
    have inj : Function.Injective (fun x : F => Point.a x (u+x*v)) := by
      intro a b h
      exact (Point.a.inj h).1
    exact ⟨by simp [points, elts], List.nodup_cons.mpr
      ⟨by simp [List.mem_map],unique.map _ (fun _ _ h e => h (inj e))⟩⟩
  | side u =>
    have inj : Function.Injective (Point.a u) := by
      intro a b h
      exact (Point.a.inj h).2
    exact ⟨by simp [points, elts], List.nodup_cons.mpr
      ⟨by simp [List.mem_map],unique.map _ (fun _ _ h e => h (inj e))⟩⟩
  | base =>
    exact ⟨by simp [points, elts], List.nodup_cons.mpr
      ⟨by simp [List.mem_map],unique.map _ (fun _ _ h e => h (Point.b.inj e))⟩⟩

universe u
variable {V : Type u} [Zero V] [Add V]
def sum {I : Type} (f : I → V) (xs : List I) : V :=
  xs.foldr (fun i s => f i + s) 0

def dual (f : Point → V) (l : Line) := sum f (points l)
def residue (f : Point → V) (x : F) := f (.a x 0)
def shift (f : Point → V) := sum (residue f) elts

theorem eight (zero : ∀ x : V, x+0=x) (dbl : ∀ x : V, x+x=0) (v : V) :
    sum (fun _ => v) elts = 0 := by
  simp only [sum, elts, List.foldr_cons, List.foldr_nil,zero,dbl]

theorem transform (zero : ∀ x : V, x+0=x) (dbl : ∀ x : V, x+x=0)
    (f : Point → V)
    (central : ∀ x y z, f (.a x (y+z)) = f (.a x y)) :
    (∀ u v, dual f (.affine u v) = f (.b v) + shift f) ∧
    (∀ u, dual f (.side u) = f .top) ∧
    dual f .base = f .top + sum (fun y => f (.b y)) elts := by
  have rm (x y : F) : f (.a x y) = f (.a x 0) := by
    have z : ∀ y : F, 0+y=y := by decide +kernel
    simpa only [z] using central x 0 y
  refine ⟨?_,?_,?_⟩
  · intro u v
    unfold dual shift residue
    simp only [points,sum,elts,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,rm]
  · intro u
    have e := eight zero dbl (f (.a u 0))
    unfold dual
    simp only [points,sum,elts,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,rm]
    simp only [sum,elts,List.foldr_cons,List.foldr_nil] at e
    rw [e,zero]
  · rfl
/-- A nonzero pure shear can be normalized to have parameter one.
At slope zero it pairs the eight affine points of every such line. -/
theorem horizontal (zero : ∀ x : V, x+0=x)
    (cancel : ∀ x y : V, x+(x+y)=y)
    (f : Point → V)
    (shear : ∀ x y, f (.a (x+1) y) = f (.a x y)) (u : F) :
    dual f (.affine u 0) = f (.b 0) := by
  have step (x y : F) (h : y=x+1) (z : V) :
      f (.a x u) + (f (.a y u) + z) = z := by
    rw [h,shear,cancel]
  have m0 : ∀ x : F, x*0=0 := by decide +kernel
  have a0 : ∀ x : F, x+0=x := by decide +kernel
  unfold dual
  simp only [points,sum,elts,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,m0,a0]
  rw [step (elt 6) (elt 7) rfl, step (elt 4) (elt 5) rfl,
      step (elt 2) (elt 3) rfl, step (elt 0) (elt 1) rfl,zero]

def lower (m r : Nat) :=
  let e := 2^m
  let n := 8 / e
  e * (n * (n-1) / 2) + (if r = 2 then n else 1)

/-- In the first case the single base has one of the two binary residues.
If the affine block agrees with the side residue it meets every side.
In the second case the base and sides agree. -/
theorem collisions (m : Fin 3) (side base block : Bool) :
    let e := 2^m.val
    let n := 8 / e
    let shared := e * (n * (n-1) / 2)
    let cost := shared + (if side = base then n else 0)
      + (if side = block then e*n else 0) + (if base = block then 1 else 0)
    lower m.val 1 ≤ cost ∧ (side = base → lower m.val 2 ≤ cost) := by
  revert m side base block
  decide +kernel

theorem values :
    [lower 0 1,lower 1 1,lower 2 1,lower 0 2,lower 1 2,lower 2 2] =
      [29,13,5,36,16,6] := by decide +kernel

#print axioms coords
#print axioms nine
#print axioms transform
#print axioms collisions
#print axioms values
end BinaryPlane
