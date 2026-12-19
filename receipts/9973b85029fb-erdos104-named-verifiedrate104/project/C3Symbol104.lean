import C3Packet104
import Mathlib.Tactic.LinearCombination

/-! Split-coordinate circle identities, valid over the truncated local ring
as well as the ground field. -/
namespace Erdos104C3

noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]
abbrev Point (R : Type*) := R × R
abbrev Data (R : Type*) := Point R × Point R × Point R

def norm2 (p q : Point R) := (p.1-q.1)*(p.2-q.2)
def wedge (x y z : Point R) :=
  (x.2-y.2)*(x.1-z.1) - (x.2-z.2)*(x.1-y.1)

def phi (x y z : Point R) :=
  norm2 x y * norm2 x z * norm2 y z + wedge x y z * wedge x y z

def radial (p : Point R) (a : Data R) :=
  norm2 a.1 a.2.2 = 1 ∧ norm2 a.2.1 a.2.2 = 1 ∧ norm2 p a.2.2 = 1

def root (a : Data R) :=
  (a.1.2-a.2.1.2)*(2*a.2.2.1-a.1.1-a.2.1.1)
def chord (a : Data R) := norm2 a.1 a.2.1
def rad (a : Data R) := chord a * (chord a - 4)
def opp (a : Data R) : Point R :=
  (a.1.1+a.2.1.1-a.2.2.1,a.1.2+a.2.1.2-a.2.2.2)

def axis (q r : Point R) (L x : R) : Point R :=
  (L*(q.1+r.1)+(q.1-r.1)*x, L*(q.2+r.2)-(q.2-r.2)*x)

def times (s : R) (x : Point R) : Point R := (s*x.1,s*x.2)

def form (s : R) (x y z : Point R) :=
  norm2 x y * norm2 x z * norm2 y z + (s*s)*(wedge x y z * wedge x y z)

def raw (a b c : Data R) :=
  phi (opp a) (opp b) (opp c) * (chord a * chord b * chord c)^6

theorem radial.transpose {p : Point R} {a : Data R} (i : radial p a) :
    root a = -(a.1.1-a.2.1.1)*(2*a.2.2.2-a.1.2-a.2.1.2) := by
  obtain ⟨e,f,_⟩ := i
  unfold norm2 at e f
  unfold root
  linear_combination -2*e+2*f

theorem radial.conic {p : Point R} {a : Data R} (i : radial p a) :
    root a * root a = rad a := by
  have t : (2*a.2.2.1-a.1.1-a.2.1.1)*(2*a.2.2.2-a.1.2-a.2.1.2) = 4-chord a := by
    obtain ⟨e,f,_⟩ := i
    unfold chord norm2
    unfold norm2 at e f
    linear_combination 2*e+2*f
  calc
    _ = root a * (-(a.1.1-a.2.1.1)*(2*a.2.2.2-a.1.2-a.2.1.2)) :=
      congrArg (root a * ·) i.transpose
    _ = -(chord a) * ((2*a.2.2.1-a.1.1-a.2.1.1)*(2*a.2.2.2-a.1.2-a.2.1.2)) := by
      unfold root chord norm2
      ring
    _ = _ := by rw [t,rad];ring

theorem radial.same {p : Point R} {a : Data R} (i : radial p a) :
    axis a.1 a.2.1 (chord a) (root a) = times (2*chord a) a.2.2 := by
  apply Prod.ext
  · simp only [Erdos104C3.axis,times,chord,norm2,root]
    ring
  simp only [Erdos104C3.axis,times,i.transpose,chord,norm2]
  ring

theorem radial.opposite {p : Point R} {a : Data R} (i : radial p a) :
    axis a.1 a.2.1 (chord a) (-root a) = times (2*chord a) (opp a) := by
  apply Prod.ext
  · simp only [Erdos104C3.axis,times,opp,chord,norm2,root]
    ring
  simp only [Erdos104C3.axis,times,opp,i.transpose,chord,norm2]
  ring

theorem circle {p x y z : Point R} (a : norm2 p x=1) (b : norm2 p y=1)
    (c : norm2 p z=1) : phi x y z = 0 := by
  have d {x y : Point R} (a : norm2 p x=1) (b : norm2 p y=1) :
      x.2-y.2 = -(x.1-y.1)*(p.2-x.2)*(p.2-y.2) := by
    unfold norm2 at a b
    linear_combination (p.2-x.2)*b - (p.2-y.2)*a
  have t := d a b
  have u := d a c
  have v := d b c
  have w : wedge x y z =
      (x.1-y.1)*(x.1-z.1)*(p.2-x.2)*(y.2-z.2) := by
    unfold wedge
    rw [t,u]
    ring
  rw [phi,w]
  unfold norm2
  rw [t,u,v]
  generalize p.2-x.2 = X₁
  generalize p.2-y.2 = X₂
  generalize p.2-z.2 = X₃
  generalize x.1-y.1 = x₁
  generalize x.1-z.1 = x₂
  generalize y.1-z.1 = x₃
  ring

theorem form_times (s : R) (x y z : Point R) :
    form s (times s x) (times s y) (times s z) = phi x y z * s^6 := by
  have d (x y : Point R) : norm2 (times s x) (times s y) = norm2 x y * s^2 := by
    unfold norm2 times
    dsimp
    ring
  have w : wedge (times s x) (times s y) (times s z) = wedge x y z * s^2 := by
    unfold wedge times
    dsimp
    ring
  rw [form,d,d,d,w,phi]
  ring

def pairMap (f : R →+* S) (p : Point R) : Point S := (f p.1, f p.2)
def dataMap (f : R →+* S) (a : Data R) : Data S :=
  (pairMap f a.1,pairMap f a.2.1,pairMap f a.2.2)

theorem radial.map (f : R →+* S) {p : Point R} {a : Data R} (i : radial p a) :
    radial (pairMap f p) (dataMap f a) := by
  obtain ⟨u,v,w⟩ := i
  have h {x y : Point R} (p : norm2 x y=1) :
      norm2 (pairMap f x) (pairMap f y)=1 := by
    simpa only [norm2,pairMap,map_mul,map_sub,map_one] using congrArg f p
  exact ⟨h u,h v,h w⟩

theorem chord_map (f : R →+* S) (a : Data R) : f (chord a) = chord (dataMap f a) := by
  simp only [chord,norm2,dataMap,pairMap,map_mul,map_sub]

theorem root_map (f : R →+* S) (a : Data R) : f (root a) = root (dataMap f a) := by
  simp only [root,dataMap,pairMap,map_mul,map_sub,map_ofNat]

theorem rad_map (f : R →+* S) (a : Data R) : f (rad a) = rad (dataMap f a) := by
  simp only [rad,map_mul,map_sub,map_ofNat,chord_map]

theorem raw_map (f : R →+* S) (a b c : Data R) :
    f (raw a b c) = raw (dataMap f a) (dataMap f b) (dataMap f c) := by
  simp only [raw,opp,phi,norm2,wedge,map_mul,map_sub,map_add,map_pow,chord_map,
    dataMap,pairMap]

namespace Expr

abbrev Mark (R : Type*) := Point (Expr R)

def line (a : Data R) (t : R) (x : Expr R) : Mark R :=
  (.mul (.atom t) (.add (.atom (chord a*(a.1.1+a.2.1.1))) (.mul (.atom (a.1.1-a.2.1.1)) x)),
   .mul (.atom t) (.sub (.atom (chord a*(a.1.2+a.2.1.2))) (.mul (.atom (a.1.2-a.2.1.2)) x)))

def gap (x y : Mark R) := mul (sub x.1 y.1) (sub x.2 y.2)

def delta (x y z : Mark R) :=
  sub (mul (sub x.2 y.2) (sub x.1 z.1)) (mul (sub x.2 z.2) (sub x.1 y.1))

def value (s : R) (x y z : Mark R) :=
  add (mul (mul (gap x y) (gap x z)) (gap y z))
      (mul (atom (s*s)) (mul (delta x y z) (delta x y z)))

def symbol (a b c : Data R) :=
  value (2*(chord a*chord b*chord c))
    (line a (chord b*chord c) .fst)
    (line b (chord a*chord c) .snd)
    (line c (chord a*chord b) .trd)

def get (f : R →+* S) (x y z : S) (p : Mark R) : Point S :=
  (run f x y z p.1,run f x y z p.2)

theorem run_value (f : R →+* S) (x y z : S) (s : R) (p q r : Mark R) :
    run f x y z (value s p q r) =
      form (f s) (get f x y z p) (get f x y z q) (get f x y z r) := by
  simp only [run,value,get,gap,delta,form,norm2,wedge,map_mul]

theorem run_line (f : R →+* S) (x y z : S) (a : Data R) (t : R) (e : Expr R) :
    get f x y z (line a t e) = times (f t)
      (axis (pairMap f a.1) (pairMap f a.2.1) (chord (dataMap f a)) (run f x y z e)) := by
  simp only [line,get,run,times,axis,pairMap,map_mul,map_add,map_sub,chord_map]

theorem times_times (a b : S) (x : Point S) :
    times a (times b x) = times (a*b) x := by
  simp only [times,mul_assoc]

theorem run_symbol (f : R →+* S) (a b c : Data R) {x y z : S} {l m n : Point S}
    (i : axis (pairMap f a.1) (pairMap f a.2.1) (chord (dataMap f a)) x =
      times (2*chord (dataMap f a)) l)
    (j : axis (pairMap f b.1) (pairMap f b.2.1) (chord (dataMap f b)) y =
      times (2*chord (dataMap f b)) m)
    (k : axis (pairMap f c.1) (pairMap f c.2.1) (chord (dataMap f c)) z =
      times (2*chord (dataMap f c)) n) :
    run f x y z (symbol a b c) = phi l m n *
      (2*(chord (dataMap f a)*chord (dataMap f b)*chord (dataMap f c)))^6 := by
  unfold symbol
  rw [run_value,run_line,run_line,run_line]
  simp only [run,i,j,k,map_mul,map_ofNat,chord_map,times_times]
  rw [←form_times]
  congr 2 <;> ring

variable {a b c : Data R} {p : Point S} {f : R →+* S}

theorem vanished (i : radial p (dataMap f a)) (j : radial p (dataMap f b))
    (k : radial p (dataMap f c)) :
    run f (f (root a)) (f (root b)) (f (root c)) (symbol a b c) = 0 := by
  rw [root_map,root_map,root_map,run_symbol f a b c i.same j.same k.same,
    circle i.2.2 j.2.2 k.2.2,zero_mul]

theorem flipped (i : radial p (dataMap f a)) (j : radial p (dataMap f b))
    (k : radial p (dataMap f c)) :
    run f (-(f (root a))) (-(f (root b))) (-(f (root c))) (symbol a b c) =
      2^6 * raw (dataMap f a) (dataMap f b) (dataMap f c) := by
  rw [root_map,root_map,root_map,run_symbol f a b c i.opposite j.opposite k.opposite,raw]
  ring

end Expr
end
end Erdos104C3
