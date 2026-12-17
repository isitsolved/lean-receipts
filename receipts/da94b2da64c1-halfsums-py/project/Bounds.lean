import Rows
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 8192
namespace Height73
theorem rank (w x y z : Nat) (dim : w+x+y+z=72) (det : x+2*y+3*z=108) :
    w ≤ 36 ∧ z ≤ 36 ∧ (w=36 ↔ z=36) := by omega

theorem deep (w x y z : Nat) (dim : w+x+y+z=72) (det : x+2*y+3*z=108)
    (miss : w+z<72) : w ≤ 35 ∧ z ≤ 35 := by omega

def diff (m h : Nat) :=
  let e := 2^m
  let n := 64*e
  let d := 2*(n-1)+n-n/(8*2^h)+h*7*n/16
  let x := 2*(e-1)+4*e*h
  let f := 2*(e-1)+e*h/2
  let ne := (d-x)/e-8*14
  let wf := (d-14)/8-8*f
  let a := ne/8
  let s := ne%8+1
  let t := (wf/8+f)/e
  decide ((ne+8*14)*e+x=d ∧ (wf+8*f)*8+14=d ∧
      a>1 ∧ s ≤ ne ∧ (ne-s)/8+1=a ∧ (ne+1-s)/8=a ∧
      e*s ≤ 14 ∧ t ≥ 2 ∧ 8*(min 3 t - 1) ≥ a)
theorem traceArithmetic : diff 1 0 = true ∧ diff 1 1 = true ∧ diff 2 1 = true :=
  by decide +kernel

def count (c : Caps) := (c.map Prod.snd).sum
def mass (c : Caps) := (c.map (fun p => p.1*p.2)).sum

def need : Caps → Nat → Nat
 | [], _ => 0
 | (e,n)::xs, j =>
   if j ≤ e*n then (j+e-1)/e else n+need xs (j-e*n)

def check (b k : Nat) (c : Caps) :=
  (List.range 72).all fun i =>
    let j := i+2
    let d := need c j
    let w := 2^d * 3^k
    decide (0 < d ∧ d ≤ count c ∧
     4 * b^j * 73^(73-j) < w^2 * j^j * (73-j)^(73-j))

def cRow (u : Row) :=
  if u.r = 0 then 9+64/2^u.m else
  if u.r = 1 then 9+8/2^u.m else 2+8/2^u.m

def regular (u : Row) :=
  decide (count u.points = cRow u ∧ count u.lines = cRow u ∧
          mass u.points = 73 ∧ mass u.lines = 73 ∧
          u.a + 2*(cRow u - 1 + 36) ≤ 304 ∧
          u.reduced = (if u.r = 2 ∧ u.m>0 then 35 else 27) ∧
          u.a + 2*(cRow u - 1 + u.reduced) ≤ 302 ∧
          u.H' ≤ 1755 ∧ u.k' ≤ 106 ∧ u.l' ≤ 129)

def limits (u : Row) (w b k l : Nat) :=
  let s := u.a + 2*(count u.points-1+w)
  decide (9541^72*73*2^s*157^32 < (1000*b)^72 ∧ b ≤ 1789 ∧
     k ≤ 107 ∧ l ≤ 129) && check b k u.points && check (2*b) l u.lines

theorem shape : rows.length = 11 ∧ rows.all regular = true ∧
    rows.map Row.a = [112,126,64,120,190,96,152,222,128,156,226] := by decide +kernel
theorem general :
    rows.all (fun u => limits u 36 u.H u.k u.l) = true := by decide +kernel
theorem refined :
    rows.all (fun u => limits u u.reduced u.H' u.k' u.l') = true := by decide +kernel

def dominates (u : Row) :=
  (List.range 72).all fun i =>
    let j := i+2
    decide (need [(32,2),(8,1),(1,1)] j ≤ need u.points j ∧
      need [(64,1),(4,2),(1,1)] j ≤ need u.lines j)
theorem uniform :
    rows.all dominates = true ∧
    check 1755 106 [(32,2),(8,1),(1,1)] = true ∧
    check 3510 129 [(64,1),(4,2),(1,1)] = true := by decide +kernel

theorem recover (a b M : Int) (pos : 0 < M)
    (lo : -M < 2*a) (hi : 2*a < M) (lo' : -M < 2*b) (hi' : 2*b < M)
    (dvd : M ∣ (a-b)) : a = b := by
  obtain ⟨k,h⟩ := dvd
  rcases Int.lt_trichotomy k 0 with l|e|g
  · have le := Int.mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (show 0 ≤ M by omega)
    rw [Int.mul_neg_one] at le
    omega
  · rw [e,Int.mul_zero] at h
    omega
  · have le := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (show 0 ≤ M by omega)
    rw [Int.mul_one] at le
    omega
#print axioms rank
#print axioms deep
#print axioms traceArithmetic
#print axioms shape
#print axioms general
#print axioms refined
#print axioms uniform
#print axioms recover
end Height73
