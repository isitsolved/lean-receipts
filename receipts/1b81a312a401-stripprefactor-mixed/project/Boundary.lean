import Std
set_option autoImplicit false
namespace Strip

-- The two boundary differences commute on the cumulative array.
def e (t : Rat) (P : Nat → Nat → Rat) (i j : Nat) :=
 t - P (i+1) j + P i j
def w (P : Nat → Nat → Rat) (i j : Nat) :=
 P (i+1) j + P i (j+1) - P (i+1) (j+1) - P i j
theorem mixed (t : Rat) (P : Nat → Nat → Rat) (i j : Nat) :
 e t P i (j+1) - e t P i j = w P i j := by
 unfold e w
 grind

theorem telescope (t : Rat) (P : Nat → Nat → Rat) (i j : Nat) :
 e t P i j = e t P i 0 + ((List.range j).map (w P i)).sum := by
 induction j with
 | zero => simp; grind
 | succ j ih =>
   have h := mixed t P i j
   rw [List.range_succ, List.map_append, List.sum_append]
   simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
   grind

-- Linear cancellation for arbitrary additive weighted compatibility.
-- Z = S + M Z - d W with total d, L X = M X - (total X)W.
theorem cancelRank {V : Type} [Add V] [Sub V] [SMul Rat V]
    (M : V → V) (total : V → Rat) (S Z W : V) (d : Rat)
    (ht : total Z = d) (hz : Z = S + M Z - d • W) :
    Z = S + M Z - total Z • W := by rw [ht]; exact hz

-- Recover the response to a boundary source by subtracting the
-- full-interval column. The additivity laws are explicit hypotheses.
theorem recover {V : Type} [Sub V] [SMul Rat V]
    (F : V → V) (sum : V → Rat)
    (sub : ∀ (a b : V) (t : Rat), F (a - t • b) = F a - t • F b)
    (lin : ∀ (a b : V) (t : Rat), sum (a - t • b) = sum a - t * sum b)
    (Z W Y S : V) (a : Rat) (eq : F Z - a • W = S)
    (hy : F Y = W) (ha : sum Z = a) :
    F (Z - a • Y) = S ∧ sum (Z - a • Y) = a * (1 - sum Y) := by
 rw [sub,hy,lin,ha]; exact ⟨eq,by grind⟩

-- Error from two consecutive iterations. If the two-step map
-- contracts by 1/2 and the first map has norm <= 3/2, five
-- times the one-step defect bounds the full error.
theorem defect (err first residual : Rat)
    (h : err ≤ residual + first)
    (j : 2*first ≤ 3*residual + err) :
    err ≤ 5*residual := by grind

-- Positive triangular update for a pair of boundary sources
-- of unit weight. The returned full-height mass is A.
theorem response (u y A : Rat) (p : 0 < u) (l : u ≤ y)
    (eq : u*A = 2*y) : 2 ≤ A := by
 apply Classical.byContradiction
 intro h
 have ne : 0 < u*(2-A) := Rat.mul_pos p (by grind)
 grind

-- Reconstruct the four-term scalar top recursion.
theorem edge (r a b c d e y z : Rat)
    (hy : y = (r+2)*c-d-e)
    (hz : z = (r+1)*b-2*c-d)
    (he : r^2*a = 2*(r*(b+c)+y+z)) :
    r^2*a = 2*((2*r+1)*b+2*r*c-2*d-e) := by grind

theorem positiveEdge (r a b c y z : Rat)
    (p : 0 < r) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (he : r^2*a = 2*(r*(b+c)+y+z)) :
    0 ≤ r*a-2*(b+c) := by
 apply Classical.byContradiction
 intro h
 have hn := Rat.mul_pos p (show 0 < 2*(b+c)-r*a by grind)
 grind

-- Coefficients in a formal power series through order two.
open Lean.Grind
variable {R : Type} [Field R] [IsCharP R 0]
structure Jet (R : Type) where
 c0 : R
 c1 : R
 c2 : R
 deriving DecidableEq

def prod (a b : Jet R) : Jet R :=
 ⟨a.c0*b.c0,a.c0*b.c1+a.c1*b.c0,a.c0*b.c2+a.c1*b.c1+a.c2*b.c0⟩
def oneStep (i v w : R) : Jet R :=
 ⟨1,v,w+v^2/2+i/2⟩
def embed : Nat → R
 | 0 => 0
 | n+1 => embed n + 1
def steps (n : Nat) (v w : R) : Jet R :=
 match n with
 | 0 => ⟨1,0,0⟩
 | m+1 => prod (steps m v w) (oneStep (embed m) v w)

theorem productExpansion (n : Nat) (v w : R) :
    let k : R := embed n
    steps n v w = ⟨1,k*v,k*w+(k*v)^2/2+k*(k-1)/4⟩ := by
 induction n with
 | zero => simp [steps,embed]; all_goals grind
 | succ n ih =>
   simp only [steps,ih,oneStep,prod]
   simp only [embed]
   congr 1 <;> grind

-- Coefficient tests for b_(r+1)/b_r = a sqrt(r) exp(v/sqrt(r)+w/r).
theorem matching (a c v w : R)
    (ha : a^2=c) (hc : 2*c^2-4*c+1=0)
    (hv : 2*a*v = -1) (hw : 4*(1-c)*w=3*c-2) :
    2*c-c^2=1/2 ∧
    2*a+4*c*v-2*a*c-4*c^2*v=0 ∧
    2*a*v + 2*c*(steps 2 v w).c2 - 6*a*c*v - c^2*(steps 4 v w).c2 = 0 := by
 have hv2 : 4*c*v^2 = 1 := by
   have h2 : (2*a*v)^2 = (-1 : R)^2 := by rw [hv]
   grind
 simp only [productExpansion,embed]
 constructor
 · grind
 constructor
 · grind
 · grind

theorem exponent (s c w : R) (hs : s^2=2) (hc : 2*c=2-s)
    (hw : 4*(1-c)*w=3*c-2) :
    -2 - (w-1/4) = -1-s/4 := by grind
theorem airy (c a d w : R) (hc : 2*c^2-4*c+1=0)
    (ha : a^2=2*c^2) (hd : d^2=a^2*(1-c))
    (hw : 8*d*w=4*c^2+2-4*c) :
    (3*w)^2/(3/2)^3 = (2-2*c)/3 := by grind

theorem terminal (b c d e y z : R)
    (hy : y=2*c-d-e) (hz : z=b-2*c-d) : y+z=b-2*d-e := by grind

theorem sourceMass (Q phi A Rsum : R)
    (hq : Q*(1-A)=phi) (hr : Rsum=A*Q) : Q=phi+Rsum := by grind
end Strip
#print axioms Strip.mixed
#print axioms Strip.telescope
#print axioms Strip.cancelRank
#print axioms Strip.recover
#print axioms Strip.defect
#print axioms Strip.response
#print axioms Strip.edge
#print axioms Strip.positiveEdge
#print axioms Strip.productExpansion
#print axioms Strip.matching
#print axioms Strip.exponent
#print axioms Strip.airy
#print axioms Strip.terminal
#print axioms Strip.sourceMass
