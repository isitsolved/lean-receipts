import Std
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace EllipticMatch
variable {R : Type} [Lean.Grind.CommRing R]

def bc (m q s : R) := 32*m^3-108*s+36*q*m
def cc (m q s : R) := 4*m^2*q^2+4*q^3-108*s^2+72*q*m*s
def dc (q s : R) := 8*q^3*s
def Delta (a b : R) := -16*(4*a^3+27*b^2)
def D (m q s : R) := -4*q*(m^2+q)^2+4*m^3*s+36*m*q*s-27*s^2
def P (m q s : R) := 3*q^2-36*s*m+4*m^2*q
def I (m q s : R) := (bc m q s)^2+81*cc m q s
def J (m q s : R) :=
  2*(bc m q s)^3+243*bc m q s*cc m q s+27*729*dc q s
def disc (a b c d : R) :=
   b^2*c^2-4*a*c^3-4*b^3*d-27*a^2*d^2+18*a*b*c*d

theorem fibre (m q s t : R) :
   disc 1 q (-2*m*t) (-t*(t+2*s)) =
   t*(-27*t^3+bc m q s*t^2+cc m q s*t+dc q s) := by
  unfold disc bc cc dc
  grind

theorem factor (m q s : R) :
   disc (-27) (bc m q s) (cc m q s) (dc q s) = -64*D m q s*P m q s^3 := by
  unfold disc bc cc dc D P
  grind

theorem invariant (m q s : R) :
   4*I m q s^3-J m q s^2= -64*27*729*D m q s*P m q s^3 := by
  unfold I J bc cc dc D P
  grind

def F (a b r : R) := r^3+a*r+b
def k (a r : R) := 3*r^2+a
def Q (a b r : R) := 12*r*F a b r-k a r^2
def iStar (a b r : R) := I (k a r) (Q a b r) (8*F a b r^2)
def pStar (a b r : R) := P (k a r) (Q a b r) (8*F a b r^2)
theorem scaled (a b r : R) :
   D (k a r) (Q a b r) (8*F a b r^2)=4*F a b r^2*Delta a b := by
  unfold D Q k F Delta
  grind

theorem top (a b : R) :
   iStar a b 1 = -314928*a+314928*b+233280*a*b +
     a^2*(-874800-412128*b-857952*a-336096*a^2-416448*a*b-39024*a^3+
       295488*b^2-79056*a^2*b-39744*a*b^2+16*a^4) +
     b^2*(886464+1166400*a+746496*b+559872*a*b+186624*b^2) := by
  unfold iStar I bc cc Q k F
  grind

def count (a b : Int) : Nat :=
  ((List.range 49).filter (fun h => let r : Int := (h/7:Nat)
                                    let s : Int := (h%7:Nat)
                                    (F a b r-s^2)%7 == 0)).length

theorem models : ∀ i j : Fin 7, let a : Int := i.val
                                 let b : Int := j.val
                                 Delta a b % 7 ≠ 0 → count a b = 6 →
                                  (a=0 ∨ a=3 ∨ a=5 ∨ a=6) ∧ b=5 := by
  decide +kernel

theorem residues : ∀ i j : Fin 7, let a : Int := i.val
                                   let r : Int := j.val
                                   let f := F a 5 r
                                   let n := iStar a 5 r ^ 3
                                   let d := -729*1728*f^2*Delta a 5*pStar a 5 r ^ 3
                                   (a=0 ∨ a=3 ∨ a=5 ∨ a=6) → f^3 % 7 = 1 →
                                   d%7≠0 ∧ n%7≠0 ∧ (n-2*d)%7≠0 := by
  decide +kernel

def N (z : R) := z^3-3*z^2-9*z+3
def H (z : R) := z^3+13*z^2-9*z-13
theorem inner (z : R) :
   49*N z^2+6*N z*H z+9*H z^2=64*(z^2+3)^3 := by
  unfold N H
  grind
theorem special (z : R) :
   H (5+7*z) = 49*(8+28*z+28*z^2+7*z^3) := by
  unfold H
  grind

#print axioms fibre
#print axioms factor
#print axioms invariant
#print axioms scaled
#print axioms top
#print axioms models
#print axioms residues
#print axioms inner
#print axioms special
end EllipticMatch
