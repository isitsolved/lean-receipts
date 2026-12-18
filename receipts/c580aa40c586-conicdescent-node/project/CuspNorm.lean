import Std
namespace CuspNorm
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable {K : Type} [Lean.Grind.CommRing K]
def g (t : K) := t^3-8*t^2+5*t+1
def a (t : K) := 35+231*t-322*t^2
def A (t : K) := -3+708*t-4998*t^2+10080*t^3-10185*t^4+5208*t^5-126*t^6-684*t^7-3*t^8
def B (t : K) := 2+1020*t-29262*t^2+160180*t^3-436116*t^4+632580*t^5-506478*t^6+263124*t^7-141996*t^8+75900*t^9-17910*t^10-1044*t^11+2*t^12
def R (t : K) := -11+4*t-4*t^2-46*t^3-8*t^4+32*t^5+25*t^6
def T (t : K) := -581964-3584343*t+502215*t^2

theorem node (t : K) (h : g t=0) :
    A t= -3*(a t)^2 ∧ B t=2*(a t)^3 ∧ a t= -7*(t^2-t+1)^2 := by
  unfold g at h
  unfold A B a
  grind

theorem avoidNode (t : K) (h : g t=0) :
    (R t-a t*(t+1)^2)*(30812+189782*t-26591*t^2)=12 := by
  unfold g at h
  unfold R a
  grind

theorem trace (t : K) (h : g t=0) :
    (R t-a t*(t+1)^2)*(T t-2)=12*a t*(t+1)^2 := by
  unfold g at h
  unfold R a T
  grind

theorem edge (r a w : K) (h : (r-a)*(w-2)=12*a) :
    (r-a)*(2*w+5)=3*(3*r+5*a) := by grind

theorem orders (k m n i : Int) (pos : k>0) (once : k≤1 ∨ m≤1)
    (close : 3*m>7*k) (ord : n=3*i-28*k) : k=1 ∧ n%3=2 := by omega

theorem infinity (k m n i : Int) (pos : k>0) (once : k≤1 ∨ m≤1)
    (close : 3*m>k) (ord : n=3*i-4*k)
    (initial : m<k → i=m+k) : (k=1 ∧ n%3=2) ∨ (k=2 ∧ n=1) := by
  by_cases hk : k=1
  · left; omega
  · right
    have x := initial (by omega)
    omega

#print axioms node
#print axioms avoidNode
#print axioms trace
#print axioms edge
#print axioms orders
#print axioms infinity
end CuspNorm
