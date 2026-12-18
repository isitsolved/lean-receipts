import Std
namespace MatchUnit
set_option autoImplicit false
set_option maxHeartbeats 5000000
variable {K : Type} [Lean.Grind.CommRing K]
def g (t : K) := t^3-8*t^2+5*t+1
def a (t : K) := -3+708*t-4998*t^2+10080*t^3-10185*t^4+5208*t^5-126*t^6-684*t^7-3*t^8
theorem velu (t : K) :
    let c := t*(t-1)
    let b := t*c
    let d := (1-c)^2-4*b
    let s := -72*(1-c)*b-3*d^2
    a t = s-5*(6*d^2+6*(12*b+d)^2+6*(12*c+d)^2+6*s) := by
  unfold a
  grind

theorem bezout (t : K) :
    a t * (1710+3005*t-444*t^2) + 3*7^6 =
      g t * (347817-537420*t-948072*t^2+1996641*t^3-1937199*t^4+431430*t^5+305337*t^6+1332*t^7) := by
  unfold a g
  grind

def j (k : K) := 559872+8398080*k+35831808*k^2+47775744*k^3
theorem first (k : K) (h : 3*k+1=0) : 27*j k = -746496 := by
  unfold j
  grind
theorem second (k : K) (h : 4*k+1=0) : 64*j k = -2985984 := by
  unfold j
  grind
theorem root (x : K) (h : x= -3) :
    2401*x^5-441*x^4-3366*x^3+2430*x^2-2187*x+2187 = -497664 ∧
    49*x^2+6*x+9=432 := by grind
#print axioms velu
#print axioms bezout
#print axioms first
#print axioms second
#print axioms root
end MatchUnit
