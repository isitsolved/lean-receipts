import Inner
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace InnerHurwitz.LocalImage
variable {K : Type} [Lean.Grind.CommRing K]

theorem difference (s : K) : N s-H s=16*(1-s^2) := by unfold N H; grind
theorem twoF (v : K) : F (1+16*v)=1024*(1+44*v+3424*v^2+75520*v^3+
    740096*v^4+2458624*v^5) := by unfold F; grind
theorem twoR (v : K) : R (1+16*v)=256*(1+30*v+300*v^2+784*v^3) :=
  by unfold R; grind
theorem twoD (v : K) : D (1+16*v)=524288*(-1-81*v+2*(1476*v^2+154416*v^3+
    5367168*v^4+105603840*v^5+1267746816*v^6+9028067328*v^7+
    34696101888*v^8+53971714048*v^9)) := by unfold D F R; grind
theorem square (a : K) : 1+16*(a+4*a^2)=(1+8*a)^2 := by grind

theorem seven (s : K) : 49*N s^2+6*N s*H s+9*H s^2=64*(s^2+3)^3 :=
  by unfold N H; grind
theorem denominator (b : K) : H (5+7*b)=49*(8+28*b+28*b^2+7*b^3) :=
  by unfold H; grind
theorem quadratic (a : K) :
    (1+7*a)^2-9*(1+7*a)-3366=7*(-482+7*(a^2-a)) := by grind
theorem orientation (A B : K) (h : A^3=B^2) :
    B^2=A*A^2 ∧ B^3=B*A^3 := by grind
theorem congruences :
    (∀ i : Fin 8, H (2*(i.val:Int)+1)%16=8) ∧
    (∀ i : Fin 7, N (i.val:Int)%7 ≠ 0 ∧ (H (i.val:Int)%7=0 ↔ i.val=5)) :=
  by decide +kernel

#print axioms difference
#print axioms twoF
#print axioms twoR
#print axioms twoD
#print axioms square
#print axioms seven
#print axioms denominator
#print axioms quadratic
#print axioms orientation
#print axioms congruences
end InnerHurwitz.LocalImage
