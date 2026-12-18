import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace Septic.Twist
variable {R : Type} [Lean.Grind.CommRing R]
def phi (z : R) := 1+z+z^2+z^3+z^4+z^5+z^6
def x (z : R) := z^3+z^5
def u (z : R) := z^5-z^3

theorem cycle (z : R) (h : phi z=0) :
    x z * (z^6+z^3) = -x z - 1 := by
  have H : x z * (z^6+z^3)+x z+1 =
      phi z*(1-z+z^3-z^4+z^5) := by unfold x phi; grind
  rw [h] at H
  grind

theorem twist (z : R) (h : z^7=1) :
    u z = (z^5+z^6)-(z^6+z^3) ∧ u (z^2) = z^3-z^6 ∧
    u (z^2) = x z * u z ∧ u z = -z * u (z^6) := by
  have r10 : z^10=z^3 := by
    have H : z^10=z^7*z^3 := by grind
    rw [H,h];grind
  have r19 : z^19=z^5 := by
    have H : z^19=z^7*z^7*z^5 := by grind
    rw [H,h]; grind
  have r31 : z^31=z^3 := by
    have H : z^31=z^7*z^7*z^7*z^7*z^3 := by grind
    rw [H,h]; grind
  unfold x u; grind

theorem nonzero (z : R) (h : z^7=1) (hp : z^2 ≠ 1) : u z ≠ 0 := by
  have H : (u z)*z^4 = z^7*(z^2-1) := by unfold u; grind
  intro hz
  rw [hz,h] at H
  grind

-- M(T)=S.  The scaled transformed branch factor equals the old one.
theorem pullback (a b U V T S : R) (hab : a*b = -a-1)
    (huv : V = a*U) (ht : T*S = -T-1) :
    T*(V*(S-b))=U*(T-a) := by
  have r : T*(V*(S-b))=U*(a*(T*S)-T*(a*b)) := by rw [huv];grind
  rw [r,ht,hab]
  grind

theorem thrice (T S P : R) (ht : T*S= -T-1) (hs : S*P= -S-1) :
    T*S*P=1 ∧ P*T= -P-1 := by
  have h : T*S*P=T*(-S-1) := by
    have h' : T*S*P=T*(S*P) := by grind
    rw [h',hs]
  grind

-- Coefficients multiply V_i by c_i T + d_i.
theorem coeff (T S a b : R) (ht : T*S = -T-1) :
    T*(a*S+b) = (b-a)*T-a := by
  have h : T*(a*S+b) = a*(T*S)+T*b := by grind
  rw [h,ht];grind

theorem invariants (a b c d e f : R) :
    (c=b-a ∧ d= -a ∧ e=d-c ∧ f= -c ∧ a=f-e ∧ b= -e) ↔
    (a+c+e=0 ∧ b= -e ∧ d= -a ∧ f= -c) := by grind

abbrev I := Fin 7
def height (i : I) := if i=0 then 0 else 3
def carries (i k : I) := ((List.finRange 7).map
  fun j => ((i*j).val+(k*j).val)/7).sum
theorem compatible : ∀ i k : I,
    height i + height k = carries i k + height (i+k) ∧
    ∀ j : I, i*(4*j)=4*i*j ∧ (4*i)*(4*(4*j))=i*j := by decide +kernel

theorem divisor : ∀ i : I, i ≠ 0 →
    ((List.finRange 7).filter fun j => (i*j).val ≥ 3).length = 4 ∧
    ((List.finRange 7).filter fun j => (i*j).val ≥ 5).length = 2 := by decide +kernel

theorem scalar : ∀ k : I, 4*k=0 → k=0 := by decide +kernel

#print axioms cycle
#print axioms twist
#print axioms nonzero
#print axioms pullback
#print axioms thrice
#print axioms coeff
#print axioms invariants
#print axioms compatible
#print axioms divisor
#print axioms scalar
end Septic.Twist
