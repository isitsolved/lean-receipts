import Std
namespace Conic
set_option autoImplicit false

-- Burnside bounds. Each c_i counts cycles on one transversal orbit.
theorem transversal (d c₀ c₁ cInf : Nat) (size : 3^17 ≤ d)
    (zero : 3*c₀ = d) (one : 2*c₁ ≤ d + 3^9)
    (inf : 126*cInf ≤ d + 3^17 + 124*3^12) :
    c₀+c₁+cInf < d := by omega

def deficit (e : Nat) : Nat :=
  (2 - Nat.gcd e 2) + (7 - Nat.gcd e 7) + (9 - Nat.gcd e 9)

theorem basic :
    deficit 1 = 15 ∧ deficit 5 = 15 ∧
    deficit 2 = 14 ∧ deficit 3 = 13 ∧ deficit 4 = 14 ∧ deficit 7 = 9 := by decide

def dt := 2*deficit 1 + deficit 5 + 2*deficit 2 + 7*deficit 4 + 3*deficit 7 + 48*deficit 3
def dh := 4*deficit 1 + 2*deficit 5 + 16*deficit 4 + 6*deficit 7 + 96*deficit 3
theorem genera :
    dt+2=2*394+36 ∧ 3*dt+2=2*1180+108 ∧
    dh+2=2*791+36 ∧ 3*dh+2=2*2371+108 := by decide

theorem multiples (g G R Q : Nat)
    (four : 60 ≤ R) (three : 3*R ≤ Q)
    (ra : R+2 = 2*g + 36) (ri : Q+2 = 2*G + 108) :
    13 ≤ g ∧ 37 ≤ G := by omega

theorem powers (i : Nat) (low : 1 ≤ i) (high : i < 126) (h : i ≠ 63) :
    Nat.gcd i 2 + Nat.gcd i 7 + Nat.gcd i 9 ≤ 12 := by
  have H : ∀ j : Fin 126, j.val ≠ 0 → j.val ≠ 63 →
      Nat.gcd j.val 2 + Nat.gcd j.val 7 + Nat.gcd j.val 9 ≤ 12 := by decide +kernel
  exact H ⟨i,high⟩ (show i ≠ 0 by omega) h

#print axioms transversal
#print axioms basic
#print axioms genera
#print axioms multiples
#print axioms powers
end Conic

