import Std
namespace CyclotomicBounds
set_option maxHeartbeats 2500000
-- n=p−1. The sum of the absolute values is 2*d.
theorem large (p n d r : Nat) (hp : 13 ≤ p) (hn : n+1=p)
    (low : n*(p+1) + 4*(p*r) ≤ 8*d)
    (high : d+4 ≤ 2*(n+r)) : False := by
  have a : 13*r ≤ p*r := Nat.mul_le_mul_right r hp
  have b : n*14 ≤ n*(p+1) := Nat.mul_le_mul_left n (by omega)
  have c : n*16 ≤ n*(p+1) → False := by omega
  by_cases h : 15 ≤ p
  · exact c (Nat.mul_le_mul_left n (by omega))
  · omega

theorem eleven (d r e1 e2 e3 e4 e5 f1 f2 f3 f4 f5 : Nat)
    (budget : 30+11*r+9*(e1+f1)+7*(e2+f2)+5*(e3+f3)+3*(e4+f4)+e5+f5 ≤ 2*d)
    (hi : d ≤ 16+2*r) (ev : d%2=0)
    (exactCost : r=0 → 2*d = 30+9*(e1+f1)+7*(e2+f2)+5*(e3+f3)+3*(e4+f4)+e5+f5)
    (balance : r=0 → e1+e2+e3+e4+e5=f1+f2+f3+f4+f5) :
    r=0 ∧ d=16 ∧ e1+f1+e2+f2+e3+f3+e4+f4=0 ∧ e5=1 ∧ f5=1 := by
  have h : r=0 := by omega
  have hd : d=16 := by omega
  have small : e1+f1+e2+f2+e3+f3+e4+f4=0 := by omega
  specialize exactCost h
  specialize balance h
  omega

theorem seven (d r : Nat) (low : 12+7*r ≤ 2*d)
    (high : d ≤ 8+2*r) (ev : d%2=0) :
    (r=0 ∧ (d=6 ∨ d=8)) ∨ (r=1 ∧ d=10) := by omega

-- e,f count the shifts by −7,+7 from the signed representatives.
theorem profiles (d r e1 e2 e3 f1 f2 f3 : Nat)
    (hi : d ≤ 8+2*r) (ev : d%2=0)
    (cost : 2*d = 12+7*r+5*(e1+f1)+3*(e2+f2)+e3+f3)
    (bal : e1+e2+e3+r=f1+f2+f3 ∨ e1+e2+e3=f1+f2+f3+r)
    (e : e3 ≤ 1) (f : f3 ≤ 1) :
    e1+f1=0 ∧
    ((d=6 ∧ r=0 ∧ e2+f2+e3+f3=0) ∨
     (d=8 ∧ r=0 ∧ ((e2=1 ∧ f3=1 ∧ e3+f2=0) ∨ (f2=1 ∧ e3=1 ∧ f3+e2=0))) ∨
     (d=10 ∧ r=1 ∧ e2+f2=0 ∧ e3+f3=1)) := by
  have hr : r ≤ 1 := by omega
  have he : e1+f1=0 := by omega
  have ht : e2+f2 ≤ 1 := by omega
  omega

abbrev R := Fin 11
def val (s : Nat) (i : R) : R := (i^9)^s
def V (s : Nat) (i : R) : R := (val s i - 1) * (val s i - val s 3)
theorem distinct : ∀ s ∈ [1,3,7,9], V s 10 ≠ 0 ∧ V s 9 ≠ 0 ∧
    ∀ q : R, V s 10 ≠ q*q*V s 9 := by decide +kernel
theorem paired : ∀ s ∈ [2,4,6,8], val s 10 = 1 ∧ val s 3 ≠ 1 ∧
    V s 9 ≠ 0 := by decide +kernel
theorem clusters : ∀ i ∈ ([1,3,4,9,5] : List R),
    val 5 i = 1 ∧ val 5 (-i) = -1 := by decide +kernel

-- Even divisor on the curve forces parity constant around every regular orbit.
theorem orbitParity {p : Nat} (b m : Nat) (v : Fin p → Nat) (h : ∀ i, (b+m*v i)%2=0)
    (hm : m%2=1) (i j : Fin p) : v i%2=v j%2 := by
  have hi := h i
  have hj := h j
  rw [Nat.add_mod, Nat.mul_mod, hm] at hi hj
  omega
#print axioms large
#print axioms eleven
#print axioms seven
#print axioms profiles
#print axioms distinct
#print axioms paired
#print axioms clusters
#print axioms orbitParity
end CyclotomicBounds
