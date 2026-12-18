import Std
namespace NineNorm
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def L (a b : Int) := a^3+9*a^2*b-9*a*b^2-9*b^3
def N (a b : Int) := a^3-3*a^2*b-9*a*b^2+3*b^3

theorem norm (a b : Int) : (L a b)^2 + 3*(N a b)^2 = 4*(a^2+3*b^2)^3 := by
  unfold L N; grind

theorem fermatForm (a b c d : Int) (h : L a b = d*c^3) :
    (L a b + N a b)^3 + (L a b - N a b)^3 = d*(2*c*(a^2+3*b^2))^3 := by
  calc
    _ = 2*L a b*((L a b)^2+3*(N a b)^2) := by grind
    _ = _ := by rw [norm, h]; grind

private def C (m a b : Int) := a%m=b%m
private theorem plus {m a b c d : Int} (h : C m a c) (k : C m b d) : C m (a+b) (c+d) := by
  unfold C at *
  rw [Int.add_emod a, Int.add_emod c,h,k]
private theorem minus {m a b c d : Int} (h : C m a c) (k : C m b d) : C m (a-b) (c-d) := by
  unfold C at *
  rw [Int.sub_emod a, Int.sub_emod c,h,k]
private theorem times {m a b c d : Int} (h : C m a c) (k : C m b d) : C m (a*b) (c*d) := by
  unfold C at *
  rw [Int.mul_emod a, Int.mul_emod c,h,k]
private theorem power {m a b : Int} {n : Nat} (h : C m a b) : C m (a^n) (b^n) := by
  induction n with
  | zero => rw [Int.pow_zero, Int.pow_zero]; rfl
  | succ n ih =>
    rw [Int.pow_succ,Int.pow_succ]
    exact times ih h

private theorem cong {m a b : Int} : C m (L a b) (L (a%m) (b%m)) ∧ C m (N a b) (N (a%m) (b%m)) := by
  have ha : C m a (a%m) := by unfold C; rw [Int.emod_emod]
  have hb : C m b (b%m) := by unfold C; rw [Int.emod_emod]
  unfold L N
  constructor <;> repeat' first | assumption | rfl | apply minus | apply plus | apply times | apply power

theorem plusFive : ∀ i j : Fin 5,
    let a : Int := i.val
    let b : Int := j.val
    (a ≠ 0 ∨ b ≠ 0) → (L a b+N a b)%5≠0 := by decide +kernel

theorem unitClass (a b c : Int) (prim : a%5 ≠ 0 ∨ b%5 ≠ 0)
    (h : L a b = c^3) (nz : 2*c*(a^2+3*b^2)≠0)
    (flt : ∀ x y z : Int, x^3+y^3=z^3 → x=0 ∨ y=0 ∨ z=0) :
    b=0 ∨ a=b ∨ a= -b := by
  let i : Fin 5 := ⟨(a%5).toNat, by omega⟩
  let j : Fin 5 := ⟨(b%5).toNat, by omega⟩
  have hi : (i.val : Int) = a%5 := by dsimp [i]; omega
  have hj : (j.val : Int) = b%5 := by dsimp [j]; omega
  have table := plusFive i j (by omega)
  rw [hi,hj] at table
  obtain ⟨p,q⟩ := cong (m:=5) (a:=a) (b:=b)
  have hc := plus p q
  unfold C at hc
  have z := fermatForm a b c 1 (by simpa using h)
  rw [Int.one_mul] at z
  rcases flt _ _ _ z with e | e | e
  · rw [e] at hc; omega
  · have t : 12*b*(a-b)*(a+b) = L a b-N a b := by unfold L N; grind
    rw [e] at t
    simp only [Int.mul_eq_zero] at t
    omega
  · contradiction

theorem nineResidue : ∀ i j k : Fin 7,
    let a : Int := i.val
    let b : Int := j.val
    let c : Int := k.val
    (a ≠ 0 ∨ b ≠ 0) → (L a b)%7=(9*c^3)%7 →
    b≠0 ∧ (a=0 ∨ a=(3*b)%7 ∨ a=(4*b)%7 ∨ a=(5*b)%7) := by decide +kernel

theorem sevenClass (a b c : Int) (prim : a%7≠0 ∨ b%7≠0) (h : L a b=9*c^3) :
    b%7≠0 ∧ (a%7=0 ∨ a%7=(3*(b%7))%7 ∨ a%7=(4*(b%7))%7 ∨ a%7=(5*(b%7))%7) := by
  let i : Fin 7 := ⟨(a%7).toNat, by omega⟩
  let j : Fin 7 := ⟨(b%7).toNat, by omega⟩
  let k : Fin 7 := ⟨(c%7).toNat, by omega⟩
  have hi : (i.val : Int) = a%7 := by dsimp [i]; omega
  have hj : (j.val : Int) = b%7 := by dsimp [j]; omega
  have hk : (k.val : Int) = c%7 := by dsimp [k]; omega
  have tab := nineResidue i j k (by omega)
  rw [hi,hj,hk] at tab
  have z := (cong (m:=7) (a:=a) (b:=b)).1
  have q : C 7 (9*c^3) (9*(c%7)^3) := by
    apply times rfl; apply power; unfold C; rw [Int.emod_emod]
  unfold C at z q
  rw [h] at z
  exact tab (z.symm.trans q)

theorem threeClass (a b c : Int) (h : L a b=9*c^3) : a%3=0 := by
  have z := (cong (m:=3) (a:=a) (b:=b)).1
  unfold C at z
  rw [h,Int.mul_emod] at z
  have i : a%3=0 ∨ a%3=1 ∨ a%3=2 := by omega
  have j : b%3=0 ∨ b%3=1 ∨ b%3=2 := by omega
  rcases i with t|t|t <;> rcases j with u|u|u <;> simp [u,t,L] at z ⊢

#print axioms norm
#print axioms fermatForm
#print axioms plusFive
#print axioms unitClass
#print axioms nineResidue
#print axioms sevenClass
#print axioms threeClass
end NineNorm
