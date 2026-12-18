import Std

/-! Arithmetic constraints for pullbacks with one involution and six sevens. -/
namespace SphereCount
set_option autoImplicit false
set_option maxHeartbeats 4000000

def Raw (a b c d : Nat) : Prop :=
  (a = 1 ∧ b = 1 ∧ c = 0 ∧ 9 ≤ d ∧ d ≤ 153 ∧ d % 6 = 3) ∨
  (a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 9) ∨
  (a = 2 ∧ b = 1 ∧ c = 0 ∧ d = 3) ∨
  (a = 2 ∧ b = 0 ∧ c = 0 ∧ 3 ≤ d ∧ d ≤ 17 ∧ d % 2 = 1) ∨
  (a = 3 ∧ b = 0 ∧ c = 0 ∧ d = 3) ∨
  (a = 6 ∧ b = 0 ∧ c = 0 ∧ d = 1)

theorem signature (a b c d : Nat)
    (ha : 1 ≤ a) (ha' : a ≤ 6) (hd : d % 2 = 1)
    (hb : b > 0 → d % 3 = 0) (hc : c > 0 → d % 9 = 0)
    (enough : 6 ≤ a*d) (positive : 189 < 108*a+84*b+112*c)
    (bound : d*(108*a+84*b+112*c-189) ≤ 459) : Raw a b c d := by
  let z := 108*a+84*b+112*c-189
  change d*z ≤ 459 at bound
  have aux (t : Nat) (ht : t ≤ d) : t*z ≤ 459 :=
    Nat.le_trans (Nat.mul_le_mul_right z ht) bound
  unfold Raw
  by_cases one : d = 1
  · rw [one, Nat.mul_one] at enough
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr (by omega)
  have f := aux 3 (by omega)
  unfold z at f
  by_cases C : c > 0
  · have g := aux 9 (by omega)
    unfold z at g
    have a1 : a = 1 := by omega
    have c1 : c = 1 := by omega
    have e : z = 31 := by unfold z; omega
    rw [e] at bound
    right; left; omega
  by_cases A : a = 1
  · rw [A, Nat.one_mul] at enough
    have g := aux 7 (by omega)
    unfold z at g
    have e : z = 3 := by unfold z; omega
    rw [e] at bound
    left; omega
  by_cases B : b > 0
  · have a2 : a = 2 := by omega
    have b1 : b = 1 := by omega
    have e : z = 111 := by unfold z; omega
    rw [e] at bound
    right; right; left; omega
  by_cases A' : a = 2
  · have e : z = 27 := by unfold z; omega
    rw [e] at bound
    right; right; right; left; omega
  have e : z = 135 := by unfold z; omega
  rw [e] at bound
  right; right; right; right; left; omega

-- For a fixed label each class occurs twice, so each signed residue pair
-- contributes at least twice its least positive representative.
theorem oneLabel (d a u v w t : Nat)
    (total : a*d = 2+4+6 + 5*u + 3*v + w + 7*t) : 12 ≤ a*d := by
  omega


-- Three fibres of degree three. No single class can occur three times.
def Cubic (r s t : Nat) : Prop := r + 2*s + 3*t = 3 ∧ r ≤ 2

theorem pairCubic (r s t r' s' t' : Nat)
    (f : Cubic r s t) (g : Cubic r' s' t') :
    r+s+t+r'+s'+t' ≤ 4 := by
  unfold Cubic at *
  omega

theorem cubic (r s t r' s' t' r'' s'' t'' : Nat)
    (f : Cubic r s t) (g : Cubic r' s' t') (h : Cubic r'' s'' t'')
    (total : r+s+t+r'+s'+t'+r''+s''+t''=6) :
    (r=1 ∧ s=1 ∧ t=0) ∧ (r'=1 ∧ s'=1 ∧ t'=0) ∧ (r''=1 ∧ s''=1 ∧ t''=0) := by
  unfold Cubic at *
  omega

-- Squaring rotates the three labels. Each profile (1,2) uses adjacent labels.
theorem distinctLabels (u v w : Nat)
    (x : u + w = 2) (y : v + u = 2) (z : w + v = 2) :
    u = 1 ∧ v = 1 ∧ w = 1 := by omega

-- Three (1,2) partitions already consume three units of the budget four.
theorem cubicInvolution (r s t extra : Nat)
    (degree : r + 2*s + 3*t = 3) (oddParts : r + t = 1)
    (budget : 3 + s + 2*t + extra = 4) :
    r = 1 ∧ s = 1 ∧ t = 0 ∧ extra = 0 := by omega

theorem remaining (a b c d : Nat) (raw : Raw a b c d)
    (triangle : a = 1 → b = 1 → c = 0 → False)
    (single : a = 1 → ∃ u v w t, a*d = 2+4+6 + 5*u + 3*v + w + 7*t)
    (doubleCubic : a = 2 → d = 3 → ∃ r s t r' s' t',
      Cubic r s t ∧ Cubic r' s' t' ∧ r+s+t+r'+s'+t'=6) :
    b = 0 ∧ c = 0 ∧
      ((a = 2 ∧ 5 ≤ d ∧ d ≤ 17 ∧ d % 2 = 1) ∨ (a = 3 ∧ d = 3) ∨
       (a = 6 ∧ d = 1)) := by
  rcases raw with h|h|h|h|h|h
  · exact False.elim (triangle h.1 h.2.1 h.2.2.1)
  · obtain ⟨u,v,w,t,e⟩ := single h.1
    have hh := oneLabel d a u v w t e
    rw [h.1, Nat.one_mul] at hh
    omega
  · obtain ⟨r,s,t,r',s',t',f,g,e⟩ := doubleCubic h.1 h.2.2.2
    have hh := pairCubic r s t r' s' t' f g
    omega
  · have ne : d ≠ 3 := by
      intro he
      obtain ⟨r,s,t,r',s',t',f,g,e⟩ := doubleCubic h.1 he
      have hh := pairCubic r s t r' s' t' f g
      omega
    obtain ⟨ha,hb,hc,lo,hi,odd⟩ := h
    have lower : 5 ≤ d := by omega
    exact ⟨hb, hc, Or.inl ⟨ha,lower,hi,odd⟩⟩
  · exact ⟨h.2.1, h.2.2.1, Or.inr (Or.inl ⟨h.1,h.2.2.2⟩)⟩
  · exact ⟨h.2.1, h.2.2.1, Or.inr (Or.inr ⟨h.1,h.2.2.2⟩)⟩

theorem seven (d : Nat) (sm : 3 ≤ d) (big : d ≤ 17) (odd : d % 2 = 1)
    (div : d % 7 = 0) : d = 7 := by omega

#print axioms signature
#print axioms oneLabel
#print axioms pairCubic
#print axioms cubic
#print axioms distinctLabels
#print axioms cubicInvolution
#print axioms remaining
#print axioms seven
end SphereCount
