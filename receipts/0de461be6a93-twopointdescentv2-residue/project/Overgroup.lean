import Std
namespace Overgroup
set_option autoImplicit false

theorem smallIndex (m : Nat) (coarea : 6*m ≤ 42) : m < 9 := by omega

-- The local permutation image has order 504, whereas the ambient
-- projective reduction has order at least q*(q^2-1)/2.
theorem residue (q : Nat) (h : 8 ≤ q) (size : q*(q*q-1) ≤ 2*7*504)
    (emb : 504 ∣ q*(q*q-1)) : q=8 := by
  have bound : q ≤ 19 := by
    by_cases sm : q ≤ 19
    · exact sm
    · have m : 20 ≤ q := by omega
      have k : 400 ≤ q*q := Nat.mul_le_mul m m
      have t : 7980 ≤ q*(q*q-1) := Nat.mul_le_mul m (show 399 ≤ q*q-1 by omega)
      omega
  have casesQ : q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 := by omega
  rcases casesQ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert emb <;> decide

theorem onePlace (n : Nat) (diag : n ≤ 7*504) (full : 504*504 ≤ n) : False := by
  omega

variable {K : Type} [Lean.Grind.CommRing K]
theorem ends (a b c d t : K) (unit : a*d-b*(t*c) = 1) (zero : t=0) :
    a*d = 1 ∧ a*d-(t*b)*c=1 := by grind

theorem inverseRatio (a d ai di : K) (ha : a*ai=1) (hd : d*di=1) :
    (a*di)*(d*ai)=1 := by grind

-- Three distinct overgroups would have to be separated pairwise
-- at a single place and select distinct leaves there.
theorem atMostTwo {A P : Type} (R : A → P → Prop) (side : A → P → Bool)
    (unique : ∀ a v w, R a v → R a w → v=w)
    (sep : ∀ a b, a≠b → ∃ v, R a v ∧ R b v ∧ side a v ≠ side b v)
    (a b c : A) (ab : a≠b) (ac : a≠c) : b=c := by
  obtain ⟨v,av,bv,p⟩ := sep a b ab
  obtain ⟨w,aw,cw,q⟩ := sep a c ac
  obtain rfl := unique a v w av aw
  by_cases bc : b=c
  · exact bc
  obtain ⟨u,bu,_,s⟩ := sep b c bc
  obtain rfl := unique b v u bv bu
  cases h : side a v <;> cases k : side b v <;> cases l : side c v <;>
    simp_all

#print axioms smallIndex
#print axioms onePlace
#print axioms residue
#print axioms ends
#print axioms inverseRatio
#print axioms atMostTwo
end Overgroup
