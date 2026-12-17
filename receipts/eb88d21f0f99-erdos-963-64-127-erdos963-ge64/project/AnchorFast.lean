import TripleRule
namespace H17Proof

/-- Check the distance from zero of every nonzero difference of the three
singleton counts. A signed difference of the anchor count has size at most 3. -/
def fastAnchor (y z w : ℕ) : Bool :=
  digits.all fun a => digits.all fun b => digits.all fun c =>
    let d := (a*y+b*z+c*w + 128 - (y+z+w)%128)%128
    (a == 1 && b == 1 && c == 1) || (4 ≤ d && d ≤ 124)

theorem fastAnchor_sound (y z w : ℕ) (ok : fastAnchor y z w = true) :
    pass3111 1 y z w = true := by
  unfold fastAnchor at ok
  simp only [List.all_eq_true] at ok
  unfold pass3111
  simp only [List.all_eq_true]
  intro k hk a ha b hb c hc
  let s := a*y+b*z+c*w
  let t := y+z+w
  have big : t%128 ≤ s + 128 := by omega
  have less := List.mem_range.mp hk
  simp only [Nat.mul_one, Bool.or_eq_true, bne_iff_ne, Bool.and_eq_true, beq_iff_eq]
  by_cases e : (k + a*y + b*z + c*w)%128 = (3+y+z+w)%128
  · right
    specialize ok a ha b hb c hc
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    rcases ok with ⟨⟨ha',hb'⟩,hc'⟩ | ⟨l,h⟩
    · subst a; subst b; subst c
      simp only [Nat.one_mul] at e
      exact ⟨⟨⟨by omega,rfl⟩,rfl⟩,rfl⟩
    · change 4 ≤ (s+128-t%128)%128 at l
      change (s+128-t%128)%128 ≤ 124 at h
      exfalso
      omega
  · exact Or.inl e
#print axioms fastAnchor_sound
end H17Proof

