import SignedExamples

namespace SignedExample

/-- A vertex bijection and vertex switches transport every edge sign.
A true sign is negative and a true switch reverses all incident edge signs. -/
def SwitchingIso (s t : Signing) : Prop :=
  ∃ π : Equiv.Perm V, ∃ flip : V → Bool,
    ∀ a b, a ≠ b → t (π a) (π b) = (s a b ^^ flip a ^^ flip b)

/-- Parity of the number of negative edges of an ordered triangle. -/
def negativeTriple (s : Signing) (a b c : V) : Bool :=
  s a b ^^ s b c ^^ s c a

theorem switch_preserves_triple {s t : Signing} {π : Equiv.Perm V} {flip : V → Bool}
    (h : ∀ a b, a ≠ b → t (π a) (π b) = (s a b ^^ flip a ^^ flip b))
    {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    negativeTriple t (π a) (π b) (π c) = negativeTriple s a b c := by
  unfold negativeTriple
  rw [h _ _ hab, h _ _ hbc, h _ _ hca]
  cases s a b <;> cases s b c <;> cases s c a <;>
    cases flip a <;> cases flip b <;> cases flip c <;> rfl

private theorem first_has_witness :
    ∀ a b : V, a ≠ b → ∃ c : V, b ≠ c ∧ c ≠ a ∧ negativeTriple first a b c = true := by
  decide +kernel

private theorem second_twin_pair :
    ∀ c : V, (2 : V) ≠ c → (3 : V) ≠ c → negativeTriple second 2 3 c = false := by
  decide +kernel

theorem first_not_switchingIso_second : ¬ SwitchingIso first second := by
  rintro ⟨π, flip, h⟩
  let a := π.symm 2
  let b := π.symm 3
  have hab : a ≠ b := π.symm.injective.ne (by decide)
  obtain ⟨c, hbc, hca, hc⟩ := first_has_witness a b hab
  have transported := switch_preserves_triple h hab hbc hca
  have ht : negativeTriple second 2 3 (π c) = true := by
    simpa [a, b, hc] using transported.trans hc
  have h2 : (2 : V) ≠ π c := by simpa [a] using π.injective.ne hca.symm
  have h3 : (3 : V) ≠ π c := by simpa [b] using π.injective.ne hbc
  rw [second_twin_pair _ h2 h3] at ht
  contradiction

#print axioms first_not_switchingIso_second
end SignedExample
