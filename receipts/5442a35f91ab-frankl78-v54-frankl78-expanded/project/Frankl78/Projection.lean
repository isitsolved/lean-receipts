import Frankl78.Foundations


namespace Frankl78
variable {α : Type*} [DecidableEq α]

def eraseCoordinate (F : Family α) (x : α) : Family α :=
  F.image (fun T => T.erase x)

/-- Erasure commutes with union, even when projection merges members. -/
theorem eraseCoordinate_UC {F : Family α} (hU : UC F) (x : α) :
    UC (eraseCoordinate F x) := by
  intro A hA B hB
  obtain ⟨P,hPF,hPA⟩ := Finset.mem_image.mp hA
  obtain ⟨Q,hQF,hQB⟩ := Finset.mem_image.mp hB
  apply Finset.mem_image.mpr
  refine ⟨P ∪ Q,hU P hPF Q hQF,?_⟩
  rw [← hPA, ← hQB]
  ext a
  by_cases ha : a = x
  · subst a
    simp
  · simp [Finset.mem_erase, Finset.mem_union, ha]

/-- Equal physical columns make erasure of one coordinate injective. -/
theorem erase_duplicate_inj {F : Family α} {x y : α} (hne : x ≠ y)
    (hcol : ∀ T ∈ F, x ∈ T ↔ y ∈ T) :
    ∀ A ∈ F, ∀ B ∈ F, A.erase x = B.erase x → A = B := by
  intro A hAF B hBF he
  ext a
  have hkeep : ∀ b : α, b ≠ x → (b ∈ A ↔ b ∈ B) := by
    intro b hb
    have h := Iff.of_eq (congrArg (fun S : Finset α => b ∈ S) he)
    simpa [Finset.mem_erase,hb] using h
  by_cases ha : a = x
  · subst a
    exact (hcol A hAF).trans ((hkeep y (Ne.symm hne)).trans (hcol B hBF).symm)
  · exact hkeep a ha

/-- No two members merge in duplicate-column erasure. -/
theorem erase_duplicate_card {F : Family α} {x y : α} (hne : x ≠ y)
    (hcol : ∀ T ∈ F, x ∈ T ↔ y ∈ T) : (eraseCoordinate F x).card = F.card := by
  apply Finset.card_image_of_injOn
  intro A hA B hB he
  exact erase_duplicate_inj hne hcol A hA B hB he

/-- Activity of every retained coordinate is exactly preserved. -/
theorem eraseCoordinate_active {F : Family α} {x a : α} :
    Active (eraseCoordinate F x) a ↔ a ≠ x ∧ Active F a := by
  constructor
  · rintro ⟨T,hT,ha⟩
    obtain ⟨S,hSF,hST⟩ := Finset.mem_image.mp hT
    rw [← hST] at ha
    have h := Finset.mem_erase.mp ha
    exact ⟨h.1,⟨S,hSF,h.2⟩⟩
  · rintro ⟨hn,S,hSF,ha⟩
    exact ⟨S.erase x, Finset.mem_image.mpr ⟨S,hSF,rfl⟩,Finset.mem_erase.mpr ⟨hn,ha⟩⟩

/-- For an unremoved coordinate, its projected column is the image of its
    original column; this identity holds without an injectivity assumption. -/
theorem eraseCoordinate_column {F : Family α} {x a : α} (ha : a ≠ x) :
    column (eraseCoordinate F x) a = (column F a).image (fun T => T.erase x) := by
  ext T
  constructor
  · intro hT
    have h := Finset.mem_filter.mp hT
    obtain ⟨S,hSF,hST⟩ := Finset.mem_image.mp h.1
    have hSa : a ∈ S := by
      have hh : a ∈ S.erase x := by simpa [hST] using h.2
      exact (Finset.mem_erase.mp hh).2
    exact Finset.mem_image.mpr ⟨S,Finset.mem_filter.mpr ⟨hSF,hSa⟩,hST⟩
  · intro hT
    obtain ⟨S,hS,hST⟩ := Finset.mem_image.mp hT
    have h := Finset.mem_filter.mp hS
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨S,h.1,hST⟩,?_⟩
    rw [← hST]
    exact Finset.mem_erase.mpr ⟨ha,h.2⟩

theorem erase_duplicate_freq {F : Family α} {x y a : α} (hne : x ≠ y)
    (hcol : ∀ T ∈ F, x ∈ T ↔ y ∈ T) (ha : a ≠ x) :
    freq (eraseCoordinate F x) a = freq F a := by
  unfold freq
  rw [eraseCoordinate_column ha]
  apply Finset.card_image_of_injOn
  intro A hA B hB he
  exact erase_duplicate_inj hne hcol A (Finset.mem_filter.mp hA).1
    B (Finset.mem_filter.mp hB).1 he

/-- Duplicate erasure is a strict counterexample of the same size, provided
    the deleted coordinate is active. The other copy ensures nontriviality. -/
theorem erase_duplicate_strict {F : Family α} {x y : α}
    (hS : StrictCounterexample F) (hx : Active F x) (hne : x ≠ y)
    (hcol : ∀ T ∈ F, x ∈ T ↔ y ∈ T) :
    StrictCounterexample (eraseCoordinate F x) := by
  obtain ⟨P,hPF,hxP⟩ := hx
  have hy : Active F y := ⟨P,hPF,(hcol P hPF).mp hxP⟩
  refine ⟨eraseCoordinate_UC hS.1 x,⟨y,eraseCoordinate_active.mpr ⟨Ne.symm hne,hy⟩⟩,?_⟩
  intro a ha
  obtain ⟨hne',ha'⟩ := eraseCoordinate_active.mp ha
  rw [erase_duplicate_freq hne hcol hne',erase_duplicate_card hne hcol]
  exact hS.2.2 a ha'

/-- Local consequence of minimum active support at fixed cardinality.
    The eventual existence proof for a lexicographic minimum is still open. -/
def SupportMinimal (F : Family α) : Prop :=
  ∀ G : Family α, StrictCounterexample G → G.card = F.card →
    (∀ a, Active G a → Active F a) → ∀ a, Active F a → Active G a

theorem no_duplicate_active_columns {F : Family α} (hS : StrictCounterexample F)
    (hM : SupportMinimal F) {x y : α} (hx : Active F x) (hne : x ≠ y) :
    column F x ≠ column F y := by
  intro he
  have hcol : ∀ T ∈ F, x ∈ T ↔ y ∈ T := by
    intro T hTF
    constructor
    · intro h
      have hT : T ∈ column F x := Finset.mem_filter.mpr ⟨hTF,h⟩
      rw [he] at hT
      exact (Finset.mem_filter.mp hT).2
    · intro h
      have hT : T ∈ column F y := Finset.mem_filter.mpr ⟨hTF,h⟩
      rw [← he] at hT
      exact (Finset.mem_filter.mp hT).2
  have hsub : ∀ a, Active (eraseCoordinate F x) a → Active F a := by
    intro a ha
    exact (eraseCoordinate_active.mp ha).2
  have hx' := hM (eraseCoordinate F x) (erase_duplicate_strict hS hx hne hcol)
    (erase_duplicate_card hne hcol) hsub x hx
  exact (eraseCoordinate_active.mp hx').1 rfl

#print axioms erase_duplicate_inj
#print axioms erase_duplicate_strict
#print axioms no_duplicate_active_columns
end Frankl78
