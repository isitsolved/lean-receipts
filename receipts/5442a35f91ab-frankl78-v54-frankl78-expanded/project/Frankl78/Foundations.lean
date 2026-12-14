import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.IntervalCases

-- Mathlib v4.19 calls this partition lemma filter_card_add_filter_neg_card_eq_card.
alias Finset.card_filter_add_card_filter_not := Finset.filter_card_add_filter_neg_card_eq_card


/-! First formalization draft of the foundations of Wang, Frankl78 v21.
    All finite families are Finsets of Finsets, so members are distinct. -/

namespace Frankl78

variable {α : Type*} [DecidableEq α]

abbrev Family (α : Type*) := Finset (Finset α)

def UC (F : Family α) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

def Active (F : Family α) (x : α) : Prop :=
  ∃ A ∈ F, x ∈ A

def HasNonemptyMember (F : Family α) : Prop :=
  ∃ x, Active F x

def column (F : Family α) (x : α) : Family α :=
  F.filter (fun A => x ∈ A)

def freq (F : Family α) (x : α) : ℕ := (column F x).card

def HalfPoint (F : Family α) : Prop :=
  ∃ x, Active F x ∧ F.card ≤ 2 * freq F x

def StrictCounterexample (F : Family α) : Prop :=
  UC F ∧ HasNonemptyMember F ∧ ∀ x, Active F x → 2 * freq F x < F.card

def CardMinimal (F : Family α) : Prop :=
  StrictCounterexample F ∧
    ∀ G : Family α, G.card < F.card → ¬ StrictCounterexample G

/-- The exact target of v21 Theorem 1.1. This is a proposition, NOT a proof. -/
def Target78 (α : Type*) [DecidableEq α] : Prop :=
  ∀ F : Family α, UC F → HasNonemptyMember F → F.card ≤ 78 → HalfPoint F

theorem freq_mono {F G : Family α} (h : F ⊆ G) (x : α) :
    freq F x ≤ freq G x := by
  apply Finset.card_le_card
  intro A hA
  have hh := Finset.mem_filter.mp hA
  exact Finset.mem_filter.mpr ⟨h hh.1, hh.2⟩

theorem freq_pos_of_active {F : Family α} {x : α} (hx : Active F x) :
    0 < freq F x := by
  obtain ⟨A, hA, hxA⟩ := hx
  exact Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hxA⟩⟩

theorem freq_eq_zero_of_not_active {F : Family α} {x : α}
    (hx : ¬ Active F x) : freq F x = 0 := by
  have he : column F x = ∅ := by
    ext A
    constructor
    · intro hA
      have h := Finset.mem_filter.mp hA
      exact False.elim (hx ⟨A, h.1, h.2⟩)
    · intro hA
      simp at hA
  simp [freq, he]

/-- A nontrivial UC family with no strict-counterexample frequency pattern has a half point. -/
theorem half_of_not_strict {F : Family α} (hU : UC F)
    (hN : HasNonemptyMember F) (h : ¬ StrictCounterexample F) : HalfPoint F := by
  classical
  by_contra hn
  apply h
  refine ⟨hU, hN, ?_⟩
  intro x hx
  by_contra hh
  exact hn ⟨x, hx, Nat.le_of_not_gt hh⟩

/-- Lemma 2.2, singleton case, via an explicit injection. -/
theorem singleton_half {F : Family α} {x : α} (hU : UC F)
    (hs : ({x} : Finset α) ∈ F) : HalfPoint F := by
  classical
  let N := F.filter (fun A => x ∉ A)
  let P := column F x
  have hle : N.card ≤ P.card := by
    apply Finset.card_le_card_of_injOn (fun A : Finset α => insert x A)
    · intro A hA
      have hh : A ∈ F ∧ x ∉ A := Finset.mem_filter.mp hA
      have hu : A ∪ ({x} : Finset α) ∈ F := hU A hh.1 {x} hs
      apply Finset.mem_filter.mpr
      constructor
      · have he : A ∪ ({x} : Finset α) = insert x A := by
          ext z
          simp [Finset.mem_union, or_comm]
        rw [← he]
        exact hu
      · simp
    · intro A hA B hB hEq
      have ha : x ∉ A := (Finset.mem_filter.mp hA).2
      have hb : x ∉ B := (Finset.mem_filter.mp hB).2
      have he := congrArg (fun T : Finset α => T.erase x) hEq
      simpa [ha, hb] using he
  have hsum : P.card + N.card = F.card :=
    Finset.card_filter_add_card_filter_not (s := F) (fun A => x ∈ A)
  refine ⟨x, ⟨{x}, hs, by simp⟩, ?_⟩
  change F.card ≤ 2 * P.card
  omega

/-- Lemma 2.2, two-element member. The injection sends the neither fibre
    to the both fibre; inclusion-exclusion then yields a half point. -/
theorem pair_half {F : Family α} {x y : α} (hU : UC F)
    (hs : ({x, y} : Finset α) ∈ F) : HalfPoint F := by
  classical
  let X := column F x
  let Y := column F y
  let N := F.filter (fun A => x ∉ A ∧ y ∉ A)
  have hle : N.card ≤ (X ∩ Y).card := by
    apply Finset.card_le_card_of_injOn (fun A : Finset α => A ∪ {x, y})
    · intro A hA
      have ha : A ∈ F ∧ x ∉ A ∧ y ∉ A := Finset.mem_filter.mp hA
      have hu := hU A ha.1 {x, y} hs
      apply Finset.mem_inter.mpr
      constructor <;> apply Finset.mem_filter.mpr <;> exact ⟨hu, by simp⟩
    · intro A hA B hB he
      have ha : x ∉ A ∧ y ∉ A := (Finset.mem_filter.mp hA).2
      have hb : x ∉ B ∧ y ∉ B := (Finset.mem_filter.mp hB).2
      ext z
      have hz := Iff.of_eq (congrArg (fun T : Finset α => z ∈ T) he)
      by_cases hzx : z = x
      · subst z
        simp [ha.1, hb.1]
      by_cases hzy : z = y
      · subst z
        simp [ha.2, hb.2]
      simpa [Finset.mem_union, hzx, hzy] using hz
  have hu : X ∪ Y = F.filter (fun A => x ∈ A ∨ y ∈ A) := by
    ext A
    simp only [X, Y, column, Finset.mem_union, Finset.mem_filter]
    tauto
  have hn : N = F.filter (fun A => ¬ (x ∈ A ∨ y ∈ A)) := by
    ext A
    simp only [N, Finset.mem_filter]
    tauto
  have hsum : (X ∪ Y).card + N.card = F.card := by
    rw [hu, hn]
    exact Finset.card_filter_add_card_filter_not (s := F) (fun A => x ∈ A ∨ y ∈ A)
  have hinc : (X ∪ Y).card + (X ∩ Y).card = X.card + Y.card :=
    Finset.card_union_add_card_inter X Y
  have hx : Active F x := ⟨{x, y}, hs, by simp⟩
  have hy : Active F y := ⟨{x, y}, hs, by simp⟩
  by_cases hh : F.card ≤ 2 * X.card
  · exact ⟨x, hx, hh⟩
  · refine ⟨y, hy, ?_⟩
    change F.card ≤ 2 * Y.card
    omega

/-- Removing an empty member never destroys union closure. -/
theorem erase_empty_UC {F : Family α} (hU : UC F) : UC (F.erase ∅) := by
  intro A hA B hB
  obtain ⟨ha, haF⟩ := Finset.mem_erase.mp hA
  obtain ⟨_, hbF⟩ := Finset.mem_erase.mp hB
  apply Finset.mem_erase.mpr
  refine ⟨?_, hU A haF B hbF⟩
  intro he
  apply ha
  ext x
  constructor
  · intro hx
    have hx' : x ∈ A ∪ B := Finset.mem_union.mpr (Or.inl hx)
    simpa [he] using hx'
  · intro hx
    simp at hx

/-- Removing the empty member leaves every occurrence count unchanged. -/
theorem freq_erase_empty (F : Family α) (x : α) :
    freq (F.erase ∅) x = freq F x := by
  have he : column (F.erase ∅) x = column F x := by
    ext A
    simp only [column, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, hA⟩, hx⟩
      exact ⟨hA, hx⟩
    · rintro ⟨hA, hx⟩
      refine ⟨⟨?_, hA⟩, hx⟩
      intro he
      rw [he] at hx
      simpa using hx
  simp [freq, he]

/-- Lemma 2.1: once the empty member is present, cardinality minimality
    excludes every even member count. Empty-member normalization itself
    and support-minimal reduction are separate obligations. -/
theorem odd_size_of_minimal_with_empty {F : Family α}
    (hM : CardMinimal F) (he : (∅ : Finset α) ∈ F) : F.card % 2 = 1 := by
  obtain ⟨⟨hU, hN, hS⟩, hMin⟩ := hM
  have hcard : (F.erase ∅).card + 1 = F.card := Finset.card_erase_add_one he
  have hactive : ∀ x, Active (F.erase ∅) x ↔ Active F x := by
    intro x
    constructor
    · rintro ⟨A, hA, hx⟩
      exact ⟨A, (Finset.mem_erase.mp hA).2, hx⟩
    · rintro ⟨A, hA, hx⟩
      refine ⟨A, Finset.mem_erase.mpr ⟨?_, hA⟩, hx⟩
      intro h
      rw [h] at hx
      simpa using hx
  by_contra hn
  have hev : F.card % 2 = 0 := by omega
  apply hMin (F.erase ∅) (by omega)
  refine ⟨erase_empty_UC hU, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hN
    exact ⟨x, (hactive x).mpr hx⟩
  · intro x hx
    have hstrict := hS x ((hactive x).mp hx)
    rw [freq_erase_empty]
    omega

/-- The guarded-deletion primitive used in Sections 6, 8, 12 and 13.
    Minimality is expressed by inclusion, not an external Boolean flag. -/
theorem erase_guarded_UC {F : Family α} {R : Finset α} {x w : α}
    (hU : UC F) (hx : x ∈ R) (hw : w ∉ R)
    (hmin : ∀ A ∈ F, x ∈ A → w ∉ A → A ⊆ R → R ⊆ A) :
    UC (F.erase R) := by
  intro A hA B hB
  obtain ⟨ha, haF⟩ := Finset.mem_erase.mp hA
  obtain ⟨hb, hbF⟩ := Finset.mem_erase.mp hB
  apply Finset.mem_erase.mpr
  refine ⟨?_, hU A haF B hbF⟩
  intro he
  have hsubA : A ⊆ R := by
    intro t ht
    rw [← he]
    exact Finset.mem_union.mpr (Or.inl ht)
  have hsubB : B ⊆ R := by
    intro t ht
    rw [← he]
    exact Finset.mem_union.mpr (Or.inr ht)
  have hxu : x ∈ A ∪ B := by simpa [he] using hx
  rcases Finset.mem_union.mp hxu with hxa | hxb
  · exact ha (Finset.Subset.antisymm hsubA (hmin A haF hxa (fun h => hw (hsubA h)) hsubA))
  · exact hb (Finset.Subset.antisymm hsubB (hmin B hbF hxb (fun h => hw (hsubB h)) hsubB))

/-- Absorption in the original paper's two-layer model. -/
def Absorbs (A H : Family α) : Prop :=
  ∀ B ∈ A, ∀ T ∈ H, B ∪ T ∈ H

/-- Greatest upper member omitting x. Includes its actual membership in H. -/
def Threshold (H : Family α) (x : α) (R : Finset α) : Prop :=
  R ∈ H ∧ x ∉ R ∧ ∀ T ∈ H, x ∉ T → T ⊆ R

/-- Lemma 3.1: threshold containment implies the reversed lower-column inclusion. -/
theorem threshold_transfer {A H : Family α} {b c : α} {Rb Rc : Finset α}
    (hAbs : Absorbs A H) (hb : Threshold H b Rb)
    (hc : Threshold H c Rc) (hsub : Rc ⊆ Rb) :
    ∀ B ∈ A, b ∈ B → c ∈ B := by
  intro B hB hbb
  by_contra hn
  have hU := hAbs B hB Rc hc.1
  have hnc : c ∉ B ∪ Rc := by simp [hn, hc.2.1]
  have hUsub := hc.2.2 (B ∪ Rc) hU hnc
  exact hb.2.1 (hsub (hUsub (Finset.mem_union.mpr (Or.inl hbb))))

/-- The count version of the same transfer. -/
theorem threshold_frequency {A H : Family α} {b c : α} {Rb Rc : Finset α}
    (hAbs : Absorbs A H) (hb : Threshold H b Rb)
    (hc : Threshold H c Rc) (hsub : Rc ⊆ Rb) : freq A b ≤ freq A c := by
  apply Finset.card_le_card
  intro B hB
  have hh := Finset.mem_filter.mp hB
  exact Finset.mem_filter.mpr ⟨hh.1, threshold_transfer hAbs hb hc hsub B hh.1 hh.2⟩

/-- The strict-cap consequence of the v21 Section 8 deletion count.
    This is arithmetic only, not a proof that a schedule exists. -/
theorem packet_size_identity (k d s δ : ℕ)
    (h : 2 * d + s ≤ k) (hδ : 2 * δ < s) :
    2 * k + 1 - (2 * d + s) - (s - 2 * δ) =
      2 * (k - d - δ - (s - 2 * δ)) + 1 := by omega

/-- Lemma 2.1: replacing an inclusion-minimal member by the empty set
    preserves union closure. Cardinality and support are separate checks. -/
theorem replace_minimal_UC {F : Family α} {S : Finset α}
    (hU : UC F) (hmin : ∀ T ∈ F, T ⊆ S → S ⊆ T) :
    UC (insert ∅ (F.erase S)) := by
  intro A hA B hB
  rcases Finset.mem_insert.mp hA with ha | ha
  · subst A
    simpa using hB
  rcases Finset.mem_insert.mp hB with hb | hb
  · subst B
    simpa using hA
  have ha' := Finset.mem_erase.mp ha
  have hb' := Finset.mem_erase.mp hb
  apply Finset.mem_insert.mpr
  right
  apply Finset.mem_erase.mpr
  refine ⟨?_, hU A ha'.2 B hb'.2⟩
  intro he
  have hsub : A ⊆ S := by
    intro a ha
    rw [← he]
    exact Finset.mem_union.mpr (Or.inl ha)
  exact ha'.1 (Finset.Subset.antisymm hsub (hmin A ha'.2 hsub))

/-- Actual lower and projected upper layers of a cut at z. -/
def lower (F : Family α) (z : α) : Family α := F.filter (fun A => z ∉ A)
def upper (F : Family α) (z : α) : Family α :=
  (column F z).image (fun A => A.erase z)

theorem lower_UC {F : Family α} (hU : UC F) (z : α) : UC (lower F z) := by
  intro A hA B hB
  have ha := Finset.mem_filter.mp hA
  have hb := Finset.mem_filter.mp hB
  exact Finset.mem_filter.mpr ⟨hU A ha.1 B hb.1, by simp [ha.2, hb.2]⟩

theorem cut_absorbs {F : Family α} (hU : UC F) (z : α) :
    Absorbs (lower F z) (upper F z) := by
  intro B hB T hT
  have hb : B ∈ F ∧ z ∉ B := Finset.mem_filter.mp hB
  obtain ⟨C, hC, hcT⟩ := Finset.mem_image.mp hT
  have hc : C ∈ F ∧ z ∈ C := Finset.mem_filter.mp hC
  apply Finset.mem_image.mpr
  refine ⟨B ∪ C, Finset.mem_filter.mpr ⟨hU B hb.1 C hc.1, by simp [hc.2]⟩, ?_⟩
  rw [← hcT]
  ext a
  by_cases ha : a = z
  · subst a
    simp [hb.2]
  · simp [ha, Finset.mem_union]

theorem upper_UC {F : Family α} (hU : UC F) (z : α) : UC (upper F z) := by
  intro A hA B hB
  obtain ⟨C, hC, hc⟩ := Finset.mem_image.mp hA
  obtain ⟨D, hD, hd⟩ := Finset.mem_image.mp hB
  have hcf : C ∈ F ∧ z ∈ C := Finset.mem_filter.mp hC
  have hdf : D ∈ F ∧ z ∈ D := Finset.mem_filter.mp hD
  apply Finset.mem_image.mpr
  refine ⟨C ∪ D, Finset.mem_filter.mpr ⟨hU C hcf.1 D hdf.1, by simp [hcf.2]⟩, ?_⟩
  rw [← hc, ← hd]
  ext a
  by_cases ha : a = z
  · subst a
    simp
  · simp [ha, Finset.mem_union]

/-- Upper projection is injective on the z-bearing members. -/
theorem upper_card (F : Family α) (z : α) : (upper F z).card = freq F z := by
  apply Finset.card_image_of_injOn
  intro A hA B hB he
  have ha : z ∈ A := (Finset.mem_filter.mp hA).2
  have hb : z ∈ B := (Finset.mem_filter.mp hB).2
  have he' := congrArg (fun C : Finset α => insert z C) he
  simpa [Finset.insert_erase ha, Finset.insert_erase hb] using he'

#print axioms replace_minimal_UC
#print axioms cut_absorbs
#print axioms upper_UC
#print axioms upper_card
#print axioms singleton_half
#print axioms pair_half
#print axioms odd_size_of_minimal_with_empty
#print axioms erase_guarded_UC
#print axioms threshold_transfer
#print axioms packet_size_identity

end Frankl78
