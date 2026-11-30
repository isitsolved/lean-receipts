import SignedData

namespace SignedExample
open Finset

def goodSigns (s : Signing) (T P : Finset V) : Prop :=
  ∀ i∈T, ∀ j∈T, i≠j → s i j = decide ((i∈P) ↔ (j∈P))

instance (s : Signing) (T P : Finset V) : Decidable (goodSigns s T P) := by
  unfold goodSigns
  infer_instance

def anchoredSigns (s : Signing) (T : Finset V) (a : V) : Finset V :=
  T.filter fun i => i=a ∨ s a i=true

def quickWeight (s : Signing) (T : Finset V) : ℕ :=
  if h : T.Nonempty then
    if goodSigns s T (anchoredSigns s T (T.min' h)) then 2 else 0
  else 1

private theorem flip_good (s : Signing) {T P : Finset V} :
    goodSigns s T (T\P) ↔ goodSigns s T P := by
  constructor <;> intro h i hi j hj hn <;> specialize h i hi j hj hn <;>
    (by_cases hp : i∈P <;> by_cases hq : j∈P <;> simpa [hi,hj,hp,hq] using h)

private theorem choose_anchored {s : Signing} {T P : Finset V} {a : V}
    (ha : a∈T) (hp : P⊆T) (hg : goodSigns s T P) (hpa : a∈P) :
    P=anchoredSigns s T a := by
  ext i
  by_cases hi : i∈T
  · by_cases hh : i=a
    · subst i; simp [anchoredSigns,ha,hpa]
    · have eq := hg a ha i hi (Ne.symm hh)
      by_cases hpi : i∈P <;> simp_all [anchoredSigns]
  · have ni : i∉P := fun h => hi (hp h)
    simp [anchoredSigns,hi,ni]

theorem pairChoices_eq_quickWeight (s : Signing) (T : Finset V) :
    pairChoices s T = quickWeight s T := by
  classical
  by_cases h : T.Nonempty
  · let a := T.min' h
    let P := anchoredSigns s T a
    have ha : a∈T := min'_mem T h
    have hP : P⊆T := filter_subset _ _
    have haP : a∈P := by simp [P,anchoredSigns,ha]
    have neq : P≠T\P := by intro hh; have h2 := hh ▸ haP; simpa [haP] using h2
    let S := T.powerset.filter (goodSigns s T)
    have classify (R : Finset V) (hr : R∈S) : R=P ∨ R=T\P := by
      obtain ⟨rr,gg⟩ := mem_filter.mp hr
      have hR := mem_powerset.mp rr
      by_cases har : a∈R
      · exact Or.inl (choose_anchored ha hR gg har)
      · have har' : a∈T\R := mem_sdiff.mpr ⟨ha,har⟩
        have eq := choose_anchored ha sdiff_subset ((flip_good s).mpr gg) har'
        right
        change T\R=P at eq
        rw [←eq]
        ext i
        by_cases hi : i∈T
        · simp [hi]
        · have hn : i∉R := fun h => hi (hR h)
          simp [hi,hn]
    change S.card = _
    rw [quickWeight,dif_pos h]
    by_cases happy : goodSigns s T P
    · rw [if_pos happy]
      have he : S = {P,T\P} := by
        ext R
        constructor
        · intro hr; simpa using classify R hr
        · intro hr
          rcases (by simpa using hr : R=P ∨ R=T\P) with rfl|rfl
          · exact mem_filter.mpr ⟨mem_powerset.mpr hP,happy⟩
          · exact mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,(flip_good s).mpr happy⟩
      rw [he]
      simp [neq]
    · rw [if_neg happy]
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro R hr
      have good := (mem_filter.mp hr).2
      rcases classify R hr with rfl|rfl
      · exact happy good
      · exact happy ((flip_good s).mp good)
  · have hh := not_nonempty_iff_eq_empty.mp h
    subst T
    simp [pairChoices,quickWeight]

#print axioms pairChoices_eq_quickWeight

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def weightEntryMatches (m : Mask) : Prop :=
  quickWeight first (decodeMask m) = packedEntry firstWeights m ∧
  quickWeight second (decodeMask m) = packedEntry secondWeights m

private instance (m : Mask) : Decidable (weightEntryMatches m) := by
  unfold weightEntryMatches
  infer_instance

private theorem weightBlock0 : ∀ j : Fin 16, weightEntryMatches (BitVec.ofNat 8 (0+j.val)) := by decide +kernel
private theorem weightBlock1 : ∀ j : Fin 16, weightEntryMatches (BitVec.ofNat 8 (16+j.val)) := by decide +kernel
private theorem weightBlock2 : ∀ j : Fin 16, weightEntryMatches (BitVec.ofNat 8 (32+j.val)) := by decide +kernel
private theorem weightBlock3 : ∀ j : Fin 16, weightEntryMatches (BitVec.ofNat 8 (48+j.val)) := by decide +kernel
private theorem weightBlock4 : ∀ j : Fin 16, weightEntryMatches (BitVec.ofNat 8 (64+j.val)) := by decide +kernel
private theorem weightBlock5 : ∀ j : Fin 16, weightEntryMatches (BitVec.ofNat 8 (80+j.val)) := by decide +kernel
private theorem weightBlock6 : ∀ j : Fin 16, weightEntryMatches (BitVec.ofNat 8 (96+j.val)) := by decide +kernel
private theorem weightBlock7 : ∀ j : Fin 16, weightEntryMatches (BitVec.ofNat 8 (112+j.val)) := by decide +kernel
private theorem weightBlock8 : ∀ j : Fin 16, weightEntryMatches (BitVec.ofNat 8 (128+j.val)) := by decide +kernel
private theorem weightBlock9 : ∀ j : Fin 16, weightEntryMatches (BitVec.ofNat 8 (144+j.val)) := by decide +kernel
private theorem weightBlock10 : ∀ j : Fin 16, weightEntryMatches (BitVec.ofNat 8 (160+j.val)) := by decide +kernel
private theorem weightBlock11 : ∀ j : Fin 16, weightEntryMatches (BitVec.ofNat 8 (176+j.val)) := by decide +kernel
private theorem weightBlock12 : ∀ j : Fin 16, weightEntryMatches (BitVec.ofNat 8 (192+j.val)) := by decide +kernel
private theorem weightBlock13 : ∀ j : Fin 16, weightEntryMatches (BitVec.ofNat 8 (208+j.val)) := by decide +kernel
private theorem weightBlock14 : ∀ j : Fin 16, weightEntryMatches (BitVec.ofNat 8 (224+j.val)) := by decide +kernel
private theorem weightBlock15 : ∀ j : Fin 16, weightEntryMatches (BitVec.ofNat 8 (240+j.val)) := by decide +kernel

private theorem weightEntriesChecked (m : Mask) : weightEntryMatches m := by
  let lo : Fin 16 := ⟨m.toNat%16, Nat.mod_lt _ (by decide)⟩
  let hi : Fin 16 := ⟨m.toNat/16, by have := m.isLt; omega⟩
  have checked (q : Fin 16) : ∀ j : Fin 16, weightEntryMatches (BitVec.ofNat 8 (16*q.val+j.val)) := by
    fin_cases q
    · exact weightBlock0
    · exact weightBlock1
    · exact weightBlock2
    · exact weightBlock3
    · exact weightBlock4
    · exact weightBlock5
    · exact weightBlock6
    · exact weightBlock7
    · exact weightBlock8
    · exact weightBlock9
    · exact weightBlock10
    · exact weightBlock11
    · exact weightBlock12
    · exact weightBlock13
    · exact weightBlock14
    · exact weightBlock15

  have eq : BitVec.ofNat 8 (16*hi.val+lo.val)=m := by
    apply BitVec.toNat_inj.mp
    rw [BitVec.toNat_ofNat]
    have h : 16*hi.val+lo.val = m.toNat := by dsimp [hi,lo]; omega
    rw [h,Nat.mod_eq_of_lt m.isLt]
  exact eq ▸ checked hi lo

theorem first_weights (m : Mask) : pairChoices first (decodeMask m) = packedEntry firstWeights m :=
  (pairChoices_eq_quickWeight _ _).trans (weightEntriesChecked m).1

theorem second_weights (m : Mask) : pairChoices second (decodeMask m) = packedEntry secondWeights m :=
  (pairChoices_eq_quickWeight _ _).trans (weightEntriesChecked m).2

#print axioms first_weights
#print axioms second_weights

end SignedExample
