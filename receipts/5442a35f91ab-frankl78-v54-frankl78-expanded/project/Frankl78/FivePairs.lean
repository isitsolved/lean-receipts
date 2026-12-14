import Frankl78.Deletion


namespace Frankl78
variable {α : Type*} [DecidableEq α]

theorem cut_projected_eq (F : Family α) (z : α) :
    eraseCoordinate F z = lower F z ∪ upper F z := by
  ext T
  constructor
  · intro hT
    obtain ⟨B,hBF,hBT⟩ := Finset.mem_image.mp hT
    by_cases hz : z ∈ B
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
        ⟨B,Finset.mem_filter.mpr ⟨hBF,hz⟩,hBT⟩))
    · have he : B.erase z = B := Finset.erase_eq_of_not_mem hz
      rw [he] at hBT
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hBT ▸ hBF,hBT ▸ hz⟩))
  · intro hT
    rcases Finset.mem_union.mp hT with hA | hH
    · have h := Finset.mem_filter.mp hA
      exact Finset.mem_image.mpr ⟨T,h.1,Finset.erase_eq_of_not_mem h.2⟩
    · obtain ⟨B,hB,hBT⟩ := Finset.mem_image.mp hH
      exact Finset.mem_image.mpr ⟨B,(Finset.mem_filter.mp hB).1,hBT⟩

theorem cut_card_identity (F : Family α) (z : α) :
    (lower F z ∪ upper F z).card + (lower F z ∩ upper F z).card = F.card := by
  rw [Finset.card_union_add_card_inter,upper_card]
  have h : freq F z + (lower F z).card = F.card := by
    exact Finset.card_filter_add_card_filter_not (s := F) (fun A => z ∈ A)
  omega

theorem lower_upper_freq_identity (F : Family α) {z b : α} (hb : b ≠ z) :
    freq (lower F z) b + freq (upper F z) b = freq F b := by
  have hupper : column (upper F z) b = (column (column F z) b).image (fun T => T.erase z) := by
    exact eraseCoordinate_column (F := column F z) hb
  have hcnt : freq (upper F z) b = (column (column F z) b).card := by
    unfold freq
    rw [hupper]
    apply Finset.card_image_of_injOn
    intro A hA B hB he
    have ha : z ∈ A := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
    have hb' : z ∈ B := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2
    have hi := congrArg (fun C : Finset α => insert z C) he
    simpa [Finset.insert_erase ha,Finset.insert_erase hb'] using hi
  have hpos : column (column F z) b = (column F b).filter (fun T => z ∈ T) := by
    ext T
    simp only [column,Finset.mem_filter]
    tauto
  have hneg : column (lower F z) b = (column F b).filter (fun T => z ∉ T) := by
    ext T
    simp only [column,lower,Finset.mem_filter]
    tauto
  rw [hcnt,hpos]
  unfold freq
  rw [hneg]
  have h := Finset.card_filter_add_card_filter_not (s := column F b) (fun T => z ∈ T)
  omega

theorem cut_freq_identity (F : Family α) {z b : α} (hb : b ≠ z) :
    freq (lower F z ∪ upper F z) b + freq (lower F z ∩ upper F z) b = freq F b := by
  rw [freq_union_inter,lower_upper_freq_identity F hb]

theorem lower_only_operand {A H : Family α} (hAbs : Absorbs A H) (hH : UC H) (x : α) :
    OperandClass (A ∪ H) (fun B => B ∉ H ∧ x ∈ B) := by
  intro B hB C hC hBC
  have hnegB : B ∉ H := by
    intro hb
    rcases Finset.mem_union.mp hC with hc | hc
    · exact hBC.1 (by simpa [Finset.union_comm] using hAbs C hc B hb)
    · exact hBC.1 (hH B hb C hc)
  have hnegC : C ∉ H := by
    intro hc
    rcases Finset.mem_union.mp hB with hb | hb
    · exact hBC.1 (hAbs B hb C hc)
    · exact hBC.1 (hH B hb C hc)
  rcases Finset.mem_union.mp hBC.2 with hx | hx
  · exact Or.inl ⟨hnegB,hx⟩
  · exact Or.inr ⟨hnegC,hx⟩

/-- If the top M is the anchor's only double, every lower-only member
    containing that anchor carries all elements missed by a proper double. -/
theorem lower_only_forced_hit {A H : Family α} {M : Finset α} {x b : α}
    (hA : UC A) (hAbs : Absorbs A H)
    (hunique : ∀ T ∈ A ∩ H, x ∈ T → T = M)
    (hbM : b ∈ M) (hmiss : ∃ L ∈ A ∩ H, b ∉ L)
    {B : Finset α} (hB : B ∈ A) (hxB : x ∈ B) : b ∈ B := by
  obtain ⟨L,hL,hbL⟩ := hmiss
  have hl := Finset.mem_inter.mp hL
  have hjoin : B ∪ L ∈ A ∩ H := Finset.mem_inter.mpr ⟨hA B hB L hl.1,hAbs B hB L hl.2⟩
  have he := hunique (B ∪ L) hjoin (Finset.mem_union.mpr (Or.inl hxB))
  have hb : b ∈ B ∪ L := he.symm ▸ hbM
  exact (Finset.mem_union.mp hb).resolve_right hbL

/-- Exact partition of an occurrence column by the H membership bit. -/
theorem column_H_partition {P H : Family α} (hHP : H ⊆ P) (x : α) :
    freq H x + (P.filter (fun T => T ∉ H ∧ x ∈ T)).card = freq P x := by
  classical
  have hpos : (column P x).filter (fun T => T ∈ H) = column H x := by
    ext T
    simp only [column,Finset.mem_filter]
    constructor
    · rintro ⟨⟨_,hx⟩,hh⟩; exact ⟨hh,hx⟩
    · rintro ⟨hh,hx⟩; exact ⟨⟨hHP hh,hx⟩,hh⟩
  have hneg : (column P x).filter (fun T => T ∉ H) = P.filter (fun T => T ∉ H ∧ x ∈ T) := by
    ext T
    simp only [column,Finset.mem_filter]
    tauto
  unfold freq
  rw [← hpos,← hneg]
  exact Finset.card_filter_add_card_filter_not (s := column P x) (fun T => T ∈ H)

/-- Arithmetic endpoint for 3 or 4 doubles, after establishing exact availability
    and coverage. No external search or unproved predicate is used to select
    the packet; safe_packet constructs it by induction. -/
theorem exclude_three_four_packet {F P : Family α} {C : Finset α → Prop} [DecidablePred C]
    (hM : CardMinimal F) (hU : UC P) (hC : OperandClass P C)
    (k l : ℕ) (hl : l = 3 ∨ l = 4) (hk : l ≤ k)
    (hm : F.card = 2*k+1) (hp : P.card + l = F.card)
    (havail : l - 2 ≤ (P.filter C).card)
    (hcap : ∀ b : α, freq P b ≤ k-1)
    (hhit : ∀ b : α, k+1-l < freq P b → ∀ T ∈ P, C T → b ∈ T) : False := by
  obtain ⟨G,hGP,hGU,hGC,_,hfreq⟩ := safe_packet hU hC (l-2) havail
  have hsize : G.card = 2*(k+1-l)+1 := by omega
  have hnon : HasNonemptyMember G := nontrivial_of_card_ge_two (by omega)
  apply hM.2 G (by omega)
  refine ⟨hGU,hnon,?_⟩
  intro b hb
  have hmono := freq_mono hGP b
  have hpc := hcap b
  by_cases h : k+1-l < freq P b
  · have hf := hfreq b (hhit b h)
    omega
  · omega

/-- A subfamily D consumes at least its cardinality minus its x-hits
    among the members of H missing x. -/
theorem subfamily_absence_budget {D H : Family α} (hDH : D ⊆ H) (x : α) :
    freq H x + D.card ≤ H.card + freq D x := by
  have hi : D ∩ column H x = column D x := by
    ext T
    simp only [column,Finset.mem_inter,Finset.mem_filter]
    constructor
    · rintro ⟨hd,_,hx⟩; exact ⟨hd,hx⟩
    · rintro ⟨hd,hx⟩; exact ⟨hd,hDH hd,hx⟩
  have hu : D ∪ column H x ⊆ H := by
    intro T hT
    rcases Finset.mem_union.mp hT with hd | hc
    · exact hDH hd
    · exact (Finset.mem_filter.mp hc).1
  have hbound := Finset.card_le_card hu
  have hsum := Finset.card_union_add_card_inter D (column H x)
  rw [hi] at hsum
  unfold freq
  omega

/-- Full v21 Lemma 4.1 statement at an active cut of an odd, cardinality-
    and support-minimal strict counterexample. No bound on the ground size
    is needed.  -/
theorem five_physical_pairs {F : Family α} (hM : CardMinimal F)
    (hSupp : SupportMinimal F) (z : α) (hz : Active F z)
    (k : ℕ) (hm : F.card = 2*k+1) :
    5 ≤ (lower F z ∩ upper F z).card := by
  classical
  let A := lower F z
  let H := upper F z
  let P := A ∪ H
  let D := A ∩ H
  let l := D.card
  change 5 ≤ l
  have hAU : UC A := lower_UC hM.1.1 z
  have hHU : UC H := upper_UC hM.1.1 z
  have hAbs : Absorbs A H := cut_absorbs hM.1.1 z
  have hProj : eraseCoordinate F z = P := cut_projected_eq F z
  have hPU : UC P := by
    rw [← hProj]
    exact eraseCoordinate_UC hM.1.1 z
  have hCard : P.card + l = F.card := cut_card_identity F z
  have hHk : H.card ≤ k := by
    have hs := hM.1.2.2 z hz
    have hc : H.card = freq F z := upper_card F z
    omega
  have hDH : D ⊆ H := fun T hT => (Finset.mem_inter.mp hT).2
  have hDA : D ⊆ A := fun T hT => (Finset.mem_inter.mp hT).1
  have hHP : H ⊆ P := fun T hT => Finset.mem_union.mpr (Or.inr hT)
  have hDP : D ⊆ P := fun T hT => hHP (hDH hT)
  have hlH : l ≤ H.card := Finset.card_le_card hDH
  have hlk : l ≤ k := le_trans hlH hHk
  have hk : 1 ≤ k := by
    have h := freq_pos_of_active hz
    have hs := hM.1.2.2 z hz
    omega
  have hcapF : ∀ b : α, freq F b ≤ k := by
    intro b
    by_cases hb : Active F b
    · have hs := hM.1.2.2 b hb
      omega
    · rw [freq_eq_zero_of_not_active hb]
      omega
  have hcap : ∀ b : α, freq P b + freq D b ≤ k := by
    intro b
    by_cases he : b = z
    · subst b
      have hn : ¬ Active P z := by
        intro ha
        rw [← hProj] at ha
        exact (eraseCoordinate_active.mp ha).1 rfl
      have hnD : ¬ Active D z := by
        rintro ⟨T,hT,hzT⟩
        exact hn ⟨T,hDP hT,hzT⟩
      rw [freq_eq_zero_of_not_active hn,freq_eq_zero_of_not_active hnD]
      omega
    · have hf : freq P b + freq D b = freq F b := cut_freq_identity F he
      rw [hf]
      exact hcapF b
  have hPN : HasNonemptyMember P := nontrivial_of_card_ge_two (by omega)
  by_contra hnot
  have hlpos : 1 ≤ l := by
    by_contra hn
    have hsize : P.card = F.card := by omega
    have hstrict : StrictCounterexample P := by
      refine ⟨hPU,hPN,?_⟩
      intro b hb
      have hc := hcap b
      omega
    have hsub : ∀ b, Active P b → Active F b := by
      intro b hb
      rw [← hProj] at hb
      exact (eraseCoordinate_active.mp hb).2
    have h := hSupp P hstrict hsize hsub z hz
    rw [← hProj] at h
    exact (eraseCoordinate_active.mp h).1 rfl
  obtain ⟨Q,hQ⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
  obtain ⟨M,hMA,_,hTop⟩ := exists_join_bound hAU Q (hDA hQ) A (fun _ h => h)
  have hMH : M ∈ H := by
    have h := hAbs M hMA Q (hDH hQ)
    simpa [Finset.union_eq_left.mpr (hTop Q (hDA hQ))] using h
  have hMD : M ∈ D := Finset.mem_inter.mpr ⟨hMA,hMH⟩
  have hout : ∀ b : α, b ∉ M → freq P b ≤ k-l := by
    intro b hb
    have hsub : column P b ⊆ column H b := by
      intro T hT
      have ht := Finset.mem_filter.mp hT
      rcases Finset.mem_union.mp ht.1 with ha | hh
      · exact False.elim (hb (hTop T ha ht.2))
      · exact Finset.mem_filter.mpr ⟨hh,ht.2⟩
    have hzero : freq D b = 0 := freq_eq_zero_of_not_active (by
      rintro ⟨T,hT,hbT⟩
      exact hb (hTop T (hDA hT) hbT))
    have hab := subfamily_absence_budget hDH b
    have hf : freq P b ≤ freq H b := Finset.card_le_card hsub
    omega
  have hin : ∀ b : α, b ∈ M → 1 ≤ freq D b := by
    intro b hb
    exact freq_pos_of_active ⟨M,hMD,hb⟩
  have hcapP : ∀ b : α, freq P b ≤ k-1 := by
    intro b
    by_cases hb : b ∈ M
    · have h := hin b hb
      have hc := hcap b
      omega
    · have h := hout b hb
      omega
  have hsm : P.card < F.card := by omega
  obtain ⟨x,hx,hhalf⟩ := half_of_not_strict hPU hPN (hM.2 P hsm)
  have hxcap := hcapP x
  have hl34 : l = 3 ∨ l = 4 := by omega
  have hfx : freq P x = k-1 := by omega
  have hxM : x ∈ M := by
    by_contra hn
    have h := hout x hn
    omega
  have hfxD : freq D x = 1 := by
    have h1 := hin x hxM
    have h2 := hcap x
    omega
  have hunique : ∀ T ∈ D, x ∈ T → T = M := by
    intro T hT hxT
    by_contra hn
    have hsub : ({T,M} : Family α) ⊆ column D x := by
      intro S hS
      simp only [Finset.mem_insert,Finset.mem_singleton] at hS
      rcases hS with hS | hS
      · subst S; exact Finset.mem_filter.mpr ⟨hT,hxT⟩
      · subst S; exact Finset.mem_filter.mpr ⟨hMD,hxM⟩
    have hle := Finset.card_le_card hsub
    have hh : ({T,M} : Family α).card = 2 := by simp [hn]
    change ({T,M} : Family α).card ≤ freq D x at hle
    omega
  let C : Finset α → Prop := fun T => T ∉ H ∧ x ∈ T
  have havail : l-2 ≤ (P.filter C).card := by
    have hb := subfamily_absence_budget hDH x
    have hp := column_H_partition hHP x
    change freq H x + (P.filter C).card = freq P x at hp
    omega
  have hhit : ∀ b : α, k+1-l < freq P b → ∀ T ∈ P, C T → b ∈ T := by
    intro b hb T hT hCT
    have hbM : b ∈ M := by
      by_contra hn
      have h := hout b hn
      omega
    have hmiss : ∃ L ∈ D, b ∉ L := by
      by_contra hn
      have hsub : D ⊆ column D b := by
        intro L hL
        refine Finset.mem_filter.mpr ⟨hL,?_⟩
        by_contra hnb
        exact hn ⟨L,hL,hnb⟩
      have hle : l ≤ freq D b := Finset.card_le_card hsub
      have hc := hcap b
      omega
    have hTA : T ∈ A := by
      rcases Finset.mem_union.mp hT with h | h
      · exact h
      · exact False.elim (hCT.1 h)
    exact lower_only_forced_hit hAU hAbs hunique hbM hmiss hTA hCT.2
  exact exclude_three_four_packet hM hPU (lower_only_operand hAbs hHU x)
    k l hl34 hlk hm hCard havail hcapP hhit

#print axioms cut_card_identity
#print axioms cut_freq_identity
#print axioms lower_only_forced_hit
#print axioms exclude_three_four_packet
#print axioms five_physical_pairs
end Frankl78
