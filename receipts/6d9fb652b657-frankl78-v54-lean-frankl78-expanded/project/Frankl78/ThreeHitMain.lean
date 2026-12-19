import Frankl78.ThreeHitFourMax
import Frankl78.ThreeHitTwoMax
import Frankl78.ThreeHitThreeMax

/-! V20: replace the numerical noncrown obligation by a direct
maximal-projection classification. No external finite verdict is used.
The main conditional adapter is in ThreeCommonMasterV48. -/
namespace Frankl78
open scoped Classical
set_option maxHeartbeats 1800000
variable {α : Type*} [DecidableEq α]

/-- A single noncrown maximal projection would leave two equal zero
physical columns, contrary to the deduplication assumption. -/
theorem single_max_non_crown_v20 {K : Family α} {W C : Finset α}
    (hcols : ∀ b∈W,∀ c∈W,column K b=column K c→b=c)
    (hmiss : 2≤(W\C).card)
    (hcover : ∀ T∈K,T∩W⊆C∩W) : False := by
  classical
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0<(W\C).card by omega)
  obtain ⟨c,hc,hcb⟩ := pickOutsideV13 (S:=W\C) (P:={b}) (by simpa using (show 1<(W\C).card by omega))
  have hb' := Finset.mem_sdiff.mp hb
  have hc' := Finset.mem_sdiff.mp hc
  have hzero {x : α} (hw : x∈W) (hx : x∉C) : column K x=∅ := by
    ext T
    constructor
    · intro ht
      obtain ⟨htK,hxt⟩ := Finset.mem_filter.mp ht
      exact False.elim (hx (Finset.mem_inter.mp (hcover T htK (Finset.mem_inter.mpr ⟨hxt,hw⟩))).1)
    · intro ht; simp at ht
  have he : column K b=column K c := (hzero hb'.1 hb'.2).trans (hzero hc'.1 hc'.2).symm
  have he' := hcols b hb'.1 c hc'.1 he
  exact hcb (by simp [he'])

/-- Direct replacement for ThreeHitNoncrownV19. It does not use the
4..10 dimension restriction, and uses no search log. -/
theorem three_hit_noncrown_direct_v20 : ThreeHitNoncrownV19 α := by
  classical
  intro K W hlo hhi hcap hj hcols hnon
  by_cases hK : K.Nonempty
  · obtain ⟨T,hT⟩ := hK
    obtain ⟨C,hC,_⟩ := max_above_v20 (W:=W) hT
    by_cases h2 : ∃ D,MaxProjectionV13 K W D ∧ D∩W≠C∩W
    · obtain ⟨D,hD,hdc⟩ := h2
      by_cases h3 : ∃ E,MaxProjectionV13 K W E ∧ E∩W≠C∩W ∧ E∩W≠D∩W
      · obtain ⟨E,hE,hec,hed⟩ := h3
        by_cases h4 : ∃ L,MaxProjectionV13 K W L ∧ L∩W≠C∩W ∧ L∩W≠D∩W ∧ L∩W≠E∩W
        · obtain ⟨L,hL,hlc,hld,hle⟩ := h4
          let P : Family α := {C,D,E,L}
          have cd : C≠D := fun h=>hdc (by rw [h])
          have ce : C≠E := fun h=>hec (by rw [h])
          have cl : C≠L := fun h=>hlc (by rw [h])
          have de : D≠E := fun h=>hed (by rw [h])
          have dl : D≠L := fun h=>hld (by rw [h])
          have el : E≠L := fun h=>hle (by rw [h])
          have hPc : P.card=4 := by simp [P,cd,ce,cl,de,dl,el]
          have hm : ∀ B∈P,MaxProjectionV13 K W B := by
            intro B hB
            simp only [P,Finset.mem_insert,Finset.mem_singleton] at hB
            rcases hB with rfl|rfl|rfl|rfl <;> assumption
          have hPK : P⊆K := fun B hB=>(hm B hB).1
          have hdif : ∀ B∈P,∀ U∈P,B≠U→B∩W≠U∩W := by
            intro B hB U hU hne
            simp only [P,Finset.mem_insert,Finset.mem_singleton] at hB hU
            rcases hB with rfl|rfl|rfl|rfl <;> rcases hU with rfl|rfl|rfl|rfl
            all_goals first | exact False.elim (hne rfl) | assumption | exact Ne.symm (by assumption)
          exact four_max_support_v20 hcap hj hPc hPK hm hdif
        · have hcover : ∀ B∈K,B∩W⊆C∩W ∨ B∩W⊆D∩W ∨ B∩W⊆E∩W := by
            intro B hB
            obtain ⟨L,hL,hBL⟩ := max_above_v20 (W:=W) hB
            have he : L∩W=C∩W ∨ L∩W=D∩W ∨ L∩W=E∩W := by
              apply Classical.byContradiction
              intro h
              push_neg at h
              exact h4 ⟨L,hL,h.1,h.2.1,h.2.2⟩
            rcases he with he|he|he
            · exact Or.inl (he ▸ hBL)
            · exact Or.inr (Or.inl (he ▸ hBL))
            · exact Or.inr (Or.inr (he ▸ hBL))
          exact three_max_support_v20 hcap hj hC hD hE hdc.symm hec.symm hed.symm hcover
      · have hcover : ∀ B∈K,B∩W⊆C∩W ∨ B∩W⊆D∩W := by
          intro B hB
          obtain ⟨L,hL,hBL⟩ := max_above_v20 (W:=W) hB
          have he : L∩W=C∩W ∨ L∩W=D∩W := by
            apply Classical.byContradiction
            intro h
            push_neg at h
            exact h3 ⟨L,hL,h.1,h.2⟩
          rcases he with he|he
          · exact Or.inl (he ▸ hBL)
          · exact Or.inr (he ▸ hBL)
        exact two_max_support_v20 hcap hj hC hD hdc.symm hcover
    · have hcover : ∀ B∈K,B∩W⊆C∩W := by
        intro B hB
        obtain ⟨L,hL,hBL⟩ := max_above_v20 (W:=W) hB
        have he : L∩W=C∩W := by
          apply Classical.byContradiction
          intro h
          exact h2 ⟨L,hL,h⟩
        exact he ▸ hBL
      exact False.elim (single_max_non_crown_v20 hcols (hnon C hC.1) hcover)
  · have he : K=∅ := Finset.not_nonempty_iff_eq_empty.mp hK
    simp [he,coveredRows]

/-- Arbitrary-dimensional three-hit support, on physical rows. -/
theorem three_hit_support_direct_v20 : ThreeHitSupportV14 α :=
  three_hit_support_from_noncrown_v19 three_hit_noncrown_direct_v20

#print axioms three_hit_noncrown_direct_v20
#print axioms three_hit_support_direct_v20

end Frankl78
