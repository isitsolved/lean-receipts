import Frankl78.MatchingSink

/-! V23: directed implication and actual greatest-absence crown.
The shared-source obstruction is an explicit remaining premise for the
outdegree/cardinality part, not an axiom. -/
namespace Frankl78
set_option maxHeartbeats 2000000
open scoped Classical
variable {α : Type*} [DecidableEq α]

theorem root_imp_gap_v23 {F : Family α} (R : Root F) {p v : α}
    (hp : Active F p) (h : ProperImpliesV23 F p v) : freq F p+5≤freq F v := by
  have hv : Active F v := by
    obtain ⟨T,hT,hpT⟩ := hp
    exact ⟨T,hT,h.2 T hT hpT⟩
  have h5 := root_pairs R v hv
  rw [←sources_eq_doubles] at h5
  exact implication_gap_from_physical_pairs h.1 h.2 h5

theorem root_no_imp_path_v23 {F : Family α} (R : Root F)
    (hspan : R.k≤R.h+8) {p v q : α} (hp : Active F p)
    (h1 : ProperImpliesV23 F p v) (h2 : ProperImpliesV23 F v q) : False := by
  have hv : Active F v := by
    obtain ⟨T,hT,hpT⟩ := hp
    exact ⟨T,hT,h1.2 T hT hpT⟩
  have hgap1 := root_imp_gap_v23 R hp h1
  have hgap2 := root_imp_gap_v23 R hv h2
  have hmin := R.zLeast p hp
  have hcut : freq F R.z=R.h := (upper_card F R.z).symm
  have hcap := root_cap R q
  omega

noncomputable def impPredV23 (F : Family α) (v : α) : Finset α := by
  classical
  exact (activeGround F).filter (fun p=>ProperImpliesV23 F p v)

noncomputable def impSuccV23 (F : Family α) (p : α) : Finset α := by
  classical
  exact (activeGround F).filter (fun v=>ProperImpliesV23 F p v)

theorem mem_impPred_v23 {F : Family α} {p v : α} :
    p∈impPredV23 F v ↔ p∈activeGround F ∧ ProperImpliesV23 F p v := by
  classical
  simp [impPredV23]

theorem mem_impSucc_v23 {F : Family α} {p v : α} :
    v∈impSuccV23 F p ↔ v∈activeGround F ∧ ProperImpliesV23 F p v := by
  classical
  simp [impSuccV23]

theorem root_pred_card_v23 {F : Family α} (R : Root F) (hspan : R.k≤R.h+8) (v : α) :
    (impPredV23 F v).card≤1 := by
  classical
  by_cases hn : (impPredV23 F v).Nonempty
  · obtain ⟨p,hp⟩ := hn
    have hs : impPredV23 F v⊆{p} := by
      intro q hq
      apply Finset.mem_singleton.mpr
      apply Classical.byContradiction; intro he
      have hp' := mem_impPred_v23.mp hp
      have hq' := mem_impPred_v23.mp hq
      exact root_no_shared_sink_v23 R hspan (Ne.symm he) (mem_activeGround.mp hp'.1)
        (mem_activeGround.mp hq'.1) hp'.2 hq'.2
    simpa using Finset.card_le_card hs
  · have he : impPredV23 F v=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [he]

/-- The only residual matching obligation is exclusion of two different
outgoing edges from a single active source. -/
def NoSharedSourceV23 (F : Family α) : Prop :=
  ∀ p, Active F p → ∀ v w, ProperImpliesV23 F p v → ProperImpliesV23 F p w → v=w

theorem root_succ_card_v23 {F : Family α} (h : NoSharedSourceV23 F) {p : α}
    (hp : Active F p) : (impSuccV23 F p).card≤1 := by
  classical
  by_cases hn : (impSuccV23 F p).Nonempty
  · obtain ⟨v,hv⟩ := hn
    have hs : impSuccV23 F p⊆{v} := by
      intro w hw
      exact Finset.mem_singleton.mpr (h p hp w v (mem_impSucc_v23.mp hw).2 (mem_impSucc_v23.mp hv).2)
    simpa using Finset.card_le_card hs
  · have he : impSuccV23 F p=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [he]

noncomputable def missingV23 (F : Family α) (v : α) : Finset α := insert v (impPredV23 F v)
noncomputable def absenceV23 (F : Family α) (v : α) : Finset α := activeGround F\missingV23 F v
noncomputable def actualCrownV23 (F : Family α) : Family α :=
  insert (activeGround F) ((activeGround F).image (absenceV23 F))

theorem missing_mem_v23 {F : Family α} {x v : α} :
    x∈missingV23 F v ↔ x=v ∨ (x∈activeGround F ∧ ProperImpliesV23 F x v) := by
  classical
  simp only [missingV23,Finset.mem_insert,mem_impPred_v23]

/-- Exact physical absence maximum, before assuming any outdegree bound. -/
theorem root_absence_threshold_v23 {F : Family α} (R : Root F) {v : α}
    (hv : v∈activeGround F) : Threshold F v (absenceV23 F v) := by
  classical
  obtain ⟨M,hM⟩ := exists_threshold R.minimal.1.1 v ⟨∅,R.emptyMember,by simp⟩
  have he : M=absenceV23 F v := by
    ext x
    simp only [absenceV23,Finset.mem_sdiff,missing_mem_v23]
    constructor
    · intro hx
      refine ⟨crown_member_ground hM.1 hx,?_⟩
      rintro (h|⟨_,h⟩)
      · exact hM.2.1 (h ▸ hx)
      · exact hM.2.1 (h.2 M hM.1 hx)
    · rintro ⟨hx,hn⟩
      apply Classical.byContradiction; intro hxM
      have hne : x≠v := fun he=>hn (Or.inl he)
      have hi : ProperImpliesV23 F x v := by
        refine ⟨hne,?_⟩
        intro T hT hxT
        apply Classical.byContradiction; intro hvT
        exact hxM (hM.2.2 T hT hvT hxT)
      exact hn (Or.inr ⟨hx,hi⟩)
  rw [←he]
  exact hM

theorem missing_subset_ground_v23 {F : Family α} {v : α} (hv : v∈activeGround F) :
    missingV23 F v⊆activeGround F := by
  intro x hx
  rcases missing_mem_v23.mp hx with he|he
  · exact he.symm ▸ hv
  · exact he.1

theorem root_absence_inj_v23 {F : Family α} (R : Root F) :
    Set.InjOn (absenceV23 F) (↑(activeGround F) : Set α) := by
  intro v hv w hw he
  apply Classical.byContradiction; intro hn
  have hV := root_absence_threshold_v23 R hv
  have hW := root_absence_threshold_v23 R hw
  have hcol : column F v=column F w := by
    ext T
    simp only [column,Finset.mem_filter]
    constructor
    · rintro ⟨hTF,hvT⟩
      refine ⟨hTF,?_⟩
      apply Classical.byContradiction; intro hwT
      exact hV.2.1 (he.symm ▸ hW.2.2 T hTF hwT hvT)
    · rintro ⟨hTF,hwT⟩
      refine ⟨hTF,?_⟩
      apply Classical.byContradiction; intro hvT
      exact hW.2.1 (he ▸ hV.2.2 T hTF hvT hwT)
  exact no_duplicate_active_columns R.minimal.1 R.supportMinimal (mem_activeGround.mp hv) hn hcol

theorem root_actual_crown_subset_v23 {F : Family α} (R : Root F) : actualCrownV23 F⊆F := by
  classical
  have ht : activeGround F∈F := by
    obtain ⟨x,T,hT,hx⟩ := R.minimal.1.2.1
    obtain ⟨M,hM,_,hm⟩ := exists_join_bound R.minimal.1.1 T hT F (fun _ h=>h)
    have he : M=activeGround F := by
      apply Finset.Subset.antisymm (crown_member_ground hM)
      intro y hy
      obtain ⟨B,hB,hyB⟩ := mem_activeGround.mp hy
      exact hm B hB hyB
    exact he ▸ hM
  intro T hT
  rcases Finset.mem_insert.mp hT with he|he
  · exact he.symm ▸ ht
  · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
    exact (root_absence_threshold_v23 R hv).1

theorem root_actual_crown_card_v23 {F : Family α} (R : Root F) :
    (actualCrownV23 F).card=(activeGround F).card+1 := by
  classical
  let U := activeGround F
  have hn : U∉U.image (absenceV23 F) := by
    intro h
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp h
    exact (root_absence_threshold_v23 R hv).2.1 (he.symm ▸ hv)
  unfold actualCrownV23
  rw [Finset.card_insert_of_not_mem hn,Finset.card_image_of_injOn (root_absence_inj_v23 R)]

/-- A physical crown member omits x exactly when its label is x or a proper
successor of x. Thus the frequency formula holds even for nonmatching graphs. -/
theorem root_crown_freq_v23 {F : Family α} (R : Root F) {x : α} (hx : x∈activeGround F) :
    freq (actualCrownV23 F) x+(impSuccV23 F x).card=(activeGround F).card := by
  classical
  let U := activeGround F
  let C := actualCrownV23 F
  let W := insert x (impSuccV23 F x)
  let A := W.image (absenceV23 F)
  have hWU : W⊆U := by
    intro v hv
    rcases Finset.mem_insert.mp hv with h|h
    · exact h.symm ▸ hx
    · exact (mem_impSucc_v23.mp h).1
  have hnx : x∉impSuccV23 F x := fun h=>(mem_impSucc_v23.mp h).2.1 rfl
  have hAcard : A.card=(impSuccV23 F x).card+1 := by
    have hinj : Set.InjOn (absenceV23 F) (↑W : Set α) := by
      intro v hv w hw he
      exact root_absence_inj_v23 R (hWU hv) (hWU hw) he
    change (W.image (absenceV23 F)).card=_
    rw [Finset.card_image_of_injOn hinj]
    exact Finset.card_insert_of_not_mem hnx
  have habsence : C.filter (fun T=>x∉T)=A := by
    ext T
    simp only [A,Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨hT,hnot⟩
      rcases Finset.mem_insert.mp hT with he|he
      · exact False.elim (hnot (he.symm ▸ hx))
      · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
        have hm : x∈missingV23 F v := by
          apply Classical.byContradiction; intro hn
          exact hnot (Finset.mem_sdiff.mpr ⟨hx,hn⟩)
        refine ⟨v,?_,rfl⟩
        rcases missing_mem_v23.mp hm with he|he
        · exact Finset.mem_insert.mpr (Or.inl he.symm)
        · exact Finset.mem_insert.mpr (Or.inr (mem_impSucc_v23.mpr ⟨hv,he.2⟩))
    · rintro ⟨v,hv,rfl⟩
      refine ⟨Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨v,hWU hv,rfl⟩)),?_⟩
      intro h
      have hn := (Finset.mem_sdiff.mp h).2
      apply hn
      rcases Finset.mem_insert.mp hv with he|he
      · exact missing_mem_v23.mpr (Or.inl he.symm)
      · exact missing_mem_v23.mpr (Or.inr ⟨hx,(mem_impSucc_v23.mp he).2⟩)
  have hs := Finset.card_filter_add_card_filter_not (s:=C) (fun T=>x∈T)
  change freq C x+(C.filter (fun T=>x∉T)).card=C.card at hs
  rw [habsence,hAcard] at hs
  have hC : C.card=U.card+1 := root_actual_crown_card_v23 R
  change freq C x+(impSuccV23 F x).card=U.card
  omega

/-- On a span-eight family each missing mask is a singleton or a pair,
regardless of the still-open shared-source branch. -/
theorem root_missing_rank_v23 {F : Family α} (R : Root F) (hspan : R.k≤R.h+8)
    (v : α) : 1≤(missingV23 F v).card ∧ (missingV23 F v).card≤2 := by
  classical
  have hnot : v∉impPredV23 F v := fun h=>(mem_impPred_v23.mp h).2.1 rfl
  have hc := root_pred_card_v23 R hspan v
  unfold missingV23
  rw [Finset.card_insert_of_not_mem hnot]
  omega

/-- Conditional disjointness of two different missing pairs, with the one
remaining outgoing-edge obstruction stated explicitly. -/
theorem root_missing_pairs_disjoint_v23 {F : Family α} (R : Root F)
    (hspan : R.k≤R.h+8) (hsource : NoSharedSourceV23 F)
    {v w : α} (hv : v∈activeGround F) (hw : w∈activeGround F) (hn : v≠w)
    (h2v : (missingV23 F v).card=2) (h2w : (missingV23 F w).card=2) :
    Disjoint (missingV23 F v) (missingV23 F w) := by
  classical
  have hnotv : v∉impPredV23 F v := fun h=>(mem_impPred_v23.mp h).2.1 rfl
  have hnotw : w∉impPredV23 F w := fun h=>(mem_impPred_v23.mp h).2.1 rfl
  unfold missingV23 at h2v h2w
  rw [Finset.card_insert_of_not_mem hnotv] at h2v
  rw [Finset.card_insert_of_not_mem hnotw] at h2w
  have hv1 : (impPredV23 F v).card=1 := by omega
  have hw1 : (impPredV23 F w).card=1 := by omega
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hv1
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp hw1
  have hpv : p∈impPredV23 F v := by rw [hp]; simp
  have hqw : q∈impPredV23 F w := by rw [hq]; simp
  have hp' := mem_impPred_v23.mp hpv
  have hq' := mem_impPred_v23.mp hqw
  apply Finset.disjoint_left.mpr
  intro x hxv hxw
  simp only [missingV23,hp,hq,Finset.mem_insert,Finset.mem_singleton] at hxv hxw
  rcases hxv with h|h <;> rcases hxw with h'|h'
  · exact hn (h.symm.trans h')
  · have he : v=q := h.symm.trans h'
    exact root_no_imp_path_v23 R hspan (mem_activeGround.mp hp'.1) hp'.2 (he.symm ▸ hq'.2)
  · have he : p=w := h.symm.trans h'
    exact root_no_imp_path_v23 R hspan (mem_activeGround.mp hq'.1) hq'.2 (he ▸ hp'.2)
  · have he : p=q := h.symm.trans h'
    exact hn (hsource p (mem_activeGround.mp hp'.1) v w hp'.2 (he.symm ▸ hq'.2))

#print axioms root_absence_threshold_v23
#print axioms root_crown_freq_v23
#print axioms root_missing_pairs_disjoint_v23
end Frankl78
