import Frankl78.SingletonBudgetV50

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2200000

def zeroTraceV50 (A : Family α) (J : Finset α) := A.filter (fun T => T ∩ J = ∅)

/-- An empty-trace row containing x can be joined with arbitrary unions
of singleton traces. All nonempty traces cost a separate occurrence. -/
theorem zero_trace_freq_v50 {A : Family α} {J : Finset α} (hu : UC A)
    (hs : ∀ i∈J, ({i} : Finset α) ∈ occupied A J) {x : α}
    (hx : Active (zeroTraceV50 A J) x) :
    freq (zeroTraceV50 A J) x + 2^J.card ≤ freq A x + 1 := by
  classical
  let Z := zeroTraceV50 A J
  let P := column A x \ column Z x
  obtain ⟨T,hT,hxT⟩ := hx
  have hall : ∀ S : Finset α, S ⊆ J → ∃ B∈A, x∈B ∧ traceOf J B = S := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨T,(Finset.mem_filter.mp hT).1,hxT,(Finset.mem_filter.mp hT).2⟩
    | @insert i S hi ih =>
      intro h
      obtain ⟨B,hB,hxB,he⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) h)
      obtain ⟨U,hU,hu'⟩ := Finset.mem_image.mp (hs i (h (Finset.mem_insert_self i S)))
      refine ⟨U∪B,hu U hU B hB,Finset.mem_union_right _ hxB,?_⟩
      rw [trace_union,he,hu']
      ext z; simp
  have hsub : J.powerset ⊆ insert ∅ (occupied P J) := by
    intro S hS
    obtain ⟨B,hB,hxB,he⟩ := hall S (Finset.mem_powerset.mp hS)
    by_cases hn : S = ∅
    · exact Finset.mem_insert.mpr (Or.inl hn)
    have hnot : B∉column Z x := fun h =>
      hn (he.symm.trans (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2)
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨B,Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨hB,hxB⟩,hnot⟩,he⟩))
  have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hp : (occupied P J).card ≤ P.card := Finset.card_image_le
  have hz : column Z x ⊆ column A x := fun _ h => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1,(Finset.mem_filter.mp h).2⟩
  have he : P.card + freq Z x = freq A x := Finset.card_sdiff_add_card_eq_card hz
  rw [Finset.card_powerset] at hc
  change freq Z x + 2^J.card ≤ freq A x + 1
  omega

theorem one_side_hit_v50 {A : Family α} {J : Finset α} {Q : α → Finset α}
    (hQ : ∀ q ∈ J, Threshold A q (Q q))
    (ha : ∀ p ∈ J, ∀ q ∈ J, Q p ⊆ Q q → p = q)
    {p q : α} (hp : p ∈ J) (hq : q ∈ J)
    (hbudget : freq (properUnselected A J Q) p ≤ 2)
    {B : Finset α} (hB : B∈properUnselected A J Q) (hBp : p∈B) (hBq : q∈B) :
    (oneSide A p q).card ≤ 2 := by
  classical
  let U := column (properUnselected A J Q) p
  have hsub : oneSide A p q ⊆ insert (Q q) U := by
    intro T hT
    have h := Finset.mem_filter.mp hT
    by_cases hsel : T ∈ selected J Q
    · obtain ⟨r,hr,he⟩ := Finset.mem_image.mp hsel
      have hs : Q r ⊆ Q q := by rw [he]; exact (hQ q hq).2.2 T h.1 h.2.2
      have heq := ha r hr q hq hs
      subst r
      exact Finset.mem_insert.mpr (Or.inl he.symm)
    · have hproper : T ∈ properUnselected A J Q := Finset.mem_filter.mpr
        ⟨h.1,⟨⟨p,Finset.mem_inter.mpr ⟨h.2.1,hp⟩⟩,fun hs => h.2.2 (hs hq),hsel⟩⟩
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hproper,h.2.1⟩))
  have hB' : B∈U := Finset.mem_filter.mpr ⟨hB,hBp⟩
  have hsub' : oneSide A p q ⊆ (insert (Q q) U).erase B := by
    intro T hT
    exact Finset.mem_erase.mpr ⟨fun he => (Finset.mem_filter.mp hT).2.2 (he.symm ▸ hBq),hsub hT⟩
  have hc := Finset.card_le_card hsub'
  have he := Finset.card_erase_add_one (Finset.mem_insert.mpr (Or.inr hB') : B∈insert (Q q) U)
  have hi := Finset.card_insert_le (Q q) U
  change U.card ≤ 2 at hbudget
  omega

/-- With slack at most two, every common direction has an occupied
singleton trace. The side count forbids a proper unselected row from
meeting any pair of common coordinates. -/
theorem root_trace_singletons_v50 (R : Root F) (hj : 2≤R.j) (t : ℕ)
    (ht : R.h+R.j+R.g+t=R.k+1) (h2 : t≤2) :
    ∀ i∈rootCommon F R.z, ({i} : Finset α) ∈ occupied (lower F R.z) (rootCommon F R.z) := by
  classical
  let J := rootCommon F R.z
  let A := lower F R.z
  obtain ⟨Q,hQ⟩ := exists_common_thresholds R.minimal.1.1 R.emptyMember R.z J
  have hc : ∀ q ∈ J, q ≠ R.z ∧ ∀ T ∈ upper F R.z, q ∈ T := by
    intro q hq
    have hh := root_common_mem.mp hq
    exact ⟨hh.1,hh.2.2⟩
  have hpairs : ∀ q ∈ J, 5 ≤ (physicalSources A q).card := by
    intro q hq
    exact common_five_sources R.minimal R.supportMinimal R.k R.size
      (root_common_mem.mp hq).2.1 (hc q hq).1 (hc q hq).2
  have hbudget : ∀ q ∈ J, freq (properUnselected A J Q) q ≤ t := by
    intro q hq
    have h := actual_common_trace_budget R.minimal.1 R.supportMinimal R.zActive R.k R.size J hc Q hQ hq
    change R.h+R.j+R.g+freq (properUnselected A J Q) q ≤ R.k+1 at h
    omega
  have ha : ∀ p ∈ J, ∀ q ∈ J, Q p ⊆ Q q → p=q := by
    intro p hp q hq hs
    by_contra hne
    have hC : ∀ r ∈ ({q} : Finset α), r ∈ J ∧ r ≠ p ∧ Q p ⊆ Q r ∧ Q r ⊆ Q q := by
      intro r hr
      have he := Finset.mem_singleton.mp hr
      subst r
      exact ⟨hq,Ne.symm hne,hs,fun _ h => h⟩
    have hchain : ∀ r ∈ ({q} : Finset α), ∀ s ∈ ({q} : Finset α), Q r ⊆ Q s ∨ Q s ⊆ Q r := by
      intro r hr s hs'
      have er := Finset.mem_singleton.mp hr
      have es := Finset.mem_singleton.mp hs'
      subst r; subst s
      exact Or.inl (fun _ h => h)
    have h := common_chain_budget hQ hp hq hs ({q} : Finset α) hC hchain
      (fun r hr => hpairs r (hC r hr).1)
    have hp' := hbudget p hp
    simp only [Finset.card_singleton, mul_one] at h
    dsimp only [A] at hp'; omega
  change ∀ i∈J, ({i} : Finset α) ∈ occupied A J
  intro p hp
  have hpos : 0 < freq (properUnselected A J Q) p := by
    have hcard := Finset.card_erase_add_one hp
    have hJ : 2≤J.card := hj
    obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < (J.erase p).card by omega)
    have hq' := Finset.mem_erase.mp hq
    have hL := oneSide_width hQ ha hp hq'.2 _ (le_refl _)
    have hR := oneSide_width hQ ha hq'.2 hp t (hbudget q hq'.2)
    have hpair := pair_side_count (A := A) (Ne.symm hq'.1)
    have hp' := hpairs p hp
    dsimp only [A] at hpair hp' ⊢
    omega
  obtain ⟨B,hB⟩ := Finset.card_pos.mp hpos
  obtain ⟨hu,hBp⟩ := Finset.mem_filter.mp hB
  refine Finset.mem_image.mpr ⟨B,(proper_mem_v17 hu).1,?_⟩
  ext q
  rw [Finset.mem_singleton]
  constructor
  · intro hq
    obtain ⟨hBq,hqJ⟩ := Finset.mem_inter.mp hq
    apply Classical.byContradiction
    intro hn
    have hL := one_side_hit_v50 hQ ha hp hqJ ((hbudget p hp).trans h2) hu hBp hBq
    have hR := one_side_hit_v50 hQ ha hqJ hp ((hbudget q hqJ).trans h2) hu hBq hBp
    have hpair := pair_side_count (A := A) (Ne.symm hn)
    have hp' := hpairs p hp
    dsimp only [A] at hpair hp'
    omega
  · rintro rfl
    exact Finset.mem_inter.mpr ⟨hBp,hp⟩

#print axioms zero_trace_freq_v50
#print axioms root_trace_singletons_v50
end Frankl78
