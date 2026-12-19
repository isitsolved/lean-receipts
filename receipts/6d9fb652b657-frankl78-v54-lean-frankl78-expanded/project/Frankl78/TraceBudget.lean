import Frankl78.FivePairs
import Frankl78.Thresholds


namespace Frankl78
variable {α : Type*} [DecidableEq α]

def selected (J : Finset α) (Q : α → Finset α) : Family α := J.image Q

def fullTrace (A : Family α) (J : Finset α) : Family α :=
  A.filter (fun T => J ⊆ T)

def properUnselected (A : Family α) (J : Finset α) (Q : α → Finset α) : Family α :=
  A.filter (fun T => (T ∩ J).Nonempty ∧ ¬ J ⊆ T ∧ T ∉ selected J Q)

def physicalSources (A : Family α) (i : α) : Family α :=
  A.filter (fun T => i ∉ T ∧ insert i T ∈ A)

theorem selected_sub {A : Family α} {J : Finset α} {Q : α → Finset α}
    (hQ : ∀ q ∈ J, Threshold A q (Q q)) : selected J Q ⊆ A := by
  intro T hT
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hT
  exact (hQ q hq).1

theorem selected_full_disjoint {A : Family α} {J : Finset α} {Q : α → Finset α}
    (hQ : ∀ q ∈ J, Threshold A q (Q q)) : Disjoint (selected J Q) (fullTrace A J) := by
  apply Finset.disjoint_left.mpr
  intro T hT hF
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hT
  exact (hQ q hq).2.1 ((Finset.mem_filter.mp hF).2 hq)

/-- Cardinality of a downset of a selected threshold. -/
theorem threshold_ideal_card {A : Family α} {q : α} {R : Finset α}
    (hR : Threshold A q R) :
    (A.filter (fun T => T ⊆ R)).card + freq A q = A.card := by
  classical
  have he : A.filter (fun T => T ⊆ R) = A.filter (fun T => q ∉ T) := by
    ext T
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨ht,hs⟩
      exact ⟨ht,(absent_iff_below_threshold hR ht).mpr hs⟩
    · rintro ⟨ht,hn⟩
      exact ⟨ht,(absent_iff_below_threshold hR ht).mp hn⟩
  rw [he]
  unfold freq column
  have h := Finset.card_filter_add_card_filter_not (s := A) (fun T => q ∈ T)
  omega

/-- The trace budget itself. All hypotheses are explicit local statements,
    not axioms. No assumption about the order of the selected thresholds. -/
theorem common_trace_budget {A : Family α} {J : Finset α} {Q : α → Finset α}
    (hQ : ∀ q ∈ J, Threshold A q (Q q))
    (hinj : ∀ q ∈ J, ∀ r ∈ J, Q q = Q r → q = r)
    (c : ℕ) (hcap : ∀ q ∈ J, freq A q ≤ c) {i : α} (hi : i ∈ J) :
    J.card + (fullTrace A J).card + freq (properUnselected A J Q) i ≤ c+1 := by
  classical
  let S := selected J Q
  let G := fullTrace A J
  let U := column (properUnselected A J Q) i
  let L := S.filter (fun T => i ∉ T)
  have hiQ : Q i ∈ L := Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨i,hi,rfl⟩,(hQ i hi).2.1⟩
  obtain ⟨R,hRL,hmin⟩ := exists_min_rank L ⟨Q i,hiQ⟩
  have hR := Finset.mem_filter.mp hRL
  obtain ⟨q,hq,hqR⟩ := Finset.mem_image.mp hR.1
  have hQR : Threshold A q R := hqR ▸ hQ q hq
  let I := A.filter (fun T => T ⊆ R)
  have hRI : R ∈ I := Finset.mem_filter.mpr ⟨hQR.1,fun _ ht => ht⟩
  let W := I.erase R
  have hI := threshold_ideal_card hQR
  have hW : W.card + 1 = I.card := Finset.card_erase_add_one hRI
  have hS : S ⊆ A := selected_sub hQ
  have hG : G ⊆ A := fun T ht => (Finset.mem_filter.mp ht).1
  have hU : U ⊆ A := fun T ht => (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
  have hWA : W ⊆ A := fun T ht => (Finset.mem_filter.mp (Finset.mem_erase.mp ht).2).1
  have hSG : Disjoint S G := selected_full_disjoint hQ
  have hSU : Disjoint (S ∪ G) U := by
    apply Finset.disjoint_left.mpr
    intro T hTG hTU
    have hu := (Finset.mem_filter.mp (Finset.mem_filter.mp hTU).1).2
    rcases Finset.mem_union.mp hTG with hs | hg
    · exact hu.2.2 hs
    · exact hu.2.1 (Finset.mem_filter.mp hg).2
  have hWS : Disjoint W ((S ∪ G) ∪ U) := by
    apply Finset.disjoint_left.mpr
    intro T hTW hT
    have hw := Finset.mem_erase.mp hTW
    have ht := Finset.mem_filter.mp hw.2
    have hni : i ∉ T := fun hh => hR.2 (ht.2 hh)
    rcases Finset.mem_union.mp hT with hs | hu
    · rcases Finset.mem_union.mp hs with hs | hg
      · have hTL : T ∈ L := Finset.mem_filter.mpr ⟨hs,hni⟩
        have hrc := hmin T hTL
        have htc := Finset.card_le_card ht.2
        have he : T = R := Finset.eq_of_subset_of_card_le ht.2 hrc
        exact hw.1 he
      · exact hni ((Finset.mem_filter.mp hg).2 hi)
    · exact hni (Finset.mem_filter.mp hu).2
  have hsub : W ∪ ((S ∪ G) ∪ U) ⊆ A := by
    intro T ht
    rcases Finset.mem_union.mp ht with hw | ht
    · exact hWA hw
    rcases Finset.mem_union.mp ht with ht | hu
    · rcases Finset.mem_union.mp ht with hs | hg
      · exact hS hs
      · exact hG hg
    · exact hU hu
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hWS, Finset.card_union_of_disjoint hSU,
    Finset.card_union_of_disjoint hSG] at hcard
  have hs : S.card = J.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb he
    exact hinj a ha b hb he
  have hqcap := hcap q hq
  change I.card + freq A q = A.card at hI
  change J.card + G.card + U.card ≤ c+1
  omega

/-- A selected absence maximum can be a physical lower endpoint only in its
    own direction, even if selected thresholds are comparable. -/
theorem selected_source_direction {A : Family α} {q i : α} {R : Finset α}
    (hQ : Threshold A q R) (hR : R ∈ physicalSources A i) : q = i := by
  by_contra hn
  have hr := Finset.mem_filter.mp hR
  have hq : q ∉ insert i R := by simp [Finset.mem_insert,hn,hQ.2.1]
  have hs := hQ.2.2 (insert i R) hr.2.2 hq
  exact hr.2.1 (hs (by simp))

/-- The physical lower endpoints coincide with the doubled members. -/
theorem sources_eq_doubles (F : Family α) (i : α) :
    physicalSources F i = lower F i ∩ upper F i := by
  ext T
  constructor
  · intro hT
    have h := Finset.mem_filter.mp hT
    refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨h.1,h.2.1⟩,?_⟩
    refine Finset.mem_image.mpr ⟨insert i T, Finset.mem_filter.mpr ⟨h.2.2,by simp⟩,?_⟩
    simp [h.2.1]
  · intro hT
    have ht := Finset.mem_inter.mp hT
    have h := Finset.mem_filter.mp ht.1
    obtain ⟨B,hB,hBT⟩ := Finset.mem_image.mp ht.2
    have hb := Finset.mem_filter.mp hB
    have he : insert i T = B := by rw [← hBT]; exact Finset.insert_erase hb.2
    exact Finset.mem_filter.mpr ⟨h.1,h.2,he.symm ▸ hb.1⟩

/-- If i is common in the z-positive layer and i≠z, every i-pair is below z. -/
theorem common_sources_lower {F : Family α} {i z : α} (hne : i ≠ z)
    (hc : ∀ T ∈ upper F z, i ∈ T) :
    physicalSources F i = physicalSources (lower F z) i := by
  ext T
  constructor
  · intro hT
    have ht := Finset.mem_filter.mp hT
    have hn : z ∉ T := by
      intro hz
      have hm : T.erase z ∈ upper F z := Finset.mem_image.mpr
        ⟨T,Finset.mem_filter.mpr ⟨ht.1,hz⟩,rfl⟩
      exact ht.2.1 (Finset.mem_of_mem_erase (hc (T.erase z) hm))
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ht.1,hn⟩,ht.2.1,?_⟩
    exact Finset.mem_filter.mpr ⟨ht.2.2,by simp [Ne.symm hne,hn]⟩
  · intro hT
    have ht := Finset.mem_filter.mp hT
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht.1).1,ht.2.1,
      (Finset.mem_filter.mp ht.2.2).1⟩

/-- The local physical-pair hypothesis for common coordinates follows from
    V3's full five-pair lemma at the actual cut. -/
theorem common_five_sources {F : Family α} (hM : CardMinimal F)
    (hSupp : SupportMinimal F) (k : ℕ) (hm : F.card = 2*k+1)
    {i z : α} (hi : Active F i) (hne : i ≠ z)
    (hc : ∀ T ∈ upper F z, i ∈ T) :
    5 ≤ (physicalSources (lower F z) i).card := by
  rw [← common_sources_lower hne hc,sources_eq_doubles]
  exact five_physical_pairs hM hSupp i hi k hm

def unselectedSources (A : Family α) (J : Finset α) (Q : α → Finset α) (i : α) : Family α :=
  (physicalSources A i).filter (fun T => T ∉ selected J Q)

theorem four_unselected_sources {A : Family α} {J : Finset α} {Q : α → Finset α}
    (hQ : ∀ q ∈ J, Threshold A q (Q q)) {i : α}
    (hf : 5 ≤ (physicalSources A i).card) :
    4 ≤ (unselectedSources A J Q i).card := by
  classical
  let E := physicalSources A i
  let S := selected J Q
  have hsub : E.filter (fun T => T ∈ S) ⊆ {Q i} := by
    intro T ht
    have hh := Finset.mem_filter.mp ht
    obtain ⟨q,hq,hqT⟩ := Finset.mem_image.mp hh.2
    have he : q = i := selected_source_direction (hQ q hq) (hqT.symm ▸ hh.1)
    subst q
    simpa using hqT.symm
  have hcard := Finset.card_le_card hsub
  have hp := Finset.card_filter_add_card_filter_not (s := E) (fun T => T ∈ S)
  simp at hcard
  change 5 ≤ E.card at hf
  change 4 ≤ (E.filter (fun T => T ∉ S)).card
  omega

/-- If Q_p is below Q_i then every i-containing lower row contains p. -/
theorem common_trace_ideal {A : Family α} {J : Finset α} {Q : α → Finset α}
    (hQ : ∀ q ∈ J, Threshold A q (Q q)) {p i : α}
    (hp : p ∈ J) (hi : i ∈ J) (hs : Q p ⊆ Q i)
    {T : Finset α} (hT : T ∈ A) (hit : i ∈ T) : p ∈ T :=
  (Finset.mem_filter.mp (upper_column_transfer (hQ i hi) (hQ p hp) hs
    (Finset.mem_filter.mpr ⟨hT,hit⟩))).2

/-- Four endpoints per direction can be packed into a common ambient family
    if the endpoint families are pairwise disjoint. Proof by induction. -/
theorem four_packing {β : Type*} [DecidableEq β] (C : Finset β)
    (G : β → Family α) : ∀ W : Family α,
    (∀ r ∈ C, G r ⊆ W) →
    (∀ r ∈ C, ∀ s ∈ C, r ≠ s → Disjoint (G r) (G s)) →
    (∀ r ∈ C, 4 ≤ (G r).card) → 4*C.card ≤ W.card := by
  classical
  induction C using Finset.induction_on with
  | empty => intro W hs hd hc; simp
  | @insert r C hn ih =>
    intro W hs hd hc
    have hr : r ∈ insert r C := Finset.mem_insert_self _ _
    let W' := W \ G r
    have hsub : ∀ s ∈ C, G s ⊆ W' := by
      intro s hsc T ht
      have hs' : s ∈ insert r C := Finset.mem_insert.mpr (Or.inr hsc)
      have hne : s ≠ r := fun he => hn (he ▸ hsc)
      refine Finset.mem_sdiff.mpr ⟨hs s hs' ht,?_⟩
      intro htr
      exact Finset.disjoint_left.mp (hd s hs' r hr hne) ht htr
    have hdc : ∀ s ∈ C, ∀ t ∈ C, s ≠ t → Disjoint (G s) (G t) := by
      intro s hsc t htc hne
      exact hd s (Finset.mem_insert.mpr (Or.inr hsc)) t (Finset.mem_insert.mpr (Or.inr htc)) hne
    have hcc : ∀ s ∈ C, 4 ≤ (G s).card := fun s hsc => hc s (Finset.mem_insert.mpr (Or.inr hsc))
    have hpack := ih W' hsub hdc hcc
    have hd' : Disjoint W' (G r) := by
      apply Finset.disjoint_left.mpr
      intro T ht hg
      exact (Finset.mem_sdiff.mp ht).2 hg
    have hu : W' ∪ G r = W := by
      ext T
      simp only [W',Finset.mem_union,Finset.mem_sdiff]
      constructor
      · rintro (⟨hw,_⟩ | hg)
        · exact hw
        · exact hs r hr hg
      · intro hw
        by_cases hg : T ∈ G r
        · exact Or.inr hg
        · exact Or.inl ⟨hw,hg⟩
    have hsum : W'.card + (G r).card = W.card := by
      rw [← Finset.card_union_of_disjoint hd',hu]
    have hr4 := hc r hr
    rw [Finset.card_insert_of_not_mem hn]
    omega

/-- General chain inequality. C consists of the noninitial vertices in a
    chain from p to v. The set formulation also allows any subset of that chain. -/
theorem common_chain_budget {A : Family α} {J : Finset α} {Q : α → Finset α}
    (hQ : ∀ q ∈ J, Threshold A q (Q q)) {p v : α} (hp : p ∈ J) (hv : v ∈ J)
    (hpv : Q p ⊆ Q v) (C : Finset α)
    (hC : ∀ r ∈ C, r ∈ J ∧ r ≠ p ∧ Q p ⊆ Q r ∧ Q r ⊆ Q v)
    (hchain : ∀ r ∈ C, ∀ s ∈ C, Q r ⊆ Q s ∨ Q s ⊆ Q r)
    (hfive : ∀ r ∈ C, 5 ≤ (physicalSources A r).card) :
    4*C.card + freq (properUnselected A J Q) v ≤
      freq (properUnselected A J Q) p := by
  classical
  let U := properUnselected A J Q
  let G := unselectedSources A J Q
  let P := column U p
  let V := column U v
  let W := P \ V
  have hVP : V ⊆ P := by
    intro T ht
    have h := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨h.1,
      common_trace_ideal hQ hp hv hpv (Finset.mem_filter.mp h.1).1 h.2⟩
  have hGW : ∀ r ∈ C, G r ⊆ W := by
    intro r hr T ht
    have hc := hC r hr
    have h := Finset.mem_filter.mp ht
    have hT := Finset.mem_filter.mp h.1
    have hpr : p ∈ insert r T := common_trace_ideal hQ hp hc.1 hc.2.2.1 hT.2.2 (by simp)
    have hpt : p ∈ T := (Finset.mem_insert.mp hpr).resolve_left (Ne.symm hc.2.1)
    have hvt : v ∉ T := fun hvt => hT.2.1
      (common_trace_ideal hQ hc.1 hv hc.2.2.2 hT.1 hvt)
    have hTU : T ∈ U := Finset.mem_filter.mpr ⟨hT.1,
      ⟨⟨p,Finset.mem_inter.mpr ⟨hpt,hp⟩⟩,fun hsub => hT.2.1 (hsub hc.1),h.2⟩⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hTU,hpt⟩,
      fun hTV => hvt (Finset.mem_filter.mp hTV).2⟩
  have hdis : ∀ r ∈ C, ∀ s ∈ C, r ≠ s → Disjoint (G r) (G s) := by
    intro r hr s hs hne
    apply Finset.disjoint_left.mpr
    intro T ht ht'
    have hT := Finset.mem_filter.mp (Finset.mem_filter.mp ht).1
    have hT' := Finset.mem_filter.mp (Finset.mem_filter.mp ht').1
    rcases hchain r hr s hs with hrs | hsr
    · have hmem : r ∈ insert s T := common_trace_ideal hQ (hC r hr).1 (hC s hs).1 hrs hT'.2.2 (by simp)
      exact hT.2.1 ((Finset.mem_insert.mp hmem).resolve_left hne)
    · have hmem : s ∈ insert r T := common_trace_ideal hQ (hC s hs).1 (hC r hr).1 hsr hT.2.2 (by simp)
      exact hT'.2.1 ((Finset.mem_insert.mp hmem).resolve_left (Ne.symm hne))
  have hpack := four_packing C G W hGW hdis
    (fun r hr => four_unselected_sources hQ (hfive r hr))
  have hd : Disjoint W V := by
    apply Finset.disjoint_left.mpr
    intro T ht hv'
    exact (Finset.mem_sdiff.mp ht).2 hv'
  have he : W ∪ V = P := by
    ext T
    simp only [W,Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro (⟨hp',_⟩ | hv')
      · exact hp'
      · exact hVP hv'
    · intro hp'
      by_cases hv' : T ∈ V
      · exact Or.inr hv'
      · exact Or.inl ⟨hp',hv'⟩
  have hsum : W.card + V.card = P.card := by
    rw [← Finset.card_union_of_disjoint hd,he]
  change 4*C.card + V.card ≤ P.card
  omega

/-- A chain ending at v has the claimed residual incidence budget. -/
theorem chain_budget_endpoint {A : Family α} {J : Finset α} {Q : α → Finset α}
    (hQ : ∀ q ∈ J, Threshold A q (Q q)) {p v : α} (hp : p ∈ J) (hv : v ∈ J)
    (hpv : Q p ⊆ Q v) (C : Finset α)
    (hC : ∀ r ∈ C, r ∈ J ∧ r ≠ p ∧ Q p ⊆ Q r ∧ Q r ⊆ Q v)
    (hchain : ∀ r ∈ C, ∀ s ∈ C, Q r ⊆ Q s ∨ Q s ⊆ Q r)
    (hfive : ∀ r ∈ C, 5 ≤ (physicalSources A r).card)
    (t : ℕ) (hbudget : freq (properUnselected A J Q) p ≤ t) :
    4*C.card ≤ t ∧ freq (properUnselected A J Q) v ≤ t-4*C.card := by
  have h := common_chain_budget hQ hp hv hpv C hC hchain hfive
  omega

/-- A common threshold outside a down-set I must contain every element of I.
    This is the structural core of the ideal-restriction lemma. -/
theorem outside_threshold_contains_ideal {A : Family α} {J I : Finset α} {Q : α → Finset α}
    (hQ : ∀ q ∈ J, Threshold A q (Q q)) (hIJ : I ⊆ J)
    (hdown : ∀ i ∈ I, ∀ q ∈ J, Q q ⊆ Q i → q ∈ I)
    {q : α} (hq : q ∈ J) (hn : q ∉ I) : I ⊆ Q q := by
  intro i hi
  by_contra hni
  exact hn (hdown i hi q hq ((hQ i (hIJ hi)).2.2 (Q q) (hQ q hq).1 hni))

/-- Common-coordinate thresholds exist because the empty lower member exists. -/
theorem exists_common_thresholds {F : Family α} (hU : UC F)
    (he : (∅ : Finset α) ∈ F) (z : α) (J : Finset α) :
    ∃ Q : α → Finset α, ∀ i ∈ J, Threshold (lower F z) i (Q i) := by
  classical
  have hex : ∀ i : α, ∃ R, Threshold (lower F z) i R := by
    intro i
    exact exists_threshold (lower_UC hU z) i
      ⟨∅,Finset.mem_filter.mpr ⟨he,by simp⟩,by simp⟩
  exact ⟨fun i => Classical.choose (hex i),fun i _ => Classical.choose_spec (hex i)⟩

/-- An actually common coordinate of an active cut is active in F. -/
theorem active_of_common_cut {F : Family α} {z i : α} (hz : Active F z)
    (hc : ∀ T ∈ upper F z, i ∈ T) : Active F i := by
  obtain ⟨T,hTF,hzT⟩ := hz
  have hu : T.erase z ∈ upper F z := Finset.mem_image.mpr
    ⟨T,Finset.mem_filter.mpr ⟨hTF,hzT⟩,rfl⟩
  exact ⟨T,hTF,Finset.mem_of_mem_erase (hc _ hu)⟩

/-- In a support-minimal counterexample the lower thresholds of distinct
    common labels cannot coincide: their upper columns are already equal. -/
theorem common_threshold_injective {F : Family α} (hS : StrictCounterexample F)
    (hM : SupportMinimal F) {z : α} (hz : Active F z) (J : Finset α)
    (hc : ∀ i ∈ J, i ≠ z ∧ ∀ T ∈ upper F z, i ∈ T)
    (Q : α → Finset α) (hQ : ∀ i ∈ J, Threshold (lower F z) i (Q i)) :
    ∀ i ∈ J, ∀ q ∈ J, Q i = Q q → i = q := by
  intro i hi q hq he
  by_contra hn
  have hQi := hQ i hi
  have hQq : Threshold (lower F z) q (Q i) := he.symm ▸ hQ q hq
  have hL : column (lower F z) i = column (lower F z) q := by
    apply Finset.Subset.antisymm
    · exact upper_column_transfer hQi hQq (fun _ ht => ht)
    · exact upper_column_transfer hQq hQi (fun _ ht => ht)
  have hH : column (upper F z) i = column (upper F z) q := by
    ext T
    simp only [column,Finset.mem_filter]
    constructor
    · rintro ⟨hT,_⟩
      exact ⟨hT,(hc q hq).2 T hT⟩
    · rintro ⟨hT,_⟩
      exact ⟨hT,(hc i hi).2 T hT⟩
  exact no_duplicate_active_columns hS hM (active_of_common_cut hz (hc i hi).2) hn
    (layers_determine_columns (hc i hi).1 (hc q hq).1 hL hH)

/-- The common-coordinate budget connected to the actual cut of F.
    This is Lemma 5.1 before defining the slack by subtraction. -/
theorem actual_common_trace_budget {F : Family α} (hS : StrictCounterexample F)
    (hM : SupportMinimal F) {z : α} (hz : Active F z) (k : ℕ)
    (hm : F.card = 2*k+1) (J : Finset α)
    (hc : ∀ i ∈ J, i ≠ z ∧ ∀ T ∈ upper F z, i ∈ T)
    (Q : α → Finset α) (hQ : ∀ i ∈ J, Threshold (lower F z) i (Q i))
    {i : α} (hi : i ∈ J) :
    (upper F z).card + J.card + (fullTrace (lower F z) J).card +
      freq (properUnselected (lower F z) J Q) i ≤ k+1 := by
  have hh : (upper F z).card ≤ k := by
    have hzcap := hS.2.2 z hz
    rw [upper_card]
    omega
  have hcap : ∀ q ∈ J, freq (lower F z) q ≤ k-(upper F z).card := by
    intro q hq
    have hfreq := lower_upper_freq_identity F (hc q hq).1
    have hfull : column (upper F z) q = upper F z := by
      ext T
      simp only [column,Finset.mem_filter]
      exact ⟨And.left,fun ht => ⟨ht,(hc q hq).2 T ht⟩⟩
    have hf : freq (upper F z) q = (upper F z).card := by
      simp [freq,hfull]
    have hqc := hS.2.2 q (active_of_common_cut hz (hc q hq).2)
    omega
  have hj := common_trace_budget hQ (common_threshold_injective hS hM hz J hc Q hQ)
    (k-(upper F z).card) hcap hi
  omega

/-- The remaining scalar exceptions in Lemma 13.1. This is arithmetic,
    not a Lean proof of their finite enumeration. -/
theorem small_slack_exception_domain (j t : ℕ) (hj : 4 ≤ j) (ht : t ≤ 3)
    (hcount : (j-2)*(4-t) ≤ 2*t) :
    (j=4 ∧ t=2) ∨ (4≤j ∧ j≤8 ∧ t=3) := by
  have hcases : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
  rcases hcases with h|h|h|h <;> subst t <;> norm_num at hcount ⊢ <;> omega

#print axioms common_trace_budget
#print axioms common_five_sources
#print axioms common_chain_budget
#print axioms actual_common_trace_budget
#print axioms chain_budget_endpoint
end Frankl78
