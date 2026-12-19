import Frankl78.ScheduleGeometry
import Frankl78.TraceBudget


namespace Frankl78
variable {α : Type*} [DecidableEq α]

/-- A threshold of minimum rank among those below R(b) is globally minimal. -/
theorem exists_minimal_threshold_below (V : Finset α) (R : α → Finset α)
    {b : α} (hb : b ∈ V) :
    ∃ c ∈ V, R c ⊆ R b ∧ ∀ q ∈ V, R q ⊆ R c → R q = R c := by
  classical
  let P := V.filter (fun c => R c ⊆ R b)
  let S := P.image R
  have hbP : b ∈ P := Finset.mem_filter.mpr ⟨hb,fun _ h => h⟩
  have hn : S.Nonempty := ⟨R b,Finset.mem_image.mpr ⟨b,hbP,rfl⟩⟩
  obtain ⟨T,hT,hmin⟩ := exists_min_rank S hn
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hT
  have hc' := Finset.mem_filter.mp hc
  refine ⟨c,hc'.1,hc'.2,?_⟩
  intro q hq hsub
  have hqP : q ∈ P := Finset.mem_filter.mpr ⟨hq,fun y hy => hc'.2 (hsub hy)⟩
  exact Finset.eq_of_subset_of_card_le hsub (hmin (R q) (Finset.mem_image.mpr ⟨q,hqP,rfl⟩))

/-- All selected thresholds except R(c), and the top, carry a minimal c. -/
theorem minimal_threshold_frequency_lower {H K : Family α} {V : Finset α}
    {R : α → Finset α} {top : Finset α} {c : α}
    (hc : c ∈ V) (hK : K ⊆ H) (hR : ∀ q ∈ V, Threshold H q (R q))
    (hinj : Set.InjOn R (↑V : Set α))
    (hmin : ∀ q ∈ V, R q ⊆ R c → R q = R c)
    (htopH : top ∈ H) (htop : ∀ q ∈ V, q ∈ top)
    (hKtop : top ∉ K) (hKsel : ∀ q ∈ V, R q ∉ K) :
    V.card + freq K c ≤ freq H c := by
  classical
  let P := (V.erase c).image R
  let C := insert top P
  have hPH : P ⊆ column H c := by
    intro T hT
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hT
    have hq' := Finset.mem_erase.mp hq
    refine Finset.mem_filter.mpr ⟨(hR q hq'.2).1,?_⟩
    by_contra hn
    have hs := (hR c hc).2.2 (R q) (hR q hq'.2).1 hn
    exact hq'.1 (hinj hq'.2 hc (hmin q hq'.2 hs))
  have htP : top ∉ P := by
    intro ht
    obtain ⟨q,hq,he⟩ := Finset.mem_image.mp ht
    have hqV := (Finset.mem_erase.mp hq).2
    exact (hR q hqV).2.1 (he.symm ▸ htop q hqV)
  have hC : C ⊆ column H c := by
    intro T hT
    rcases Finset.mem_insert.mp hT with he | hp
    · subst T
      exact Finset.mem_filter.mpr ⟨htopH,htop c hc⟩
    · exact hPH hp
  have hPcard : P.card = (V.erase c).card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq he
    exact hinj (Finset.mem_erase.mp hp).2 (Finset.mem_erase.mp hq).2 he
  have hCcard : C.card = V.card := by
    change (insert top P).card = V.card
    rw [Finset.card_insert_of_not_mem htP,hPcard]
    exact Finset.card_erase_add_one hc
  have hdis : Disjoint C (column K c) := by
    apply Finset.disjoint_left.mpr
    intro T hT hTK
    have hk := (Finset.mem_filter.mp hTK).1
    rcases Finset.mem_insert.mp hT with he | hp
    · subst T; exact hKtop hk
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      exact hKsel q (Finset.mem_erase.mp hq).2 hk
  have htot : C ∪ column K c ⊆ column H c := by
    intro T hT
    rcases Finset.mem_union.mp hT with he | he
    · exact hC he
    · have ht := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨hK ht.1,ht.2⟩
  have h := Finset.card_le_card htot
  rw [Finset.card_union_of_disjoint hdis,hCcard] at h
  exact h

/-- v21 Proposition 3.2, the basic unused-support budget. -/
theorem basic_upper_frequency_budget {A H K : Family α} {V : Finset α}
    {R : α → Finset α} {top : Finset α} {k : ℕ}
    (hAbs : Absorbs A H) (hK : K ⊆ H)
    (hR : ∀ q ∈ V, Threshold H q (R q)) (hinj : Set.InjOn R (↑V : Set α))
    (htopH : top ∈ H) (htop : ∀ q ∈ V, q ∈ top)
    (hKtop : top ∉ K) (hKsel : ∀ q ∈ V, R q ∉ K)
    (hcap : ∀ q ∈ V, freq A q + freq H q ≤ k)
    {b : α} (hb : b ∈ V) : freq A b + freq K b + V.card ≤ k := by
  obtain ⟨c,hc,hsub,hmin⟩ := exists_minimal_threshold_below V R hb
  have hlo := threshold_frequency hAbs (hR b hb) (hR c hc) hsub
  have hhi := Finset.card_le_card (unused_column_transfer hK (hR b hb) (hR c hc) hsub)
  change freq K b ≤ freq K c at hhi
  have hhc := minimal_threshold_frequency_lower hc hK hR hinj hmin htopH htop hKtop hKsel
  have hcc := hcap c hc
  omega

/-- Offset conversion without truncated subtraction errors. -/
theorem unused_budget_to_deficit {a f M r d k δ : ℕ}
    (h1 : a+f+d ≤ k) (h2 : a+r=M) (h3 : M+d+δ=k) : f ≤ r+δ := by omega

/-- Five physical v-pairs inject into the v-positive, p-negative column
    if p implies v and the two coordinates are distinct. -/
theorem implication_gap_from_physical_pairs {F : Family α} {p v : α}
    (hpv : p ≠ v) (himp : ∀ T ∈ F, p ∈ T → v ∈ T)
    (hpair : 5 ≤ (physicalSources F v).card) : freq F p + 5 ≤ freq F v := by
  classical
  let D := physicalSources F v
  let S := D.image (fun T => insert v T)
  have hcol : column F p ⊆ column F v := by
    intro T hT
    have ht := Finset.mem_filter.mp hT
    exact Finset.mem_filter.mpr ⟨ht.1,himp T ht.1 ht.2⟩
  have hS : S ⊆ column F v \ column F p := by
    intro T hT
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hT
    have hb := Finset.mem_filter.mp hB
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hb.2.2,by simp⟩,?_⟩
    intro hpc
    have hp := (Finset.mem_filter.mp hpc).2
    have hpB : p ∈ B := by simpa [Finset.mem_insert,hpv] using hp
    exact hb.2.1 (himp B hb.1 hpB)
  have hcard : S.card = D.card := by
    apply Finset.card_image_of_injOn
    intro B hB C hC he
    have hb := (Finset.mem_filter.mp hB).2.1
    have hc := (Finset.mem_filter.mp hC).2.1
    have h := congrArg (fun T : Finset α => T.erase v) he
    simpa [hb,hc] using h
  have h := Finset.card_le_card hS
  rw [hcard] at h
  have hc := Finset.card_sdiff_add_card_eq_card hcol
  change (column F v \ column F p).card + freq F p = freq F v at hc
  change 5 ≤ D.card at hpair
  omega

/-- The length-two and cycle obstruction in Lemma 9.1. Shared sinks
    and shared sources still require their separate deletion arguments. -/
theorem no_two_implication_steps {F : Family α} {p v q : α}
    (hpv : p ≠ v) (hvq : v ≠ q)
    (h1 : ∀ T ∈ F, p ∈ T → v ∈ T)
    (h2 : ∀ T ∈ F, v ∈ T → q ∈ T)
    (hpairV : 5 ≤ (physicalSources F v).card)
    (hpairQ : 5 ≤ (physicalSources F q).card)
    (hspan : freq F q ≤ freq F p+8) : False := by
  have hgap1 := implication_gap_from_physical_pairs hpv h1 hpairV
  have hgap2 := implication_gap_from_physical_pairs hvq h2 hpairQ
  omega

/-- The zero offset is impossible throughout 1 ≤ s ≤ d, h=2d+s.
    The actual cut supplies the explicit decomposition, cap and distinctness
    assumptions. In particular this covers the top-offset cases (7,20)
    and (7,21); it does not prove the second offset or all their searches. -/
theorem no_zero_offset_in_band {F A H K : Family α} {V : Finset α}
    {R : α → Finset α} {top : Finset α} {k s : ℕ} {x : α}
    (hF : CardMinimal F) (hA : UC A) (hsmall : A.card < F.card)
    (hFsize : F.card = 2*k+1) (hcut : A.card+H.card=F.card)
    (hHk : H.card ≤ k) (hH : H.card = 2*V.card+s)
    (hs : 0 < s) (hsd : s ≤ V.card) (hd : 2 ≤ V.card) (hKsize : K.card+1=V.card+s)
    (hxV : x ∈ V) (hx : freq A x = k-V.card)
    (hAbs : Absorbs A H) (hK : K ⊆ H)
    (hR : ∀ q ∈ V, Threshold H q (R q)) (hinj : Set.InjOn R (↑V : Set α))
    (htopH : top ∈ H) (htop : ∀ q ∈ V, q ∈ top)
    (hKtop : top ∉ K) (hKsel : ∀ q ∈ V, R q ∉ K)
    (hcap : ∀ q ∈ V, freq A q + freq H q ≤ k)
    (hother : ∀ b ∉ V, freq A b ≤ k-H.card)
    (hpart : ∀ T ∈ H, T=top ∨ T ∈ K ∨ ∃ c ∈ V, T=R c)
    (hdet : ∀ T ∈ K, ∀ U ∈ K, (∀ b ∈ V, b ∈ T ↔ b ∈ U) → T=U) : False := by
  let M := k-V.card
  let r : α → ℕ := fun b => M-freq A b
  have hb : ∀ b ∈ V, freq A b + freq K b + V.card ≤ k :=
    fun b hb => basic_upper_frequency_budget hAbs hK hR hinj htopH htop hKtop hKsel hcap hb
  have hlev : ∀ b ∈ V, freq A b+r b=M := by
    intro b hb'
    have hh := hb b hb'
    dsimp [r,M]
    omega
  have hbud : ∀ b ∈ V, freq K b ≤ r b := by
    intro b hb'
    have hh := hb b hb'
    dsimp [r,M]
    omega
  have hxK : ∀ T ∈ K, x ∉ T := by
    intro T hT hxt
    have hfreq := freq_pos_of_active (F := K) (x := x) ⟨T,hT,hxt⟩
    have hh := hb x hxV
    omega
  have hsize : A.card+s=2*M+1 := by dsimp [M]; omega
  have hML : s < M := by dsimp [M]; omega
  have hrest : ∀ b ∉ V, freq A b ≤ M-s := by
    intro b hb'
    have hh := hother b hb'
    dsimp [M]
    omega
  exact zero_offset_schedule hF hA hsmall hsize hML hs hx hxK hlev hrest hbud
    hAbs hK hR htop hpart hdet (by omega) (by omega)

#print axioms basic_upper_frequency_budget
#print axioms implication_gap_from_physical_pairs
#print axioms no_zero_offset_in_band
end Frankl78
