import Frankl78.ThreeHitDirect

/-! V20: four different maximal projections suffice, irrespective of the
number of other maxima. The six available unordered pairs are counted in
Lean on finite sets of physical rows. -/
namespace Frankl78
open scoped Classical
set_option maxHeartbeats 1100000
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

private theorem sum_disjoint_blocks_v20 {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (S : Finset β) (f : β→Finset γ)
    (h : ∀ x∈S,∀ y∈S,x≠y→Disjoint (f x) (f y)) :
    (S.biUnion f).card=∑ x∈S,(f x).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have he : (insert x S).biUnion f=f x∪S.biUnion f := by
      ext y; simp only [Finset.mem_biUnion,Finset.mem_insert,Finset.mem_union]
      constructor
      · rintro ⟨z,hz,hzy⟩
        rcases hz with rfl|hz
        · exact Or.inl hzy
        · exact Or.inr ⟨z,hz,hzy⟩
      · rintro (hy|⟨z,hz,hy⟩)
        · exact ⟨x,Or.inl rfl,hy⟩
        · exact ⟨z,Or.inr hz,hy⟩
    have hd : Disjoint (f x) (S.biUnion f) := by
      apply Finset.disjoint_left.mpr
      intro y hy hz
      obtain ⟨z,hz,hzy⟩ := Finset.mem_biUnion.mp hz
      exact Finset.disjoint_left.mp (h x (Finset.mem_insert_self _ _) z
        (Finset.mem_insert.mpr (Or.inr hz)) (fun e=>hx (e.symm ▸ hz))) hy hzy
    rw [he,Finset.card_union_of_disjoint hd,Finset.sum_insert hx]
    rw [ih (fun a ha b hb hab=>h a (Finset.mem_insert.mpr (Or.inr ha)) b (Finset.mem_insert.mpr (Or.inr hb)) hab)]

private theorem card_two_distinct_v20 {β : Type*} [DecidableEq β] {S : Finset β}
    (h : 2≤S.card) : ∃ a∈S,∃ b∈S,a≠b := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<S.card by omega)
  obtain ⟨b,hb,hba⟩ := pickOutsideV13 (S:=S) (P:={a}) (by simpa using (show 1<S.card by omega))
  exact ⟨a,ha,b,hb,by simpa [eq_comm] using hba⟩

private theorem two_elements_card_v20 {β : Type*} [DecidableEq β] {S : Finset β} {x y : β}
    (hx : x∈S) (hy : y∈S) (hne : x≠y) : 2≤S.card := by
  have hsub : ({x,y}:Finset β)⊆S := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  simpa [hne] using Finset.card_le_card hsub

/-- All six pairs of anchors can be charged at most once. If the residual
has six positive rows, it must use exactly the six singleton coordinates
whose missing-anchor sets are the six distinct pairs. This cannot close. -/
theorem four_max_support_v20 {K P : Family α} {W : Finset α}
    (hcap : ∀ b∈W,freq K b≤3) (hj : CrownJoinV13 K W)
    (hPc : P.card=4) (hPK : P⊆K)
    (hm : ∀ C∈P, MaxProjectionV13 K W C)
    (hdiff : ∀ C∈P,∀ D∈P,C≠D → C∩W≠D∩W) :
    (coveredRows K W).card≤9 := by
  classical
  let G := K\P
  let A := coveredRows G W
  let I := W.filter (fun b=>0<freq G b)
  let miss : α→Family α := fun b=>P.filter (fun C=>b∉C)
  let block : α→Finset (Family α) := fun b=>(miss b).powersetCard 2
  let allPairs := P.powersetCard 2
  let U := I.biUnion block
  have hAG : A⊆G := by intro T hT; exact (Finset.mem_filter.mp hT).1
  have hG : G⊆K := Finset.sdiff_subset
  have hI (b : α) (hb : b∈I) : b∈W ∧ 0<freq G b := Finset.mem_filter.mp hb
  have hmiss (b : α) : (miss b).card+freq P b=4 := by
    have h := Finset.card_filter_add_card_filter_not (s:=P) (fun C=>b∈C)
    change freq P b+(miss b).card=P.card at h
    omega
  have hbounds : ∀ b∈I, 2≤(miss b).card ∧ (miss b).card≤4 ∧ freq G b+1≤(miss b).card := by
    intro b hb
    have hc := hcap b (hI b hb).1
    have hpos := (hI b hb).2
    have hs : freq G b + freq P b = freq K b := freq_split_v20 hPK b
    have he := hmiss b
    omega
  have hpair : ∀ C∈P,∀ D∈P,C≠D→(W\(C∪D)).card≤1 := by
    intro C hC D hD hne
    apply max_join_external_v20 hj (hm C hC) (hPK hD)
    intro hs
    exact (hdiff C hC D hD hne) ((hm D hD).2 C (hPK hC) hs)
  have hdis : ∀ b∈I,∀ c∈I,b≠c→Disjoint (block b) (block c) := by
    intro b hb c hc hbc
    apply Finset.disjoint_left.mpr
    intro Q hQb hQc
    obtain ⟨hsubb,hQcard⟩ := Finset.mem_powersetCard.mp hQb
    obtain ⟨hsubc,_⟩ := Finset.mem_powersetCard.mp hQc
    obtain ⟨C,hC,D,hD,hne⟩ := card_two_distinct_v20 (show 2≤Q.card by omega)
    obtain ⟨hCP,hCb⟩ := Finset.mem_filter.mp (hsubb hC)
    obtain ⟨hDP,hDb⟩ := Finset.mem_filter.mp (hsubb hD)
    have hCc := (Finset.mem_filter.mp (hsubc hC)).2
    have hDc := (Finset.mem_filter.mp (hsubc hD)).2
    have htwo : 2≤(W\(C∪D)).card := two_elements_card_v20
      (Finset.mem_sdiff.mpr ⟨(hI b hb).1,by simp [hCb,hDb]⟩)
      (Finset.mem_sdiff.mpr ⟨(hI c hc).1,by simp [hCc,hDc]⟩) hbc
    have h := hpair C hCP D hDP hne
    omega
  have hsum : U.card=∑ b∈I,(block b).card := sum_disjoint_blocks_v20 I block hdis
  have hUP : U⊆allPairs := by
    intro Q hQ
    obtain ⟨b,hb,hQb⟩ := Finset.mem_biUnion.mp hQ
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hQb
    exact Finset.mem_powersetCard.mpr ⟨fun C hC=>(Finset.mem_filter.mp (hs hC)).1,hc⟩
  have h42 : Nat.choose 4 2 = 6 := by decide
  have hall : allPairs.card=6 := by simp [allPairs,Finset.card_powersetCard,hPc,h42]
  have hbnd : ∀ b∈I,freq G b≤(block b).card := by
    intro b hb
    obtain ⟨hlo,hhi,hf⟩ := hbounds b hb
    have hcases : (miss b).card=2 ∨ (miss b).card=3 ∨ (miss b).card=4 := by omega
    rcases hcases with he|he|he <;> simp [block,Finset.card_powersetCard,he,h42] <;> omega
  have hstrict : ∀ b∈I,3≤(miss b).card→freq G b<(block b).card := by
    intro b hb hl
    obtain ⟨hlo,hhi,hf⟩ := hbounds b hb
    have hcases : (miss b).card=3 ∨ (miss b).card=4 := by omega
    rcases hcases with he|he <;> simp [block,Finset.card_powersetCard,he,h42] <;> omega
  have hsumcap := Finset.sum_le_sum hbnd
  have hcardU := Finset.card_le_card hUP
  have hcov : A=coveredRows G I := by
    ext T; simp only [A,coveredRows,Finset.mem_filter]
    constructor
    · rintro ⟨ht,b,hb,hbt⟩
      have hpos : 0<freq G b := Finset.card_pos.mpr ⟨T,Finset.mem_filter.mpr ⟨ht,hbt⟩⟩
      exact ⟨ht,b,Finset.mem_filter.mpr ⟨hb,hpos⟩,hbt⟩
    · rintro ⟨ht,b,hb,hbt⟩
      exact ⟨ht,b,(hI b hb).1,hbt⟩
  have hcovsum : A.card≤∑ b∈I,freq G b := by rw [hcov]; exact covered_le_incidence_v14 G I
  have hAsix : A.card≤6 := by omega
  have hAfive : A.card≤5 := by
    apply Classical.byContradiction
    intro hn
    have hAc : A.card=6 := by omega
    have hsumfreq : (∑ b∈I,freq G b)=6 := by omega
    have hsumblock : (∑ b∈I,(block b).card)=6 := by omega
    have hUI : U=allPairs := Finset.eq_of_subset_of_card_le hUP (by omega)
    have htwo : ∀ b∈I,(miss b).card=2 := by
      intro b hb
      obtain ⟨hlo,hhi,hf⟩ := hbounds b hb
      apply Classical.byContradiction
      intro he
      have hlt := Finset.sum_lt_sum hbnd ⟨b,hb,hstrict b hb (by omega)⟩
      omega
    have hfreq : ∀ b∈I,freq G b=1 := by
      intro b hb
      have h := (hbounds b hb).2.2
      have hp := (hI b hb).2
      have hh := htwo b hb
      omega
    have hIc : I.card=6 := by
      have he : (∑ b∈I,freq G b)=I.card := by
        calc
          _ = ∑ _b∈I,(1:ℕ) := Finset.sum_congr rfl hfreq
          _ = _ := by simp
      omega
    have hW : 6≤W.card := by exact le_trans (by omega : 6≤I.card) (Finset.card_le_card (Finset.filter_subset _ _))
    have hsame : ∀ b∈I, freq A b=freq G b := by
      intro b hb
      have he : column A b=column G b := by
        ext T
        simp only [column,Finset.mem_filter,A,coveredRows]
        constructor
        · rintro ⟨⟨ht,_⟩,hbt⟩; exact ⟨ht,hbt⟩
        · rintro ⟨ht,hbt⟩; exact ⟨⟨ht,b,(hI b hb).1,hbt⟩,hbt⟩
      simp [freq,he]
    have hsumr : (∑ T∈A,traceRankV48 I T)=6 := by
      rw [incidence_sum_v48]
      calc
        _ = ∑ b∈I,freq G b := Finset.sum_congr rfl hsame
        _ = _ := hsumfreq
    have hpos : ∀ T∈A, 1≤traceRankV48 I T := by
      intro T hT
      have ht : T∈coveredRows G I := hcov ▸ hT
      obtain ⟨hTG,b,hb,hbt⟩ : T∈G ∧ ∃ b∈I,b∈T := by simpa [coveredRows] using ht
      exact Finset.card_pos.mpr ⟨b,Finset.mem_filter.mpr ⟨hb,hbt⟩⟩
    have hrank : ∀ T∈A,traceRankV48 I T=1 := by
      intro T hT
      apply Classical.byContradiction
      intro he
      have hlt := Finset.sum_lt_sum (fun U hU=>hpos U hU)
        ⟨T,hT,(show (1:ℕ)<traceRankV48 I T by have h:=hpos T hT; omega)⟩
      simp [hAc] at hlt
      omega
    have hproj : ∀ T∈A, (T∩W).card=1 := by
      intro T hT
      have he : T∩W=I.filter (fun b=>b∈T) := by
        ext b
        simp only [Finset.mem_inter,Finset.mem_filter,I]
        constructor
        · rintro ⟨hbt,hbw⟩
          have hf : 0<freq G b := Finset.card_pos.mpr ⟨T,Finset.mem_filter.mpr ⟨hAG hT,hbt⟩⟩
          exact ⟨⟨hbw,hf⟩,hbt⟩
        · rintro ⟨⟨hbw,_⟩,hbt⟩; exact ⟨hbt,hbw⟩
      rw [he]; exact hrank T hT
    -- A chosen anchor sees the three pairs avoiding it. Since every pair
    -- is represented, these give at least three different coordinates.
    have hrankP : ∀ C∈P,3≤(C∩W).card := by
      intro C hC
      let pairs := (P.erase C).powersetCard 2
      have hpairc : pairs.card=3 := by
        have h := Finset.card_erase_add_one hC
        have hc : (P.erase C).card=3 := by omega
        simp [pairs,Finset.card_powersetCard,hc]
      have hrep : ∀ Q∈pairs,∃ b∈C∩W,miss b=Q := by
        intro Q hQ
        obtain ⟨hqs,hqc⟩ := Finset.mem_powersetCard.mp hQ
        have hQall : Q∈allPairs := Finset.mem_powersetCard.mpr ⟨fun D hD=>(Finset.mem_erase.mp (hqs hD)).2,hqc⟩
        have hQU : Q∈U := hUI.symm ▸ hQall
        obtain ⟨b,hb,hbQ⟩ := Finset.mem_biUnion.mp hQU
        obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hbQ
        have eq : Q=miss b := Finset.eq_of_subset_of_card_le hsub (by rw [htwo b hb,hcard])
        have hbc : b∈C := by
          apply Classical.byContradiction
          intro hn'
          have hCm : C∈miss b := Finset.mem_filter.mpr ⟨hC,hn'⟩
          have hCQ : C∈Q := eq.symm ▸ hCm
          exact (Finset.mem_erase.mp (hqs hCQ)).1 rfl
        exact ⟨b,Finset.mem_inter.mpr ⟨hbc,(hI b hb).1⟩,eq.symm⟩
      have hsub : pairs⊆(C∩W).image miss := by
        intro Q hQ
        obtain ⟨b,hb,he⟩ := hrep Q hQ
        exact Finset.mem_image.mpr ⟨b,hb,he⟩
      have h := Finset.card_le_card hsub
      have h' : ((C∩W).image miss).card≤(C∩W).card := Finset.card_image_le
      omega
    obtain ⟨T,hT,V,hV,hTV⟩ := card_two_distinct_v20 (show 2≤A.card by omega)
    have hprT := hproj T hT
    have hprV := hproj V hV
    have hne : T∩W≠V∩W := by
      intro he
      obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0<(T∩W).card by omega)
      have hbV : b∈V∩W := he ▸ hb
      have hf : 0<freq G b := Finset.card_pos.mpr ⟨T,Finset.mem_filter.mpr ⟨hAG hT,(Finset.mem_inter.mp hb).1⟩⟩
      have hbI : b∈I := Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hb).2,hf⟩
      have hcol : 2≤freq G b := two_elements_card_v20
        (Finset.mem_filter.mpr ⟨hAG hT,(Finset.mem_inter.mp hb).1⟩ : T∈column G b)
        (Finset.mem_filter.mpr ⟨hAG hV,(Finset.mem_inter.mp hbV).1⟩) hTV
      have hh := hfreq b hbI
      omega
    have hjoin : ((T∪V)∩W).card=2 := by
      have he : (T∪V)∩W=(T∩W)∪(V∩W) := by ext b; simp; tauto
      have hd : Disjoint (T∩W) (V∩W) := by
        apply Finset.disjoint_left.mpr
        intro b hb hv
        have hs : ({b}:Finset α)⊆T∩W := by simpa using hb
        have ht : ({b}:Finset α)=T∩W := Finset.eq_of_subset_of_card_le hs (by simp [hprT])
        have hs' : ({b}:Finset α)⊆V∩W := by simpa using hv
        have hv' : ({b}:Finset α)=V∩W := Finset.eq_of_subset_of_card_le hs' (by simp [hprV])
        exact hne (ht.symm.trans hv')
      rw [he,Finset.card_union_of_disjoint hd,hprT,hprV]
    have hmiss := rank_complement_v48 W (T∪V)
    have htrace : traceRankV48 W (T∪V)=2 := by
      have he : W.filter (fun b=>b∈T∪V)=(T∪V)∩W := by ext b; simp; tauto
      unfold traceRankV48; rwa [he]
    rcases hj T (hG (hAG hT)) V (hG (hAG hV)) with h|⟨B,hB,hp⟩
    · omega
    · have hBproj : (B∩W).card=2 := by rw [hp,hjoin]
      by_cases hBP : B∈P
      · have h := hrankP B hBP
        omega
      · have hBG : B∈G := Finset.mem_sdiff.mpr ⟨hB,hBP⟩
        obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0<(B∩W).card by omega)
        have hBA : B∈A := by
          simp only [A,coveredRows,Finset.mem_filter]
          exact ⟨hBG,b,(Finset.mem_inter.mp hb).2,(Finset.mem_inter.mp hb).1⟩
        have h := hproj B hBA
        omega
  have htotal : coveredRows K W⊆P∪A := by
    intro T ht
    obtain ⟨hT,b,hb,hbt⟩ : T∈K ∧ ∃ b∈W,b∈T := by simpa [coveredRows] using ht
    by_cases hTP : T∈P
    · exact Finset.mem_union.mpr (Or.inl hTP)
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hT,hTP⟩,b,hb,hbt⟩))
  have h := Finset.card_le_card htotal
  have hu := Finset.card_union_add_card_inter P A
  omega

#print axioms four_max_support_v20
end Frankl78
