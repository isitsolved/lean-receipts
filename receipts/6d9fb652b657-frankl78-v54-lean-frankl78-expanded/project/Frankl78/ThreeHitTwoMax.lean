import Frankl78.ThreeHitDirect

/-! V20: two maximal projections, including equal physical projections. -/
namespace Frankl78
open scoped Classical
set_option maxHeartbeats 1500000
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

private theorem cov_iff_two_v20 {G : Family α} {W T : Finset α} :
    T∈coveredRows G W ↔ T∈G ∧ ∃ x∈W,x∈T := by classical simp [coveredRows]

private theorem one_hit_unique_two_v20 {G : Family α} {T U : Finset α} {x : α}
    (h : freq G x≤1) (ht : T∈G) (hu : U∈G) (hx : x∈T) (hy : x∈U) : T=U := by
  classical
  apply Classical.byContradiction
  intro hn
  have hs : ({T,U}:Family α)⊆column G x := by
    intro B hb
    simp only [Finset.mem_insert,Finset.mem_singleton] at hb
    rcases hb with rfl|rfl
    · exact Finset.mem_filter.mpr ⟨ht,hx⟩
    · exact Finset.mem_filter.mpr ⟨hu,hy⟩
  have hc := Finset.card_le_card hs
  simp [hn] at hc
  change 2 ≤ freq G x at hc
  omega

/-- Nonempty positive rows under two maximal projections have two private
regions and a common region. Their physical multiplicity is at most nine. -/
theorem two_max_support_v20 {K : Family α} {W C D : Finset α}
    (hcap : ∀ b∈W,freq K b≤3) (hj : CrownJoinV13 K W)
    (hC : MaxProjectionV13 K W C) (hD : MaxProjectionV13 K W D)
    (hne : C∩W≠D∩W)
    (hcover : ∀ T∈K,T∩W⊆C∩W ∨ T∩W⊆D∩W) :
    (coveredRows K W).card≤9 := by
  classical
  let P : Family α := {C,D}
  let G := K\P
  let X := (W∩C)\D
  let Y := (W∩D)\C
  let I := W∩C∩D
  let A := coveredRows G X
  let B := coveredRows G Y
  let H := G.filter (fun T : Finset α =>∀ b∈X∪Y,b∉T)
  let Q := coveredRows H I
  have cd : C≠D := fun e=>hne (by rw [e])
  have hPK : P⊆K := by
    intro T hT
    simp only [P,Finset.mem_insert,Finset.mem_singleton] at hT
    rcases hT with rfl|rfl
    · exact hC.1
    · exact hD.1
  have hG : G⊆K := Finset.sdiff_subset
  have hH : H⊆G := Finset.filter_subset _ _
  have hxne : X.Nonempty := by
    apply Classical.byContradiction
    intro hn
    have hs : C∩W⊆D∩W := by
      intro b hb
      have hbc := Finset.mem_inter.mp hb
      by_cases hbd : b∈D
      · exact Finset.mem_inter.mpr ⟨hbd,hbc.2⟩
      · exact False.elim (hn ⟨b,by simp [X,hbc.1,hbc.2,hbd]⟩)
    exact hne ((hC.2 D hD.1 hs).symm)
  have hyne : Y.Nonempty := by
    apply Classical.byContradiction
    intro hn
    have hs : D∩W⊆C∩W := by
      intro b hb
      have hbd := Finset.mem_inter.mp hb
      by_cases hbc : b∈C
      · exact Finset.mem_inter.mpr ⟨hbc,hbd.2⟩
      · exact False.elim (hn ⟨b,by simp [Y,hbd.1,hbd.2,hbc]⟩)
    exact hne (hD.2 C hC.1 hs)
  have capX : ∀ b∈X,freq G b≤2 := by
    intro b hb
    have hw : b∈W := by simp [X] at hb; exact hb.1.1
    have hc : b∈C := by simp [X] at hb; exact hb.1.2
    have hd : b∉D := by simp [X] at hb; exact hb.2
    have h : freq G b + freq P b = freq K b := freq_split_v20 hPK b
    have hp : freq P b=1 := by simp [freq,column,Finset.filter_insert,Finset.filter_singleton,P,cd,hc,hd]
    have hh := hcap b hw
    omega
  have capY : ∀ b∈Y,freq G b≤2 := by
    intro b hb
    have hw : b∈W := by simp [Y] at hb; exact hb.1.1
    have hc : b∉C := by simp [Y] at hb; exact hb.2
    have hd : b∈D := by simp [Y] at hb; exact hb.1.2
    have h : freq G b + freq P b = freq K b := freq_split_v20 hPK b
    have hp : freq P b=1 := by simp [freq,column,Finset.filter_insert,Finset.filter_singleton,P,cd,hc,hd]
    have hh := hcap b hw
    omega
  have capI : ∀ b∈I,freq G b≤1 := by
    intro b hb
    have hw : b∈W := by simp only [I,Finset.mem_inter] at hb; exact hb.1.1
    have hc : b∈C := by simp only [I,Finset.mem_inter] at hb; exact hb.1.2
    have hd : b∈D := by simp only [I,Finset.mem_inter] at hb; exact hb.2
    have h : freq G b + freq P b = freq K b := freq_split_v20 hPK b
    have hp : freq P b=2 := by simp [freq,column,Finset.filter_insert,Finset.filter_singleton,P,cd,hc,hd]
    have hh := hcap b hw
    omega
  have hx : X⊆W\D := by intro b hb; simp [X] at hb ⊢; tauto
  have hy : Y⊆W\C := by intro b hb; simp [Y] at hb ⊢; tauto
  have hA : A.card≤4 := by
    apply near_group_count_v20 (q:=2) capX
    intro T ht
    obtain ⟨hT,b,hb,hbt⟩ := cov_iff_two_v20.mp ht
    exact omitted_group_near_v20 hj hD hx (cov_iff_two_v20.mpr ⟨hG hT,b,hb,hbt⟩)
  have hB : B.card≤4 := by
    apply near_group_count_v20 (q:=2) capY
    intro T ht
    obtain ⟨hT,b,hb,hbt⟩ := cov_iff_two_v20.mp ht
    exact omitted_group_near_v20 hj hC hy (cov_iff_two_v20.mpr ⟨hG hT,b,hb,hbt⟩)
  have containedX {T : Finset α} {b : α} (ht : T∈K) (hb : b∈X) (hbt : b∈T) : T∩W⊆C∩W := by
    have hw : b∈W := by simp [X] at hb; exact hb.1.1
    rcases hcover T ht with h|h
    · exact h
    · have hd := (Finset.mem_inter.mp (h (Finset.mem_inter.mpr ⟨hbt,hw⟩))).1
      simp [X] at hb; exact False.elim (hb.2 hd)
  have containedY {T : Finset α} {b : α} (ht : T∈K) (hb : b∈Y) (hbt : b∈T) : T∩W⊆D∩W := by
    have hw : b∈W := by simp [Y] at hb; exact hb.1.1
    rcases hcover T ht with h|h
    · have hc := (Finset.mem_inter.mp (h (Finset.mem_inter.mpr ⟨hbt,hw⟩))).1
      simp [Y] at hb; exact False.elim (hb.2 hc)
    · exact h
  have full : (∀ T∈A,X⊆T) ∨ (∀ T∈B,Y⊆T) := by
    apply Classical.byContradiction
    intro hn
    have hNA : ¬∀ T∈A,X⊆T := fun h=>hn (Or.inl h)
    have hNB : ¬∀ T∈B,Y⊆T := fun h=>hn (Or.inr h)
    have eA : ∃ T∈A,¬X⊆T := by
      apply Classical.byContradiction
      intro h
      push_neg at h
      exact hNA h
    have eB : ∃ U∈B,¬Y⊆U := by
      apply Classical.byContradiction
      intro h
      push_neg at h
      exact hNB h
    obtain ⟨T,ht,hnsT⟩ := eA
    obtain ⟨U,hu,hnsU⟩ := eB
    have exT : ∃ b∈X,b∉T := by
      apply Classical.byContradiction
      intro h
      push_neg at h
      exact hnsT h
    have exU : ∃ c∈Y,c∉U := by
      apply Classical.byContradiction
      intro h
      push_neg at h
      exact hnsU h
    obtain ⟨b,hb,hbt⟩ := exT
    obtain ⟨c,hc,hcu⟩ := exU
    obtain ⟨htG,x,hx',hxt⟩ := cov_iff_two_v20.mp ht
    obtain ⟨huG,y,hy',hyu⟩ := cov_iff_two_v20.mp hu
    have hbW : b∈W := by simp [X] at hb; exact hb.1.1
    have hcW : c∈W := by simp [Y] at hc; exact hc.1.1
    have hbU : b∉U := by
      intro h
      have hd := (Finset.mem_inter.mp (containedY (hG huG) hy' hyu (Finset.mem_inter.mpr ⟨h,hbW⟩))).1
      simp [X] at hb; exact hb.2 hd
    have hcT : c∉T := by
      intro h
      have hd := (Finset.mem_inter.mp (containedX (hG htG) hx' hxt (Finset.mem_inter.mpr ⟨h,hcW⟩))).1
      simp [Y] at hc; exact hc.2 hd
    have hbc : b≠c := by intro e; subst c; simp [X,Y] at hb hc; exact hb.2 hc.1.2
    have hmiss : ({b,c}:Finset α)⊆W\(T∪U) := by
      intro q hq
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl <;> simp [hbW,hcW,hbt,hbU,hcT,hcu]
    have hm := Finset.card_le_card hmiss
    simp [hbc] at hm
    rcases hj T (hG htG) U (hG huG) with hcrown|⟨V,hV,hproj⟩
    · omega
    · have xW : x∈W := by simp [X] at hx'; exact hx'.1.1
      have yW : y∈W := by simp [Y] at hy'; exact hy'.1.1
      have xV : x∈V∩W := by rw [hproj]; exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl hxt),xW⟩
      have yV : y∈V∩W := by rw [hproj]; exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hyu),yW⟩
      rcases hcover V hV with h|h
      · have hc' := (Finset.mem_inter.mp (h yV)).1
        simp [Y] at hy'; exact hy'.2 hc'
      · have hd' := (Finset.mem_inter.mp (h xV)).1
        simp [X] at hx'; exact hx'.2 hd'
  have hfull : A.card≤2 ∨ B.card≤2 := by
    rcases full with h|h
    · obtain ⟨b,hb⟩ := hxne
      left
      have hs : A⊆column G b := by
        intro T ht
        exact Finset.mem_filter.mpr ⟨(cov_iff_two_v20.mp ht).1,h T ht hb⟩
      exact le_trans (Finset.card_le_card hs) (capX b hb)
    · obtain ⟨b,hb⟩ := hyne
      right
      have hs : B⊆column G b := by
        intro T ht
        exact Finset.mem_filter.mpr ⟨(cov_iff_two_v20.mp ht).1,h T ht hb⟩
      exact le_trans (Finset.card_le_card hs) (capY b hb)
  have hQ : Q.card≤1 := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨T,ht⟩ := Finset.card_pos.mp (show 0<Q.card by omega)
    obtain ⟨U,hu,hut⟩ := pickOutsideV13 (S:=Q) (P:={T}) (by simpa using (show 1<Q.card by omega))
    obtain ⟨htH,x,hx',hxt⟩ := cov_iff_two_v20.mp ht
    obtain ⟨huH,y,hy',hyu⟩ := cov_iff_two_v20.mp hu
    have htG := hH htH
    have huG := hH huH
    have hneTU : T≠U := by simpa [eq_comm] using hut
    obtain ⟨b,hb⟩ := hxne
    obtain ⟨c,hc⟩ := hyne
    have hbW : b∈W := by simp [X] at hb; exact hb.1.1
    have hcW : c∈W := by simp [Y] at hc; exact hc.1.1
    have bT := (Finset.mem_filter.mp htH).2 b (Finset.mem_union.mpr (Or.inl hb))
    have bU := (Finset.mem_filter.mp huH).2 b (Finset.mem_union.mpr (Or.inl hb))
    have cT := (Finset.mem_filter.mp htH).2 c (Finset.mem_union.mpr (Or.inr hc))
    have cU := (Finset.mem_filter.mp huH).2 c (Finset.mem_union.mpr (Or.inr hc))
    have hbc : b≠c := by intro e; subst c; simp [X,Y] at hb hc; exact hb.2 hc.1.2
    have hs : ({b,c}:Finset α)⊆W\(T∪U) := by
      intro q hq
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl <;> simp [hbW,hcW,bT,bU,cT,cU]
    have hm := Finset.card_le_card hs
    simp [hbc] at hm
    rcases hj T (hG htG) U (hG huG) with h|⟨V,hV,hproj⟩
    · omega
    · have bV : b∉V := by
        intro h
        have hz : b∈V∩W := Finset.mem_inter.mpr ⟨h,hbW⟩
        rw [hproj] at hz
        exact (Finset.mem_union.mp (Finset.mem_inter.mp hz).1).elim bT bU
      have cV : c∉V := by
        intro h
        have hz : c∈V∩W := Finset.mem_inter.mpr ⟨h,hcW⟩
        rw [hproj] at hz
        exact (Finset.mem_union.mp (Finset.mem_inter.mp hz).1).elim cT cU
      have hVC : V≠C := fun e=>bV (e.symm ▸ (show b∈C by simp [X] at hb; exact hb.1.2))
      have hVD : V≠D := fun e=>cV (e.symm ▸ (show c∈D by simp [Y] at hc; exact hc.1.2))
      have hVG : V∈G := by simp [G,P,hV,hVC,hVD]
      have xW : x∈W := by simp only [I,Finset.mem_inter] at hx'; exact hx'.1.1
      have yW : y∈W := by simp only [I,Finset.mem_inter] at hy'; exact hy'.1.1
      have xV : x∈V := by
        have hx0 : x∈V∩W := by rw [hproj]; exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl hxt),xW⟩
        exact (Finset.mem_inter.mp hx0).1
      have yV : y∈V := by
        have hy0 : y∈V∩W := by rw [hproj]; exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hyu),yW⟩
        exact (Finset.mem_inter.mp hy0).1
      exact hneTU ((one_hit_unique_two_v20 (capI x hx') htG hVG hxt xV).trans
        (one_hit_unique_two_v20 (capI y hy') huG hVG hyu yV).symm)
  have hcov : coveredRows G W⊆(A∪B)∪Q := by
    intro T ht
    obtain ⟨hTG,b,hb,hbt⟩ := cov_iff_two_v20.mp ht
    by_cases hAB : T∈A∨T∈B
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr hAB))
    · have hT : T∈H := by
        refine Finset.mem_filter.mpr ⟨hTG,?_⟩
        intro c hc hct
        rcases Finset.mem_union.mp hc with h|h
        · exact hAB (Or.inl (cov_iff_two_v20.mpr ⟨hTG,c,h,hct⟩))
        · exact hAB (Or.inr (cov_iff_two_v20.mpr ⟨hTG,c,h,hct⟩))
      have hin : b∈I := by
        have hno : b∉X∪Y := fun h=>(Finset.mem_filter.mp hT).2 b h hbt
        have hseen : b∈C∨b∈D := by
          have h0 : b∈T∩W := Finset.mem_inter.mpr ⟨hbt,hb⟩
          rcases hcover T (hG hTG) with h|h
          · exact Or.inl (Finset.mem_inter.mp (h h0)).1
          · exact Or.inr (Finset.mem_inter.mp (h h0)).1
        by_cases hc : b∈C <;> by_cases hd : b∈D <;>
          simp [X,Y,I,hb,hc,hd] at hno hseen ⊢
      exact Finset.mem_union.mpr (Or.inr (cov_iff_two_v20.mpr ⟨hT,b,hin,hbt⟩))
  have hcnt := Finset.card_le_card hcov
  have h1 := Finset.card_union_add_card_inter A B
  have h2 := Finset.card_union_add_card_inter (A∪B) Q
  have hres : 2+A.card+B.card+Q.card≤9 := two_max_arithmetic_v20 hA hB hQ hfull
  have htotal : coveredRows K W⊆P∪coveredRows G W := by
    intro T ht
    obtain ⟨hT,b,hb,hbt⟩ := cov_iff_two_v20.mp ht
    by_cases hp : T∈P
    · exact Finset.mem_union.mpr (Or.inl hp)
    · exact Finset.mem_union.mpr (Or.inr (cov_iff_two_v20.mpr ⟨Finset.mem_sdiff.mpr ⟨hT,hp⟩,b,hb,hbt⟩))
  have ht := Finset.card_le_card htotal
  have hu := Finset.card_union_add_card_inter P (coveredRows G W)
  have hp : P.card=2 := by simp [P,cd]
  omega

#print axioms two_max_support_v20
end Frankl78
