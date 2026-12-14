import Frankl78.FourTraceBridge


namespace Frankl78
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

def traceRankV17 (J B : Finset α) : ℕ := (J.filter (fun i => i ∈ B)).card

def incomingV17 (A : Family α) (J : Finset α) (Q : α → Finset α)
    (B : Finset α) : Finset α :=
  (J.filter (fun i => i ∈ B)).filter
    (fun i => B.erase i ∈ A ∧ B.erase i ∉ selected J Q)

def outgoingV17 (A : Family α) (J : Finset α) (Q : α → Finset α)
    (B : Finset α) : Finset α :=
  (J \ B).filter (fun i => insert i B ∈ A ∧
    insert i B ∉ properUnselected A J Q)

def chargeV17 (A : Family α) (J : Finset α) (Q : α → Finset α)
    (B : Finset α) : ℕ := (incomingV17 A J Q B).card + (outgoingV17 A J Q B).card

theorem incidence_sum_v17 (U : Family α) (J : Finset α) :
    (∑ B ∈ U, traceRankV17 J B) = ∑ i ∈ J, freq U i := by
  classical
  calc
    _ = ∑ B ∈ U, ∑ i ∈ J, (if i∈B then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro B hB
      rw [Finset.sum_boole]
      rfl
    _ = ∑ i ∈ J, ∑ B ∈ U, (if i∈B then 1 else 0 : ℕ) := by rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_boole]
      rfl

theorem rank_le_card_v17 (J B : Finset α) : traceRankV17 J B≤J.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

theorem rank_insert_v17 {J B : Finset α} {i : α} (hi : i∈J) (hn : i∉B) :
    traceRankV17 J (insert i B)=traceRankV17 J B+1 := by
  have he : J.filter (fun q=>q∈insert i B)=insert i (J.filter (fun q=>q∈B)) := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_insert]
    constructor
    · rintro ⟨hq,h|h⟩
      · exact Or.inl h
      · exact Or.inr ⟨hq,h⟩
    · rintro (rfl|h)
      · exact ⟨hi,Or.inl rfl⟩
      · exact ⟨h.1,Or.inr h.2⟩
  unfold traceRankV17
  rw [he,Finset.card_insert_of_not_mem]
  exact fun h=>hn (Finset.mem_filter.mp h).2

theorem rank_erase_v17 {J B : Finset α} {i : α} (hi : i∈J) (hb : i∈B) :
    traceRankV17 J (B.erase i)+1=traceRankV17 J B := by
  have h := rank_insert_v17 (B:=B.erase i) hi (by simp)
  rw [Finset.insert_erase hb] at h
  exact h.symm

theorem rank_complement_v17 (J B : Finset α) :
    (J\B).card+traceRankV17 J B=J.card := by
  have h := Finset.card_filter_add_card_filter_not (s:=J) (fun i=>i∈B)
  have he : J.filter (fun i=>i∉B)=J\B := by ext i; simp
  rw [he] at h
  unfold traceRankV17
  omega

theorem incoming_rank_v17 (A : Family α) (J : Finset α) (Q : α→Finset α) (B : Finset α) :
    (incomingV17 A J Q B).card≤traceRankV17 J B :=
  Finset.card_le_card (Finset.filter_subset _ _)

theorem outgoing_rank_v17 (A : Family α) (J : Finset α) (Q : α→Finset α) (B : Finset α) :
    (outgoingV17 A J Q B).card+traceRankV17 J B≤J.card := by
  have h := Finset.card_le_card (Finset.filter_subset (fun i=>insert i B∈A ∧
    insert i B∉properUnselected A J Q) (J\B))
  have hc := rank_complement_v17 J B
  change (outgoingV17 A J Q B).card≤(J\B).card at h
  omega

theorem proper_mem_v17 {A : Family α} {J : Finset α} {Q : α→Finset α} {B : Finset α}
    (hB : B∈properUnselected A J Q) : B∈A ∧ ¬ J⊆B ∧ B∉selected J Q := by
  have h := Finset.mem_filter.mp hB
  exact ⟨h.1,h.2.2.1,h.2.2.2⟩

theorem proper_rank_pos_v17 {A : Family α} {J : Finset α} {Q : α→Finset α} {B : Finset α}
    (hB : B∈properUnselected A J Q) : 0<traceRankV17 J B := by
  obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hB).2.1
  exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr
    ⟨(Finset.mem_inter.mp hi).2,(Finset.mem_inter.mp hi).1⟩⟩

/-- A charged predecessor of rank at least two is another physical row of U. -/
theorem incoming_erase_mem_v17 {A : Family α} {J : Finset α} {Q : α→Finset α}
    {B : Finset α} (hB : B∈properUnselected A J Q) {i : α}
    (hi : i∈incomingV17 A J Q B) (hr : 2≤traceRankV17 J B) :
    B.erase i∈properUnselected A J Q := by
  have h := Finset.mem_filter.mp hi
  have h' := Finset.mem_filter.mp h.1
  have hcard := rank_erase_v17 h'.1 h'.2
  have hn : 0<traceRankV17 J (B.erase i) := by omega
  obtain ⟨b,hb⟩ := Finset.card_pos.mp hn
  refine Finset.mem_filter.mpr ⟨h.2.1,⟨b,Finset.mem_inter.mpr
    ⟨(Finset.mem_filter.mp hb).2,(Finset.mem_filter.mp hb).1⟩⟩,?_,h.2.2⟩
  intro hfull
  exact (proper_mem_v17 hB).2.1 (fun q hq=>Finset.mem_of_mem_erase (hfull hq))

/-- Erasing different present coordinates gives different physical rows. -/
theorem erase_injective_v17 {B : Finset α} {S : Finset α} (hs : S⊆B) :
    Set.InjOn (fun i=>B.erase i) S := by
  intro i hi j hj he
  by_contra hn
  have hmem : i∈B.erase j := Finset.mem_erase.mpr ⟨hn,hs hi⟩
  change B.erase i = B.erase j at he
  rw [←he] at hmem
  exact (by simp : i∉B.erase i) hmem

/-- Four distinct incoming predecessors of a row of rank at least five
would give a fifth occurrence of a coordinate not erased by any of them. -/
theorem incoming_three_v17 {A : Family α} {J : Finset α} {Q : α→Finset α}
    (hcap : ∀ i∈J, freq (properUnselected A J Q) i≤4)
    {B : Finset α} (hB : B∈properUnselected A J Q) (hr : 5≤traceRankV17 J B) :
    (incomingV17 A J Q B).card≤3 := by
  classical
  by_contra hn
  obtain ⟨D,hD,hDc⟩ := select_card_subset_v6 (incomingV17 A J Q B) 4 (by omega)
  let R := J.filter (fun i=>i∈B)
  have hDs : D⊆B := fun i hi=>(Finset.mem_filter.mp (Finset.mem_filter.mp (hD hi)).1).2
  obtain ⟨b,hb,hnb⟩ := pickOutsideV13 (S:=R) (P:=D) (by
    change 5≤R.card at hr; omega)
  let P := D.image (fun i=>B.erase i)
  have hPc : P.card=4 := by rw [Finset.card_image_of_injOn (erase_injective_v17 hDs),hDc]
  have hBP : B∉P := by
    intro h
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
    exact (by simp : i∉B.erase i) (he.symm ▸ hDs hi)
  have hsub : insert B P⊆column (properUnselected A J Q) b := by
    intro C hC
    rcases Finset.mem_insert.mp hC with rfl|hC
    · exact Finset.mem_filter.mpr ⟨hB,(Finset.mem_filter.mp hb).2⟩
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hC
      refine Finset.mem_filter.mpr ⟨incoming_erase_mem_v17 hB (hD hi) (by omega),?_⟩
      exact Finset.mem_erase.mpr ⟨fun e=>hnb (e.symm ▸ hi),(Finset.mem_filter.mp hb).2⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_not_mem hBP,hPc] at hc
  have hf := hcap b (Finset.mem_filter.mp hb).1
  change (column (properUnselected A J Q) b).card≤4 at hf
  omega

/-- The minimum selected rank controls outgoing edges. The source and target
are still actual rows. -/
theorem outgoing_requires_rank_v17 {A : Family α} {J : Finset α} {Q : α→Finset α}
    {B : Finset α} (hB : B∈properUnselected A J Q) (r : ℕ) (hr : r≤J.card)
    (hsel : ∀ T∈selected J Q, r≤traceRankV17 J T) :
    (outgoingV17 A J Q B).Nonempty → r≤traceRankV17 J B+1 := by
  rintro ⟨i,hi⟩
  have h := Finset.mem_filter.mp hi
  have hs := Finset.mem_sdiff.mp h.1
  have hcard := rank_insert_v17 hs.1 hs.2
  by_cases hf : J⊆insert i B
  · have he : J.filter (fun q=>q∈insert i B)=J := by
      ext q; simp only [Finset.mem_filter]; exact ⟨And.left,fun hq=>⟨hq,hf hq⟩⟩
    unfold traceRankV17 at hcard
    rw [he] at hcard
    unfold traceRankV17
    omega
  · have hS : insert i B∈selected J Q := by
      by_contra hn
      exact h.2.2 (Finset.mem_filter.mpr ⟨h.2.1,
        ⟨i,Finset.mem_inter.mpr ⟨by simp,hs.1⟩⟩,hf,hn⟩)
    have hR := hsel _ hS
    omega

theorem outgoing_zero_v17 {A : Family α} {J : Finset α} {Q : α→Finset α}
    {B : Finset α} (hB : B∈properUnselected A J Q) (r : ℕ) (hr : r≤J.card)
    (hsel : ∀ T∈selected J Q, r≤traceRankV17 J T)
    (hsmall : traceRankV17 J B+1<r) : (outgoingV17 A J Q B).card=0 := by
  by_contra hn
  have h := outgoing_requires_rank_v17 hB r hr hsel
    (Finset.card_pos.mp (by omega))
  omega

/-- Candidate per-row bound in the antichain. For rank five the bound may
be an equality at j=7; the later saturation argument must exclude it. -/
theorem antichain_charge_bound_v17 {A : Family α} {J : Finset α} {Q : α→Finset α}
    (hj : 7≤J.card) (hcap : ∀ i∈J, freq (properUnselected A J Q) i≤4)
    (hsel : ∀ T∈selected J Q, J.card-1≤traceRankV17 J T)
    {B : Finset α} (hB : B∈properUnselected A J Q) :
    chargeV17 A J Q B≤traceRankV17 J B ∧
    (6≤traceRankV17 J B → chargeV17 A J Q B<traceRankV17 J B) := by
  classical
  have hi := incoming_rank_v17 A J Q B
  have ho := outgoing_rank_v17 A J Q B
  have hr := rank_le_card_v17 J B
  unfold chargeV17
  by_cases hs : traceRankV17 J B≤4
  · have hz := outgoing_zero_v17 hB (J.card-1) (by omega) hsel (by omega)
    omega
  · have hi3 := incoming_three_v17 hcap hB (by omega)
    by_cases hz : (outgoingV17 A J Q B).card=0
    · omega
    · have hreq := outgoing_requires_rank_v17 hB (J.card-1) (by omega) hsel
        (Finset.card_pos.mp (by omega))
      omega

/-- The t=4 chain constraint already excludes every nonminimal coordinate
from U. This is the actual physical-source lemma, not a trace relaxation. -/
theorem nonminimal_no_unselected_v17 {A : Family α} {J : Finset α} {Q : α→Finset α}
    (hQ : ∀ i∈J, Threshold A i (Q i))
    (hcap : ∀ i∈J, freq (properUnselected A J Q) i≤4)
    (hpair : ∀ i∈J, 5≤(physicalSources A i).card)
    {p y : α} (hp : p∈J) (hy : y∈J) (hne : y≠p) (hpy : Q p⊆Q y) :
    freq (properUnselected A J Q) y=0 := by
  have hC : ∀ r∈({y}:Finset α), r∈J ∧ r≠p ∧ Q p⊆Q r ∧ Q r⊆Q y := by
    intro r hr
    have he := Finset.mem_singleton.mp hr
    subst r
    exact ⟨hy,hne,hpy,fun _ h=>h⟩
  have hc : ∀ r∈({y}:Finset α), ∀ s∈({y}:Finset α), Q r⊆Q s ∨ Q s⊆Q r := by
    intro r hr s hs
    have er := Finset.mem_singleton.mp hr
    have es := Finset.mem_singleton.mp hs
    subst r; subst s
    exact Or.inl (fun _ h=>h)
  have h := common_chain_budget hQ hp hy hpy ({y}:Finset α) hC hc
    (fun r hr=>hpair r (hC r hr).1)
  have hf := hcap p hp
  simp only [Finset.card_singleton,mul_one] at h
  omega

/-- Every unselected-source edge has exactly one charge: to its U target if
possible, otherwise to its U source. For the counting inequality it is
sufficient to inject the two classes into their respective charge fibres. -/
theorem charged_count_v17 {A : Family α} {J : Finset α} {Q : α→Finset α}
    (hj : 2≤J.card) (hsel : ∀ T∈selected J Q, 2≤traceRankV17 J T)
    (hpair : ∀ i∈J, 5≤(physicalSources A i).card)
    (hQ : ∀ i∈J, Threshold A i (Q i)) :
    4*J.card≤∑ B∈properUnselected A J Q, chargeV17 A J Q B := by
  classical
  let U := properUnselected A J Q
  have hdir : ∀ i∈J, 4≤(U.filter (fun B=>i∈incomingV17 A J Q B)).card+
      (U.filter (fun B=>i∈outgoingV17 A J Q B)).card := by
    intro i hi
    let S := unselectedSources A J Q i
    let X := S.filter (fun B=>insert i B∈U)
    let Y := S.filter (fun B=>insert i B∉U)
    have hX : X.card≤(U.filter (fun B=>i∈incomingV17 A J Q B)).card := by
      apply Finset.card_le_card_of_injOn (fun B:Finset α=>insert i B)
      · intro B hB
        have hx := Finset.mem_filter.mp hB
        have hs := Finset.mem_filter.mp hx.1
        have hp := Finset.mem_filter.mp hs.1
        refine Finset.mem_filter.mpr ⟨hx.2,Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hi,by simp⟩,?_⟩⟩
        simpa [hp.2.1] using And.intro hp.1 hs.2
      · intro B hB C hC he
        have hnb := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1).2.1
        have hnc := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1).2.1
        simpa [hnb,hnc] using congrArg (fun D:Finset α=>D.erase i) he
    have hY : Y.card≤(U.filter (fun B=>i∈outgoingV17 A J Q B)).card := by
      apply Finset.card_le_card
      intro B hB
      have hy := Finset.mem_filter.mp hB
      have hs := Finset.mem_filter.mp hy.1
      have hp := Finset.mem_filter.mp hs.1
      have hnon : (B∩J).Nonempty := by
        by_contra hn
        have he : J.filter (fun b=>b∈B)=∅ := by
          ext b
          constructor
          · intro hb
            have hbf := Finset.mem_filter.mp hb
            exact False.elim (hn ⟨b,Finset.mem_inter.mpr ⟨hbf.2,hbf.1⟩⟩)
          · intro hb
            exact False.elim (by simpa using hb)
        have hzero : traceRankV17 J B=0 := by simp [traceRankV17,he]
        have ht := rank_insert_v17 hi hp.2.1
        have hfull : ¬ J⊆insert i B := by
          intro hf
          have hJ : J.filter (fun b=>b∈insert i B)=J := by
            ext b; simp only [Finset.mem_filter]; exact ⟨And.left,fun hb=>⟨hb,hf hb⟩⟩
          unfold traceRankV17 at ht
          rw [hJ,he] at ht
          simp at ht
          omega
        have hS : insert i B∈selected J Q := by
          by_contra hns
          exact hy.2 (Finset.mem_filter.mpr ⟨hp.2.2,
            ⟨i,Finset.mem_inter.mpr ⟨by simp,hi⟩⟩,hfull,hns⟩)
        have h := hsel _ hS
        omega
      have hU : B∈U := Finset.mem_filter.mpr ⟨hp.1,hnon,
        fun hf=>hp.2.1 (hf hi),hs.2⟩
      exact Finset.mem_filter.mpr ⟨hU,Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hi,hp.2.1⟩,hp.2.2,hy.2⟩⟩
    have hpart := Finset.card_filter_add_card_filter_not (s:=S) (fun B=>insert i B∈U)
    change X.card+Y.card=S.card at hpart
    have h4 := four_unselected_sources hQ (hpair i hi)
    change 4≤S.card at h4
    omega
  have hsum := Finset.sum_le_sum hdir
  have htrans : ∀ g : Finset α→Finset α, (∀ B∈U, g B⊆J) →
      (∑ i∈J, (U.filter (fun B=>i∈g B)).card)=∑ B∈U, (g B).card := by
    intro g hg
    calc
      _ = ∑ i∈J, ∑ B∈U, (if i∈g B then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro i hi; rw [Finset.sum_boole]; rfl
      _ = ∑ B∈U, ∑ i∈J, (if i∈g B then 1 else 0 : ℕ) := by rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro B hB
        rw [Finset.sum_boole]
        change (J.filter (fun i => i ∈ g B)).card = (g B).card
        apply congrArg Finset.card
        ext i
        simp only [Finset.mem_filter]
        exact ⟨And.right,fun hi=>⟨hg B hB hi,hi⟩⟩
  have hin := htrans (incomingV17 A J Q) (fun B _ i hi=>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1)
  have hout := htrans (outgoingV17 A J Q) (fun B _ i hi=>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).1)
  rw [Finset.sum_add_distrib,hin,hout,←Finset.sum_add_distrib] at hsum
  simpa [U,chargeV17,Nat.mul_comm] using hsum

/-- Incidence equality in the antichain: all row and column inequalities
are tight, without any hypothesis about the number of physical trace copies. -/
theorem antichain_saturation_v17 {A : Family α} {J : Finset α} {Q : α→Finset α}
    (hj : 7≤J.card) (hQ : ∀ i∈J, Threshold A i (Q i))
    (hcap : ∀ i∈J, freq (properUnselected A J Q) i≤4)
    (hpair : ∀ i∈J, 5≤(physicalSources A i).card)
    (hsel : ∀ T∈selected J Q, J.card-1≤traceRankV17 J T) :
    (∀ B∈properUnselected A J Q, chargeV17 A J Q B=traceRankV17 J B) ∧
    (∀ i∈J, freq (properUnselected A J Q) i=4) := by
  classical
  let U := properUnselected A J Q
  have hlow := charged_count_v17 (by omega : 2≤J.card)
    (fun T hT=>by have h:=hsel T hT; omega) hpair hQ
  have hr : ∀ B∈U, chargeV17 A J Q B≤traceRankV17 J B :=
    fun B hB=>(antichain_charge_bound_v17 hj hcap hsel hB).1
  have hmid := Finset.sum_le_sum hr
  change ∀ i∈J, freq U i≤4 at hcap
  have hhigh := Finset.sum_le_sum hcap
  have heq := incidence_sum_v17 U J
  have hc : (∑ _i∈J, (4:ℕ))=4*J.card := by simp [Nat.mul_comm]
  rw [hc] at hhigh
  change 4*J.card≤∑ B∈U, chargeV17 A J Q B at hlow
  constructor
  · intro B hB
    by_contra hn
    have hlt : chargeV17 A J Q B<traceRankV17 J B := by have h:=hr B hB; omega
    have h := Finset.sum_lt_sum hr ⟨B,hB,hlt⟩
    omega
  · intro i hi
    by_contra hn
    have hlt : freq U i<4 := by have h:=hcap i hi; change ¬freq U i = 4 at hn; omega
    have h := Finset.sum_lt_sum hcap ⟨i,hi,hlt⟩
    rw [hc] at h
    omega

#print axioms charged_count_v17
#print axioms antichain_saturation_v17
#print axioms incoming_three_v17
#print axioms antichain_charge_bound_v17
#print axioms nonminimal_no_unselected_v17
end Frankl78
