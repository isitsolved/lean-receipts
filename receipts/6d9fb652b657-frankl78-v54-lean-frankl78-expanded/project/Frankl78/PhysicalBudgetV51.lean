import Frankl78.TraceCreditV51
namespace Frankl78.Low51
variable {α : Type*} [DecidableEq α] {A : Family α} {J : Finset α} {Q : α → Finset α}
set_option maxHeartbeats 3000000

theorem restricted_charge (hj : 2≤J.card) (hsel : ∀ T∈selected J Q, 2≤traceRankV17 J T)
    (hpair : ∀ i∈J, 5≤(physicalSources A i).card)
    (hQ : ∀ i∈J, Threshold A i (Q i)) (V : Finset α) (hv : V⊆J) :
    4*V.card ≤ ∑ B∈properUnselected A J Q,
      (((incomingV17 A J Q B)∩V).card + ((outgoingV17 A J Q B)∩V).card) := by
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
            exact False.elim (by simp at hb)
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
  have hsum := Finset.sum_le_sum (s:=V) (fun i hi=>hdir i (hv hi))
  have htrans : ∀ g : Finset α→Finset α,
      (∑ i∈V, (U.filter (fun B=>i∈g B)).card)=∑ B∈U, (g B∩V).card := by
    intro g
    calc
      _ = ∑ i∈V, ∑ B∈U, (if i∈g B then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro i hi; rw [Finset.sum_boole]; rfl
      _ = ∑ B∈U, ∑ i∈V, (if i∈g B then 1 else 0 : ℕ) := by rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro B hB
        rw [Finset.sum_boole,Nat.cast_id,show V.filter (fun i=>i∈g B)=g B∩V by ext;simp [and_comm]]
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.sum_add_distrib,
    htrans (incomingV17 A J Q),htrans (outgoingV17 A J Q),Nat.mul_comm] at hsum
  rw [Finset.sum_add_distrib]
  exact hsum

theorem physical_budget (hQ : ∀ i∈J, Threshold A i (Q i)) {t : ℕ}
    (hb : ∀ i∈J, freq (properUnselected A J Q) i ≤ t)
    (hpair : ∀ i∈J, 5≤(physicalSources A i).card) {l : ℕ} (hl : 3≤l)
    (hj : l+1≤J.card) (hn : J.card≤3*(l-2)+(singles A J).card)
    (h : (l+(singles A J).card+2)*t < 2*(properUnselected A J Q).card) :
    4*(J.card-(singles A J).card)+6*(properUnselected A J Q).card ≤
      3*((J.card+(singles A J).card)*t) := by
  let S := singles A J
  let V := J \ S
  let P := properUnselected A J Q
  have hs : S⊆J := Finset.filter_subset _ _
  have hv : V.card+S.card=J.card := Finset.card_sdiff_add_card_eq_card hs
  have hsel := selected_rank hQ hb h
  have hh := restricted_charge (by omega : 2≤J.card)
    (fun T ht => le_trans (by omega : 2≤l+1) (hsel T ht)) hpair hQ V Finset.sdiff_subset
  have hr : ∀ T∈P, (((incomingV17 A J Q T)∩V).card + ((outgoingV17 A J Q T)∩V).card) ≤
      3*credit S (traceOf J T) := by
    intro T ht
    let I := incomingV17 A J Q T
    let O := outgoingV17 A J Q T
    let D := traceOf J T
    have hi : ∀ i∈I, i∈D := fun i h => by
      obtain ⟨hij,hit⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp h).1
      exact Finset.mem_inter.mpr ⟨hit,hij⟩
    have hsize : (I∩V).card+(O∩V).card ≤ V.card := by
      have hd : Disjoint (I∩V) (O∩V) := by
        apply Finset.disjoint_left.mpr
        intro i hi' ho'
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp ho').1).1).2
          (Finset.mem_inter.mp (hi i (Finset.mem_inter.mp hi').1)).1
      rw [←Finset.card_union_of_disjoint hd]
      exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
    change (I∩V).card+(O∩V).card ≤ 3*credit S D
    unfold credit
    have hid : traceRankV17 J T=D.card := rank_ident J T
    change J.card≤3*(l-2)+S.card at hn
    by_cases hlo : l≤D.card
    · omega
    have ho : O.card=0 := outgoing_zero_v17 ht (l+1) hj hsel (by omega)
    have ho' : (O∩V).card ≤ O.card := Finset.card_le_card Finset.inter_subset_left
    have hi' : (I∩V).card ≤ D.card := Finset.card_le_card
      (Finset.Subset.trans Finset.inter_subset_left (show I⊆D from fun i hi'=>hi i hi'))
    by_cases he : (I∩V).Nonempty
    · obtain ⟨i,him⟩ := he
      obtain ⟨hii,hiv⟩ := Finset.mem_inter.mp him
      obtain ⟨hij,his⟩ := Finset.mem_sdiff.mp hiv
      have hiT := (Finset.mem_inter.mp (hi i hii)).1
      have hiA := (Finset.mem_filter.mp hii).2.1
      have hde : traceOf J (T.erase i) = D.erase i := by
        ext j;simp [D,traceOf,and_assoc]
      have hrk := Finset.card_erase_add_one (hi i hii)
      have h1 : D.card≠1 := by
        intro h1
        have hd1 : D={i} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hi i hii,fun j hj=>(Finset.card_le_one.mp (by omega : D.card≤1)) j hj i (hi i hii)⟩
        exact his (Finset.mem_filter.mpr ⟨hij,Finset.mem_image.mpr ⟨T,(proper_mem_v17 ht).1,hd1⟩⟩)
      by_cases h2 : D.card=2
      · obtain ⟨j,he⟩ := Finset.card_eq_one.mp (show (D.erase i).card=1 by omega)
        have hjd : j∈D := Finset.mem_of_mem_erase (show j∈D.erase i by rw [he];simp)
        have hjs : j∈S := Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hjd).2,
          Finset.mem_image.mpr ⟨_,hiA,hde.trans he⟩⟩
        have := Finset.card_pos.mpr (show (D∩S).Nonempty from ⟨j,Finset.mem_inter.mpr ⟨hjd,hjs⟩⟩)
        omega
      omega
    rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.card_empty]
    omega
  have hsum := hh.trans (Finset.sum_le_sum hr)
  rw [←Finset.mul_sum] at hsum
  have hcr : (∑ T∈P,(2+credit S (traceOf J T))) ≤ (J.card+S.card)*t := by
    have he : (∑ T∈P,(2+credit S (traceOf J T))) = ∑ T∈P, ((T∩J).card+(T∩S).card) := by
      apply Finset.sum_congr rfl
      intro T ht
      have h := trace_mass (A:=A) (J:=J) (Q:=Q)
        (show traceOf J T ∈ occupied P J from Finset.mem_image_of_mem _ ht)
      unfold credit traceOf
      change 2≤(T∩J).card+((T∩J)∩S).card at h
      rw [Finset.inter_assoc,Finset.inter_eq_right.mpr hs] at h
      rw [Finset.inter_assoc,Finset.inter_eq_right.mpr hs]
      omega
    rw [he,Finset.sum_add_distrib,Nat.add_mul]
    exact Nat.add_le_add (budget_sum hb) (budget_sum (J:=S) (fun _ hi=>hb _ (hs hi)))
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hcr
  change 4*(J.card-S.card)+6*P.card ≤ 3*((J.card+S.card)*t)
  change 4*V.card ≤ 3*∑ T∈P,credit S (traceOf J T) at hsum
  omega

#print axioms physical_budget
end Frankl78.Low51
