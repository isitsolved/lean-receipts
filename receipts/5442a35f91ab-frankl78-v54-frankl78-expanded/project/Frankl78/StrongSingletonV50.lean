import Frankl78.SingletonBudgetV50

/-! If four or more distinct singleton traces occur, all unions of two
such traces are proper unselected rows. This spends part of every
singleton column budget on rows of higher trace rank. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α]

set_option maxHeartbeats 1500000
theorem strong_singleton_count_v50 {A : Family α} {J : Finset α} {Q : α → Finset α}
    (hu : UC A) (hQ : ∀ i∈J, Threshold A i (Q i))
    {t : ℕ} (hj : 6≤J.card) (ht6 : 6≤t) (ht : t≤8) (hb : ∀ i∈J, freq (properUnselected A J Q) i≤t) :
    2*(properUnselected A J Q).card + 3 ≤ J.card*t + 3*t := by
  classical
  let P := properUnselected A J Q
  let L := P.filter (fun T => traceRankV17 J T = 1)
  let S := J.filter (fun x => ({x} : Finset α) ∈ occupied A J)
  have hS : S ⊆ J := Finset.filter_subset _ _
  have hsingle : ∀ x∈S, ∃ T∈A, traceOf J T = {x} :=
    fun _ hx => Finset.mem_image.mp (Finset.mem_filter.mp hx).2
  have htrace : ∀ T : Finset α, traceRankV17 J T = (traceOf J T).card := by
    intro T
    unfold traceRankV17 traceOf
    rw [Finset.inter_comm]
    rfl
  have hsp : ∀ T∈L, ∃ x∈S, x∈T := by
    intro T hT
    obtain ⟨hp,h1⟩ := Finset.mem_filter.mp hT
    rw [htrace] at h1
    obtain ⟨x,he⟩ := Finset.card_eq_one.mp h1
    have hx : x ∈ traceOf J T := by rw [he]; simp
    obtain ⟨hxt,hxj⟩ := Finset.mem_inter.mp hx
    exact ⟨x,Finset.mem_filter.mpr ⟨hxj,Finset.mem_image.mpr
      ⟨T,(proper_mem_v17 hp).1,he⟩⟩,hxt⟩
  have hL : L.card ≤ ∑ x∈S, freq L x := by
    have hsub : L ⊆ S.biUnion (column L) := by
      intro T ht
      obtain ⟨x,hx,hit⟩ := hsp T ht
      exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨ht,hit⟩⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  by_cases hp : P.card≤3*t
  · have hm := Nat.mul_le_mul_right t hj
    change 2*P.card + 3 ≤ J.card*t + 3*t
    omega
  have hbudget : L.card + 3 ≤ 3*t := by
    by_cases hs : S.card ≤ 2
    · have hh := Finset.sum_le_sum (s:=S) (fun i hi =>
        (freq_mono (show L ⊆ P from Finset.filter_subset _ _) i).trans (hb i (hS hi)))
      rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at hh
      have hm := Nat.mul_le_mul_right t hs
      omega
    by_cases hs3 : S.card=3
    · have hsmall : (S.biUnion (column P)).card ≤ 3*t := by
        have hh := Finset.sum_le_sum (s:=S) (fun i hi => hb i (hS hi))
        rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id, hs3] at hh
        exact Finset.card_biUnion_le.trans hh
      have hex : ¬ P ⊆ S.biUnion (column P) := fun h => hp ((Finset.card_le_card h).trans hsmall)
      obtain ⟨T,hT,hout⟩ := Finset.not_subset.mp hex
      have htS : ∀ i∈S, i∉T := fun i hi hit => hout
        (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨hT,hit⟩⟩)
      obtain ⟨y,hy⟩ := (Finset.mem_filter.mp hT).2.1
      obtain ⟨hyt,hyj⟩ := Finset.mem_inter.mp hy
      have hcol : ∀ x∈S, freq L x + 1 ≤ t := by
        intro x hx
        obtain ⟨X,hX,he⟩ := hsingle x hx
        let B := T ∪ X
        have hB : B∈A := hu T (proper_mem_v17 hT).1 X hX
        have hxb : x∈B := Finset.mem_union_right _ ((Finset.mem_inter.mp
          (show x∈traceOf J X by rw [he];simp)).1)
        have honly : ∀ i∈S, i∈B → i=x := by
          intro i hi hib
          have hm : i∈traceOf J X := Finset.mem_inter.mpr
            ⟨(Finset.mem_union.mp hib).resolve_left (htS i hi),hS hi⟩
          rw [he] at hm
          exact Finset.mem_singleton.mp hm
        have hnarrow : ∀ q : α, ¬ S.erase q ⊆ B := by
          intro q hh
          have hsub : S ⊆ ({q,x} : Finset α) := by
            intro i hi
            by_cases h : i=q
            · exact Finset.mem_insert.mpr (Or.inl h)
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
                (honly i hi (hh (Finset.mem_erase.mpr ⟨h,hi⟩)))))
          have he := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
          rw [Finset.card_singleton] at he
          omega
        have hns : B ∉ selected J Q := by
          intro h
          obtain ⟨q,hq,hqb⟩ := Finset.mem_image.mp h
          apply hnarrow q
          intro i hi
          obtain ⟨hneq,hii⟩ := Finset.mem_erase.mp hi
          obtain ⟨Z,hZ,hz⟩ := hsingle i hii
          have hiz : i∈Z := (Finset.mem_inter.mp (show i∈traceOf J Z by rw [hz]; simp)).1
          have hqz : q∉Z := by
            intro h
            have hm : q∈traceOf J Z := Finset.mem_inter.mpr ⟨h,hq⟩
            rw [hz] at hm
            exact hneq (Finset.mem_singleton.mp hm).symm
          rw [←hqb]
          exact (hQ q hq).2.2 Z hZ hqz hiz
        have hbp : B∈P := Finset.mem_filter.mpr ⟨hB,⟨x,Finset.mem_inter.mpr ⟨hxb,hS hx⟩⟩,
          fun h => hnarrow x (fun _ hi => h (hS (Finset.mem_erase.mp hi).2)), hns⟩
        have hn : B∉column L x := by
          intro h
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
          rw [htrace] at h1
          have hsub : ({x,y}:Finset α) ⊆ traceOf J B := Finset.insert_subset
            (Finset.mem_inter.mpr ⟨hxb,hS hx⟩) (Finset.singleton_subset_iff.mpr
            (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hyt,hyj⟩))
          have hc := Finset.card_le_card hsub
          have hne : x≠y := fun e => htS x hx (e.symm ▸ hyt)
          simp [hne,h1] at hc
        have hsub : insert B (column L x) ⊆ column P x := Finset.insert_subset
          (Finset.mem_filter.mpr ⟨hbp,hxb⟩) (fun _ h => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1,(Finset.mem_filter.mp h).2⟩)
        have hc := (Finset.card_le_card hsub).trans (hb x (hS hx))
        rw [Finset.card_insert_of_not_mem hn] at hc
        exact hc
      have hh := Finset.sum_le_sum hcol
      simp only [Finset.sum_add_distrib, Finset.sum_const,nsmul_eq_mul,Nat.cast_id, hs3] at hh
      omega
    have hpair : ∀ x∈S, ∀ y∈S, y≠x →
        ∃ T∈column P x \ column L x, traceOf J T = {x,y} := by
      intro x hx y hy hne
      obtain ⟨X,hX,hx'⟩ := hsingle x hx
      obtain ⟨Y,hY,hy'⟩ := hsingle y hy
      let T := X ∪ Y
      have hT : T∈A := hu X hX Y hY
      have he : traceOf J T = {x,y} := by
        unfold T
        rw [trace_union,hx',hy']
        ext i; simp
      have h2 : traceRankV17 J T = 2 := by rw [htrace,he]; simp [Ne.symm hne]
      have hit : x ∈ T ∩ J := by change x ∈ traceOf J T; rw [he]; simp
      have hbig : ∀ q : α, ¬ S.erase q ⊆ traceOf J T := by
        intro q h
        have hc := Finset.card_le_card h
        have hl := Finset.card_insert_le q (S.erase q)
        have hsub : S ⊆ insert q (S.erase q) := by
          intro i hi
          by_cases h : i=q
          · exact Finset.mem_insert.mpr (Or.inl h)
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨h,hi⟩))
        have hh := Finset.card_le_card hsub
        rw [htrace] at h2
        omega
      have hpr : ¬ J ⊆ T := by
        intro h
        exact hbig x (fun i hi => by
          have hJ := hS (Finset.mem_erase.mp hi).2
          exact Finset.mem_inter.mpr ⟨h hJ,hJ⟩)
      have hns : T ∉ selected J Q := by
        intro h
        obtain ⟨q,hq,hqt⟩ := Finset.mem_image.mp h
        apply hbig q
        intro i hi
        obtain ⟨hneq,hii⟩ := Finset.mem_erase.mp hi
        obtain ⟨Z,hZ,hz⟩ := hsingle i hii
        have hiz : i∈Z := (Finset.mem_inter.mp
          (show i∈traceOf J Z by rw [hz]; simp)).1
        have hqz : q∉Z := by
          intro h
          have hm : q∈traceOf J Z := Finset.mem_inter.mpr ⟨h,hq⟩
          rw [hz] at hm
          exact hneq (Finset.mem_singleton.mp hm).symm
        have hiT : i ∈ Q q := (hQ q hq).2.2 Z hZ hqz hiz
        rw [hqt] at hiT
        exact Finset.mem_inter.mpr ⟨hiT,hS hii⟩
      have hp : T ∈ P := Finset.mem_filter.mpr ⟨hT,⟨x,hit⟩,hpr,hns⟩
      refine ⟨T,Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hp,(Finset.mem_inter.mp hit).1⟩,?_⟩,he⟩
      intro h
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
      omega
    have hcol : ∀ x∈S, freq L x ≤ t+1-S.card := by
      intro x hx
      let D := column P x \ column L x
      have hc : (S.erase x).card ≤ (occupied D J).card := by
        apply Finset.card_le_card_of_injOn (fun y => ({x,y} : Finset α))
        · intro y hy
          have hy' := Finset.mem_erase.mp hy
          exact Finset.mem_image.mpr (hpair x hx y hy'.2 hy'.1)
        · intro y hy z _ he
          change ({x,y} : Finset α) = {x,z} at he
          have hm : y∈({x,z} : Finset α) := by rw [←he]; simp
          exact Finset.mem_singleton.mp ((Finset.mem_insert.mp hm).resolve_left (Finset.mem_erase.mp hy).1)
      have hd : (S.erase x).card ≤ D.card := hc.trans Finset.card_image_le
      have hsub : column L x ⊆ column P x := fun T h =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1,(Finset.mem_filter.mp h).2⟩
      have he : D.card + freq L x = freq P x := Finset.card_sdiff_add_card_eq_card hsub
      have hu : freq P x ≤ t := hb x (hS hx)
      have hsx := Finset.card_erase_add_one hx
      omega
    have hh := Finset.sum_le_sum hcol
    rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at hh
    have hlo := hL.trans hh
    by_cases h : S.card ≤ t+1
    · have h9 : S.card ≤ 9 := by omega
      interval_cases S.card <;> omega
    · rw [Nat.sub_eq_zero_of_le (by omega : t+1 ≤ S.card),mul_zero] at hlo
      omega
  have hrow : (∑ _T∈P, (2:ℕ)) ≤ ∑ T∈P,
      (traceRankV17 J T + if traceRankV17 J T = 1 then 1 else 0) := by
    apply Finset.sum_le_sum
    intro T hT
    have hp := proper_rank_pos_v17 hT
    split <;> omega
  rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id,Finset.sum_add_distrib,
    incidence_sum_v17, Finset.sum_boole, Nat.cast_id] at hrow
  have hs := Finset.sum_le_sum hb
  rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at hs
  change (∑ i∈J, freq P i) ≤ J.card*t at hs
  change P.card*2 ≤ (∑ i∈J, freq P i) + L.card at hrow
  change 2*P.card + 3 ≤ J.card*t + 3*t
  omega

#print axioms strong_singleton_count_v50
end Frankl78
