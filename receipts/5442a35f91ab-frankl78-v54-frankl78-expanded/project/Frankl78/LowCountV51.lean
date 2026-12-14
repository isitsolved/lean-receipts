import Frankl78.SingletonCostV51

namespace Frankl78.Low51
variable {α : Type*} [DecidableEq α] {A : Family α} {J : Finset α} {Q : α → Finset α}
set_option maxHeartbeats 2000000

theorem singleton_many (hu : UC A) (hQ : ∀ i∈J, Threshold A i (Q i)) {t : ℕ}
    (hb : ∀ i∈J, freq (properUnselected A J Q) i ≤ t)
    (hs : 4≤(singles A J).card) {x : α} (hx : x∈singles A J) :
    freq (low (properUnselected A J Q) J) x + ((singles A J).card-1) ≤ t := by
  let U := (singles A J).erase x
  have hc : U.card+1 = (singles A J).card := Finset.card_erase_add_one hx
  have hsub : U ⊆ singles A J := Finset.erase_subset _ _
  have hB : U.image (fun y => insert y ({x}:Finset α)) ⊆ fees (properUnselected A J Q) J x := by
    intro B hB
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hB
    have hmiss : U\insert y ({x}:Finset α) = U.erase y := by
      ext i
      by_cases hi : i∈U
      · simp [hi,(Finset.mem_erase.mp hi).1]
      · simp [hi]
    have he := Finset.card_erase_add_one hy
    exact fee_two hQ (occ_insert hu (hsub hy) (Finset.mem_filter.mp hx).2)
      (by simp) (Finset.mem_insert_self _ _) (Finset.mem_erase.mp hy).1.symm hsub
      (by rw [hmiss];omega)
  have hl := Finset.card_le_card hB
  rw [pair_count (by intro i hi; simpa using (Finset.mem_erase.mp hi).1)] at hl
  exact pay (hb x (Finset.mem_filter.mp hx).1) (by omega)

theorem low_count (hu : UC A) (hQ : ∀ i∈J, Threshold A i (Q i)) {t : ℕ}
    (ht : 4≤t) (ht' : t≤9) (hb : ∀ i∈J, freq (properUnselected A J Q) i ≤ t)
    (hp : 3*t < (properUnselected A J Q).card)
    (hspecial : (properUnselected A J Q).card ≤ 4*t → t=7 ∧ J.card=5) :
    2*(properUnselected A J Q).card ≤ J.card*t +
      (if 4*t < (properUnselected A J Q).card then max (2*t-1) (J.card*(t-6)) else 18) := by
  let P := properUnselected A J Q
  let L := low P J
  let S := singles A J
  have hS : S ⊆ J := Finset.filter_subset _ _
  have hsj := Finset.card_le_card hS
  have hL : L.card ≤ ∑ i∈S, freq L i := by
    have hsub : L ⊆ S.biUnion (column L) := by
      intro T ht
      obtain ⟨hp,h1⟩ := Finset.mem_filter.mp ht
      have htrace : traceRankV17 J T = (traceOf J T).card := by
        unfold traceRankV17 traceOf
        rw [Finset.inter_comm]
        rfl
      rw [htrace] at h1
      obtain ⟨x,he⟩ := Finset.card_eq_one.mp h1
      have hx : x ∈ traceOf J T := by rw [he]; simp
      obtain ⟨hxt,hxj⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_filter.mpr ⟨hxj,Finset.mem_image.mpr
        ⟨T,(proper_mem_v17 hp).1,he⟩⟩,Finset.mem_filter.mpr ⟨ht,hxt⟩⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have bound : ∀ c : ℕ,(∀ x∈S,freq L x+c≤t) → L.card ≤ S.card*(t-c) := by
    intro c hc
    have h := Finset.sum_le_sum (s:=S) (fun x hx => show freq L x ≤ t-c by
      have := hc x hx; omega)
    rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
    exact hL.trans h
  have hb0 : L.card ≤ S.card*t := by
    apply bound 0
    intro x hx
    exact (freq_mono (show L ⊆ P from Finset.filter_subset _ _) x).trans (hb x (hS hx))
  have hbudget : L.card ≤ (if 4*t < P.card then max (2*t-1) (J.card*(t-6)) else 18) := by
    split
    next h =>
      by_cases hs : S.card≤1
      · have := Nat.mul_le_mul_right t hs
        omega
      by_cases hs2 : S.card=2
      · have := bound 1 (fun _ hx => singleton_two hu hQ hb h hs2 hx)
        rw [hs2] at this
        omega
      by_cases hs3 : S.card=3
      · have := bound 4 (fun _ hx => singleton_three hu hQ hb h hs3 hx)
        rw [hs3] at this
        omega
      have h4 : 4≤S.card := by omega
      have := bound 6 (fun _ hx => singleton_four hu hQ hb h h4 hx)
      exact (this.trans (Nat.mul_le_mul_right _ hsj)).trans (le_max_right _ _)
    next h =>
      obtain ⟨ht7,h5⟩ := hspecial (le_of_not_gt h)
      by_cases hs : S.card≤2
      · have := Nat.mul_le_mul_right t hs
        omega
      by_cases hs3 : S.card=3
      · obtain ⟨D,hd,hd',a,ha,_⟩ := avoid hb hp S hS (by omega)
        have h2 := bound 2 (by
          intro x hx
          let U := S.erase x
          have hc : U.card=2 := by unfold U; have := Finset.card_erase_add_one hx; omega
          have hf := pairs_fee hu hQ hx (Finset.Subset.refl U) (by omega) hd
            (fun _ hi=> hd' _ (Finset.insert_subset hx (Finset.erase_subset _ _) hi)) ⟨a,ha⟩
          have hh := Finset.card_le_card hf
          rw [pair_count (by intro i hi; simpa using (Finset.mem_erase.mp hi).1),hc] at hh
          exact pay (hb x (hS hx)) hh)
        rw [hs3] at h2
        omega
      have h4 : 4≤S.card := by omega
      have hh := bound (S.card-1) (fun _ hx=>singleton_many hu hQ hb h4 hx)
      have h5s : S.card ≤ 5 := by omega
      interval_cases S.card <;> omega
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
  change 2*P.card ≤ J.card*t + (if 4*t < P.card then max (2*t-1) (J.card*(t-6)) else 18)
  omega
end Frankl78.Low51
