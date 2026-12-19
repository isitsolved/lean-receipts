import Frankl78.Schedule


namespace Frankl78
open scoped Classical
variable {α : Type*} [DecidableEq α]

/-- Restrict upper occurrence-column transfer to the unused rows K. -/
theorem unused_column_transfer {H K : Family α} {b c : α} {Rb Rc : Finset α}
    (hK : K ⊆ H) (hb : Threshold H b Rb) (hc : Threshold H c Rc) (hsub : Rc ⊆ Rb) :
    column K b ⊆ column K c := by
  intro T hT
  have ht := Finset.mem_filter.mp hT
  refine Finset.mem_filter.mpr ⟨ht.1,?_⟩
  by_contra hn
  exact hb.2.1 (hsub (hc.2.2 T (hK ht.1) hn ht.2))

/-- Equation (7): a common omission whose absorbed join is not unused
    yields a selected threshold. The high guard alternative cannot miss
    outside its assigned support; a low guard transfers its position. -/
theorem schedule_transfer_from_thresholds {A H K Q : Family α} {V : Finset α}
    {R : α → Finset α} {top : Finset α} {r : α → ℕ}
    {L M δ : ℕ} {x : α} {w : Finset α → α}
    (hAbs : Absorbs A H) (hK : K ⊆ H)
    (hR : ∀ b ∈ V, Threshold H b (R b))
    (htop : ∀ b ∈ V, b ∈ top)
    (hpart : ∀ T ∈ H, T = top ∨ T ∈ K ∨ ∃ c ∈ V, T = R c)
    (hlevels : ∀ b ∈ V, freq A b + r b = M)
    (hbound : ∀ b ∈ V, freq K b ≤ r b + δ)
    (hguards : ∀ i ∈ Q, w i ∈ V ∧
      (i ∈ column K (w i) ∨ L + δ ≤ freq K (w i)))
    (hwitness : ∀ b ∈ V, r b < L → ∀ i ∈ Q, ∀ B ∈ A,
      x ∈ B → w i ∉ B → b ∉ B → i ∉ column K b →
      ∃ T ∈ K, w i ∉ T ∧ b ∉ T ∧ B ∪ T ∉ K) :
    ScheduleTransfer A V Q (column K) r L x w := by
  intro b hb hrb i hi B hB hxB hwB hbB hiE
  obtain ⟨T,hT,hwT,hbT,hnot⟩ := hwitness b hb hrb i hi B hB hxB hwB hbB hiE
  have hJ : B ∪ T ∈ H := hAbs B hB T (hK hT)
  have hnb : b ∉ B ∪ T := by simp [hbB,hbT]
  have hnw : w i ∉ B ∪ T := by simp [hwB,hwT]
  have hwi := hguards i hi
  have hntop : B ∪ T ≠ top := fun he => hnb (he.symm ▸ htop b hb)
  rcases hpart (B ∪ T) hJ with he | he | ⟨c,hc,he⟩
  · exact False.elim (hntop he)
  · exact False.elim (hnot he)
  · have hcb : R c ⊆ R b := (hR b hb).2.2 (R c) (hR c hc).1 (he ▸ hnb)
    have hcw : R c ⊆ R (w i) := (hR (w i) hwi.1).2.2 (R c) (hR c hc).1 (he ▸ hnw)
    have hlo : column A b ⊆ column A c := by
      intro S hS
      have hs := Finset.mem_filter.mp hS
      exact Finset.mem_filter.mpr ⟨hs.1,threshold_transfer hAbs (hR b hb) (hR c hc) hcb S hs.1 hs.2⟩
    have hfb := Finset.card_le_card hlo
    change freq A b ≤ freq A c at hfb
    have hrc : r c ≤ r b := by
      have h1 := hlevels b hb
      have h2 := hlevels c hc
      omega
    have hEb := unused_column_transfer hK (hR b hb) (hR c hc) hcb
    have hEw := unused_column_transfer hK (hR (w i) hwi.1) (hR c hc) hcw
    refine ⟨c,hc,hEb,?_,hlo,hrc⟩
    rcases hwi.2 with hp | hh
    · exact hEw hp
    · have h1 := Finset.card_le_card hEw
      change freq K (w i) ≤ freq K c at h1
      have h2 := hbound c hc
      omega

/-- Common omissions exist whenever the sum of two occurrence counts is
    strictly smaller than the number of unused rows. -/
theorem common_omission_of_sum_lt (K : Family α) (b w : α)
    (h : freq K b + freq K w < K.card) : ∃ T ∈ K, b ∉ T ∧ w ∉ T := by
  classical
  by_contra hn
  have hsub : K ⊆ column K b ∪ column K w := by
    intro T hT
    by_cases hb : b ∈ T
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hT,hb⟩))
    · have hw : w ∈ T := by
        by_contra hw
        exact hn ⟨T,hT,hb,hw⟩
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hT,hw⟩))
  have hc := Finset.card_le_card hsub
  have hu := Finset.card_union_add_card_inter (column K b) (column K w)
  unfold freq at h
  omega

/-- A zero-offset assigned position: low guard presence or high omission. -/
def ZeroAssigned (K : Family α) (V : Finset α) (x : α) (L : ℕ) (i : Finset α) : Prop :=
  ∃ w ∈ V, w ≠ x ∧ ((freq K w < L ∧ w ∈ i) ∨ (L ≤ freq K w ∧ w ∉ i))

/-- All unassigned tags agree in every varying coordinate; at most one
    exists. This uses distinct physical rows, not a histogram of masks. -/
theorem zero_assigned_count {K : Family α} {V : Finset α} {x : α} {L : ℕ}
    (hx : ∀ T ∈ K, x ∉ T)
    (hdet : ∀ T ∈ K, ∀ U ∈ K, (∀ b ∈ V, b ∈ T ↔ b ∈ U) → T = U) :
    K.card ≤ (K.filter (ZeroAssigned K V x L)).card + 1 := by
  classical
  let Z := K.filter (fun i => ¬ ZeroAssigned K V x L i)
  have hZ : Z.card ≤ 1 := by
    by_cases hne : Z.Nonempty
    · obtain ⟨T,hT⟩ := hne
      have ht := Finset.mem_filter.mp hT
      have hsub : Z ⊆ ({T} : Family α) := by
        intro U hU
        have hu := Finset.mem_filter.mp hU
        have he : T = U := hdet T ht.1 U hu.1 (by
          intro b hb
          by_cases hbx : b = x
          · subst b; simp [hx T ht.1,hx U hu.1]
          · by_cases hlow : freq K b < L
            · have ht' : b ∉ T := fun h => ht.2 ⟨b,hb,hbx,Or.inl ⟨hlow,h⟩⟩
              have hu' : b ∉ U := fun h => hu.2 ⟨b,hb,hbx,Or.inl ⟨hlow,h⟩⟩
              simp [ht',hu']
            · have ht' : b ∈ T := by
                by_contra h
                exact ht.2 ⟨b,hb,hbx,Or.inr ⟨by omega,h⟩⟩
              have hu' : b ∈ U := by
                by_contra h
                exact hu.2 ⟨b,hb,hbx,Or.inr ⟨by omega,h⟩⟩
              simp [ht',hu'])
        simp [he]
      have h := Finset.card_le_card hsub
      simpa using h
    · have he : Z = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [he]
  have hpart : (K.filter (ZeroAssigned K V x L)).card + Z.card = K.card :=
    Finset.card_filter_add_card_filter_not (s := K) (ZeroAssigned K V x L)
  omega

/-- Finite selection of any desired number of distinct positions. -/
theorem select_card_subset_v6 {β : Type*} [DecidableEq β] (S : Finset β) (n : ℕ)
    (hn : n ≤ S.card) : ∃ Q : Finset β, Q ⊆ S ∧ Q.card = n := by
  classical
  induction S using Finset.induction_on generalizing n with
  | empty =>
    have he : n = 0 := by simpa using hn
    exact ⟨∅,by simp,by simp [he]⟩
  | @insert a S ha ih =>
    cases n with
    | zero => exact ⟨∅,by simp,by simp⟩
    | succ n =>
      have hc : (insert a S).card = S.card + 1 := Finset.card_insert_of_not_mem ha
      obtain ⟨Q,hQS,hQ⟩ := ih n (by omega)
      have hna : a ∉ Q := fun h => ha (hQS h)
      refine ⟨insert a Q,?_,?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with he | he
        · exact Finset.mem_insert.mpr (Or.inl he)
        · exact Finset.mem_insert.mpr (Or.inr (hQS he))
      · rw [Finset.card_insert_of_not_mem hna,hQ]

/-- Zero-offset schedule under the common-omission size inequality.
    This is a reusable implication, not an assertion that all offsets
    are excluded. The cover-pair bands of §12.6 need other arguments. -/
theorem zero_offset_schedule {F A H K : Family α} {V : Finset α}
    {R : α → Finset α} {top : Finset α} {r : α → ℕ} {L M : ℕ} {x : α}
    (hF : CardMinimal F) (hA : UC A) (hsmall : A.card < F.card)
    (hsize : A.card + L = 2*M+1) (hML : L < M) (hL : 0 < L)
    (hx : freq A x = M) (hxK : ∀ T ∈ K, x ∉ T)
    (hlevels : ∀ b ∈ V, freq A b + r b = M)
    (hother : ∀ b ∉ V, freq A b ≤ M-L)
    (hbound : ∀ b ∈ V, freq K b ≤ r b)
    (hAbs : Absorbs A H) (hK : K ⊆ H)
    (hR : ∀ b ∈ V, Threshold H b (R b))
    (htop : ∀ b ∈ V, b ∈ top)
    (hpart : ∀ T ∈ H, T = top ∨ T ∈ K ∨ ∃ c ∈ V, T = R c)
    (hdet : ∀ T ∈ K, ∀ U ∈ K, (∀ b ∈ V, b ∈ T ↔ b ∈ U) → T = U)
    (hN : L+1 ≤ K.card) (hpair : 2*(L-1) < K.card) : False := by
  classical
  let P := K.filter (ZeroAssigned K V x L)
  have hpc : L ≤ P.card := by
    have h := zero_assigned_count (L := L) hxK hdet
    change K.card ≤ P.card + 1 at h
    omega
  obtain ⟨Q,hQP,hQ⟩ := select_card_subset_v6 P L hpc
  let w : Finset α → α := fun i => if h : ZeroAssigned K V x L i then Classical.choose h else x
  have hchoose : ∀ i ∈ Q, w i ∈ V ∧ w i ≠ x ∧
      ((freq K (w i) < L ∧ w i ∈ i) ∨ (L ≤ freq K (w i) ∧ w i ∉ i)) := by
    intro i hi
    have h := (Finset.mem_filter.mp (hQP hi)).2
    simpa only [w,dif_pos h] using Classical.choose_spec h
  have hQK : Q ⊆ K := fun i hi => (Finset.mem_filter.mp (hQP hi)).1
  have hres : ∀ b ∈ V, (Q ∩ column K b).card ≤ r b := by
    intro b hb
    have h := Finset.card_le_card (show Q ∩ column K b ⊆ column K b from
      fun i hi => (Finset.mem_inter.mp hi).2)
    exact le_trans h (hbound b hb)
  have hguard : ∀ i ∈ Q, w i ∈ V ∧ (r (w i) < L → i ∈ column K (w i)) := by
    intro i hi
    have hw := hchoose i hi
    refine ⟨hw.1,?_⟩
    intro hr
    rcases hw.2.2 with hp | hm
    · exact Finset.mem_filter.mpr ⟨hQK hi,hp.2⟩
    · have hh := hbound (w i) hw.1
      omega
  have hkind : ∀ i ∈ Q, w i ∈ V ∧
      (i ∈ column K (w i) ∨ L+0 ≤ freq K (w i)) := by
    intro i hi
    have hw := hchoose i hi
    refine ⟨hw.1,?_⟩
    rcases hw.2.2 with hp | hm
    · exact Or.inl (Finset.mem_filter.mpr ⟨hQK hi,hp.2⟩)
    · exact Or.inr (by omega)
  have htrans : ScheduleTransfer A V Q (column K) r L x w := by
    apply schedule_transfer_from_thresholds (δ := 0) (M := M) hAbs hK hR htop hpart hlevels
      (fun b hb => by simpa using hbound b hb) hkind
    intro b hb hr i hi B hB hxB hwB hbB hiE
    have hw := hchoose i hi
    have hT : ∃ T ∈ K, w i ∉ T ∧ b ∉ T := by
      rcases hw.2.2 with hp | hm
      · have hsum : freq K b + freq K (w i) < K.card := by
          have h := hbound b hb
          omega
        obtain ⟨T,hT,hbT,hwT⟩ := common_omission_of_sum_lt K b (w i) hsum
        exact ⟨T,hT,hwT,hbT⟩
      · refine ⟨i,hQK hi,hm.2,?_⟩
        exact fun h => hiE (Finset.mem_filter.mpr ⟨hQK hi,h⟩)
    obtain ⟨T,hT,hwT,hbT⟩ := hT
    exact ⟨T,hT,hwT,hbT,fun h => hxK (B ∪ T) h (Finset.mem_union.mpr (Or.inl hxB))⟩
  exact schedule_contradiction hF hA hsmall hsize hML hQ hx hlevels hother hres hguard htrans

#print axioms schedule_transfer_from_thresholds
#print axioms zero_offset_schedule
end Frankl78
