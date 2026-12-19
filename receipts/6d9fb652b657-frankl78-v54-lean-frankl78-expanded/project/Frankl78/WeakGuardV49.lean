import Frankl78.TargetV20Checked

/-! First choose rows with the weakened escape threshold 7. The equality case requires a separate argument before scheduling. -/
namespace Frankl78
open scoped Classical
set_option maxHeartbeats 2200000
variable {α : Type*} [DecidableEq α]

def PoolAssignedV49 (K : Family α) (V : Finset α) (x : α) (i : Finset α) : Prop :=
  ∃ w∈V, w≠x ∧ ((freq K w<5 ∧ w∈i ∧ 7<(escapePoolV15 K x w).card) ∨
    (5≤freq K w ∧ w∉i ∧ i∈escapePoolV15 K x w))
theorem pool_unassigned_pattern_inj_v49 {K Z : Family α} {V : Finset α} {x : α}
    (hz : ∀ T∈Z, T∈K ∧ x∉T ∧ ¬ PoolAssignedV49 K V x T)
    (hlarge : ∀ T∈Z, ∀ w∈V, w≠x → T∈escapePoolV15 K x w → 7<(escapePoolV15 K x w).card)
    (hdet : ∀ T∈K, ∀ U∈K, (∀ b∈V, b∈T ↔ b∈U) → T=U) :
    Set.InjOn (exceptionPattern K x) (↑Z : Set (Finset α)) := by
  classical
  intro T hT U hU hpat
  have hT' := hz T hT
  have hU' := hz U hU
  apply hdet T hT'.1 U hU'.1
  intro b hb
  have hf : ∀ S∈Z, ∀ P∈Z, exceptionPattern K x S=exceptionPattern K x P → b∈S → b∈P := by
    intro S hS P hP hsp hbS
    have hs := hz S hS
    have hp := hz P hP
    have hne : b≠x := fun e=>hs.2.1 (e ▸ hbS)
    by_cases hlow : freq K b<5
    · have hpool := present_in_escape_pool_v15 hs.1 hs.2.1 hbS
      exact False.elim (hs.2.2 ⟨b,hb,hne,Or.inl ⟨hlow,hbS,hlarge S hS b hb hne hpool⟩⟩)
    · by_contra hbP
      have hpool : P∈escapePoolV15 K x b := by
        apply mem_escape_pool_v15.mpr
        refine ⟨hp.1,hp.2.1,?_⟩
        intro X hX hbX hPX
        have hpX : X∈exceptionPattern K x P := Finset.mem_filter.mpr ⟨hX,hPX⟩
        rw [←hsp] at hpX
        exact hbX ((Finset.mem_filter.mp hpX).2 hbS)
      exact hp.2.2 ⟨b,hb,hne,Or.inr ⟨by omega,hbP,hpool⟩⟩
  exact ⟨hf T hT U hU hpat,hf U hU T hT hpat.symm⟩
theorem no_small_pool_reserve_v49 {K : Family α} {V : Finset α} {x : α} {Rx : Finset α}
    (hK : 15≤K.card) (he : freq K x≤2)
    (hU : UC (insert Rx (K\column K x)))
    (hsub : ∀ T∈K\column K x, T⊆Rx) (hRx : Rx∉K\column K x)
    (hdet : ∀ T∈K, ∀ U∈K, (∀ b∈V, b∈T ↔ b∈U) → T=U)
    (hlarge : ∀ T∈K\column K x, ∀ w∈V, w≠x → T∈escapePoolV15 K x w → 7<(escapePoolV15 K x w).card) :
    ∃ P Q : Family α, P⊆K ∧ Q⊆K\P ∧ Q.card=3 ∧
      (∀ b∈V, min 2 (freq K b)≤freq P b) ∧ (∀ T∈Q, PoolAssignedV49 K V x T) := by
  classical
  let E := column K x
  let S := K\E
  let Z := S.filter (fun T=>¬ PoolAssignedV49 K V x T)
  obtain ⟨P0,hP0,hP0c,hP0hit⟩ := two_reserve_proper_rows_v8 hU hsub hRx
  have hZinj := pool_unassigned_pattern_inj_v49 (K:=K) (Z:=Z) (V:=V) (x:=x)
    (by
      intro T hT
      have ht := Finset.mem_filter.mp hT
      have hs := Finset.mem_sdiff.mp ht.1
      exact ⟨hs.1,fun h=>hs.2 (Finset.mem_filter.mpr ⟨hs.1,h⟩),ht.2⟩)
    (by intro T hT; exact hlarge T (Finset.mem_filter.mp hT).1) hdet
  have hz := arbitrary_pattern_count_v15 hZinj
  have hzc : Z.card≤4 := by
    have hcase : freq K x=0 ∨ freq K x=1 ∨ freq K x=2 := by omega
    rcases hcase with h|h|h <;> rw [h] at hz <;> norm_num at hz <;> omega
  let P := P0∪E∪Z
  have hP : P⊆K := by
    intro T hT
    rcases Finset.mem_union.mp hT with hp|hz
    · rcases Finset.mem_union.mp hp with hp|hp
      · exact (Finset.mem_sdiff.mp (hP0 hp)).1
      · exact (Finset.mem_filter.mp hp).1
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1
  have hp : P.card≤10 := by
    have h1 := Finset.card_union_add_card_inter P0 E
    have h2 := Finset.card_union_add_card_inter (P0∪E) Z
    change E.card≤2 at he
    change (P0∪E∪Z).card≤10
    omega
  have hs := Finset.card_sdiff_add_card_eq_card hP
  obtain ⟨Q,hQ,hQc⟩ := select_card_subset_v6 (K\P) 3 (by omega)
  refine ⟨P,Q,hP,hQ,hQc,?_,?_⟩
  · intro b hb
    have hf := reserve_add_exceptions_v15 (S:=S) (P:=P0) (x:=x) rfl hP0 hP0hit b
    exact le_trans hf (freq_mono (show P0∪E⊆P from fun T hT=>Finset.mem_union.mpr (Or.inl hT)) b)
  · intro T hT
    by_contra hbad
    have hTK := Finset.mem_sdiff.mp (hQ hT)
    have hTE : T∉E := fun ht=>hTK.2 (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr ht))))
    exact hTK.2 (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hTK.1,hTE⟩,hbad⟩)))

theorem shared_unassigned_agree_v49 {K : Family α} {V : Finset α} {x b : α} {T U : Finset α}
    (hb : b∈V) (hbx : b≠x) (hshared : ∀ X∈column K x, b∈X)
    (hsize : 7<(K\column K x).card)
    (hT : T∈K\column K x) (hU : U∈K\column K x)
    (hbadT : ¬ PoolAssignedV49 K V x T) (hbadU : ¬ PoolAssignedV49 K V x U) : b∈T ↔ b∈U := by
  have hpool := shared_guard_pool_v15 hshared
  by_cases hlow : freq K b<5
  · have hT' : b∉T := fun h=>hbadT ⟨b,hb,hbx,Or.inl ⟨hlow,h,by rwa [hpool]⟩⟩
    have hU' : b∉U := fun h=>hbadU ⟨b,hb,hbx,Or.inl ⟨hlow,h,by rwa [hpool]⟩⟩
    simp [hT',hU']
  · have hT' : b∈T := by
      by_contra hn
      exact hbadT ⟨b,hb,hbx,Or.inr ⟨by omega,hn,by rwa [hpool]⟩⟩
    have hU' : b∈U := by
      by_contra hn
      exact hbadU ⟨b,hb,hbx,Or.inr ⟨by omega,hn,by rwa [hpool]⟩⟩
    simp [hT',hU']

theorem common_part_reserve_v49 {K : Family α} {V : Finset α} {x : α} {X Y : Finset α}
    (he : column K x=({X,Y}:Family α)) (hXY : X≠Y)
    (hsize : 7<(K\column K x).card)
    (hdet : ∀ T∈K, ∀ U∈K, (∀ b∈V, b∈T ↔ b∈U) → T=U)
    (hc : 4≤((K\column K x).filter (fun T=>T⊆X∩Y)).card) :
    ∃ P Q : Family α, P⊆K ∧ Q⊆K\P ∧ Q.card=3 ∧
      (∀ b∈V, min 2 (freq K b)≤freq P b) ∧ (∀ T∈Q, PoolAssignedV49 K V x T) := by
  classical
  let S := K\column K x
  let C := S.filter (fun T=>T⊆X∩Y)
  let Z := C.filter (fun T=>¬ PoolAssignedV49 K V x T)
  have hC : C⊆K := fun T hT=>(Finset.mem_sdiff.mp (Finset.mem_filter.mp hT).1).1
  have hZ : Z.card≤1 := by
    by_cases hn : Z.Nonempty
    · obtain ⟨T,hT⟩ := hn
      have ht := Finset.mem_filter.mp hT
      have hs : Z⊆({T}:Family α) := by
        intro U hU
        have hu := Finset.mem_filter.mp hU
        have hEq : U=T := by
          apply hdet U (hC hu.1) T (hC ht.1)
          intro b hb
          by_cases hbx : b=x
          · subst b
            have hU' := Finset.mem_sdiff.mp (Finset.mem_filter.mp hu.1).1
            have hT' := Finset.mem_sdiff.mp (Finset.mem_filter.mp ht.1).1
            have hxU : x∉U := fun h=>hU'.2 (Finset.mem_filter.mpr ⟨hU'.1,h⟩)
            have hxT : x∉T := fun h=>hT'.2 (Finset.mem_filter.mpr ⟨hT'.1,h⟩)
            simp [hxU,hxT]
          · by_cases hI : b∈X∩Y
            · have hsh : ∀ E∈column K x, b∈E := by
                intro E hE
                rw [he] at hE
                simp only [Finset.mem_insert,Finset.mem_singleton] at hE
                rcases hE with e|e
                · simpa [e] using (Finset.mem_inter.mp hI).1
                · simpa [e] using (Finset.mem_inter.mp hI).2
              exact shared_unassigned_agree_v49 hb hbx hsh hsize
                (Finset.mem_filter.mp hu.1).1 (Finset.mem_filter.mp ht.1).1 hu.2 ht.2
            · have hbu : b∉U := fun h=>hI ((Finset.mem_filter.mp hu.1).2 h)
              have hbt : b∉T := fun h=>hI ((Finset.mem_filter.mp ht.1).2 h)
              simp [hbu,hbt]
        simp [hEq]
      simpa using Finset.card_le_card hs
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  change 4 ≤ C.card at hc
  have hZC : Z⊆C := fun T hT=>(Finset.mem_filter.mp hT).1
  have hs := Finset.card_sdiff_add_card_eq_card hZC
  obtain ⟨Q,hQ,hQc⟩ := select_card_subset_v6 (C\Z) 3 (by omega)
  let P := K\C
  have hP : P⊆K := fun T hT=>(Finset.mem_sdiff.mp hT).1
  have hQ' : Q⊆K\P := by
    intro T hT
    have ht := (Finset.mem_sdiff.mp (hQ hT)).1
    exact Finset.mem_sdiff.mpr ⟨hC ht,fun h=>(Finset.mem_sdiff.mp h).2 ht⟩
  have hXP : X∈P := by
    have hX : X∈column K x := by rw [he]; simp
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hX).1,
      fun h=>(Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hX⟩
  have hYP : Y∈P := by
    have hY : Y∈column K x := by rw [he]; simp
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hY).1,
      fun h=>(Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hY⟩
  refine ⟨P,Q,hP,hQ',hQc,?_,?_⟩
  · intro b hb
    by_cases h : ∃ T∈C, b∈T
    · obtain ⟨T,hT,hbT⟩ := h
      have hi := Finset.mem_inter.mp ((Finset.mem_filter.mp hT).2 hbT)
      exact le_trans (min_le_left _ _) (two_distinct_hits_v8 hXP hYP hXY hi.1 hi.2)
    · have hcol : column K b⊆column P b := by
        intro T hT
        have ht := Finset.mem_filter.mp hT
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ht.1,fun hn=>h ⟨T,hn,ht.2⟩⟩,ht.2⟩
      exact le_trans (min_le_right _ _) (Finset.card_le_card hcol)
  · intro T hT
    apply Classical.byContradiction; intro hn
    have ht := Finset.mem_sdiff.mp (hQ hT)
    exact ht.2 (Finset.mem_filter.mpr ⟨ht.1,hn⟩)
theorem small_pool_counts_v49 {a b c t d : ℕ}
    (hd : 9≤d) (hc : c≤3) (h1 : a+t≤7) (h2 : b+t≤7)
    (hs : a+b+c+t=d+4) : 3≤a ∧ 3≤b ∧ t≤4 := by omega
theorem small_pool_fibre_budget_v49 {a b c t d p q : ℕ}
    (hd : 9≤d) (hc : c≤3) (h1 : a+t≤7) (h2 : b+t≤7)
    (hs : a+b+c+t=d+4) (hp : 0<p) (hq : 0<q)
    (hpa : p≤a) (hqb : q≤b) (hpq : p*q≤t+1) : t+p+q+1≤10 := by
  have hh := small_pool_counts_v49 hd hc h1 h2 hs
  by_cases ht : t=4
  · by_cases hp3 : p=3 ∧ q=3
    · rw [hp3.1,hp3.2] at hpq
      omega
    · omega
  · have h : (p-1)*1 ≤ (p-1)*q := Nat.mul_le_mul_left (p-1) hq
    rw [Nat.mul_one,Nat.sub_mul,Nat.one_mul] at h
    omega

def PoolExistenceV49 (α : Type*) [DecidableEq α] : Prop :=
  ∀ (K : Family α) (V : Finset α) (x : α) (Rx : Finset α),
    x∈V → 9≤V.card → K.card=V.card+6 → freq K x≤2 →
    UC (insert Rx (K\column K x)) →
    (∀ T∈K\column K x, T⊆Rx) → Rx∉K\column K x →
    (∀ T∈K, ∀ U∈K, (∀ b∈V, b∈T ↔ b∈U) → T=U) →
    ∃ P Q : Family α, P⊆K ∧ Q⊆K\P ∧ Q.card=3 ∧
      (∀ b∈V, min 2 (freq K b)≤freq P b) ∧ (∀ T∈Q, PoolAssignedV49 K V x T)

end Frankl78
