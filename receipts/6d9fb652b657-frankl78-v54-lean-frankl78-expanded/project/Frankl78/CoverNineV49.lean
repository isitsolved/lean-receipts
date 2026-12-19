import Frankl78.ReserveNineV49

/-! Repair the equality case of the weakened guard bound. If a column
of at most four rows and a second such column cover a guard pool with
at least eight rows, they must be disjoint and fill the pool exactly. -/
namespace Frankl78
open scoped Classical
set_option maxHeartbeats 3000000
variable {α : Type*} [DecidableEq α]

def GoodGuardV49 (K : Family α) (x w : α) : Prop :=
  ∀ b, freq K b ≤ 4 → ∃ T∈escapePoolV15 K x w, b∉T ∧ w∉T

theorem tight_pool_v49 {K : Family α} {x w : α}
    (hw : freq K w<5) (he : 7 < (escapePoolV15 K x w).card)
    (hbad : ¬GoodGuardV49 K x w) :
    ∃ b, escapePoolV15 K x w = column K w ∪ column K b ∧
      (column K w ∩ column K b) = ∅ ∧ freq K w=4 ∧ freq K b=4 := by
  unfold GoodGuardV49 at hbad
  push_neg at hbad
  obtain ⟨b,hb,hc⟩ := hbad
  have hsub : escapePoolV15 K x w ⊆ column K w ∪ column K b := by
    intro T hT
    have ht := escape_pool_sub_v15 K x w hT
    by_cases h : b∈T
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨ht,h⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨ht,hc T hT h⟩))
  have hs := Finset.card_le_card hsub
  have hu := Finset.card_union_add_card_inter (column K w) (column K b)
  unfold freq at *
  exact ⟨b,Finset.eq_of_subset_of_card_le hsub (by omega),Finset.card_eq_zero.mp (by omega),by omega,by omega⟩

/-- An observed guard already consumed a hit outside its escape pool. -/
theorem observed_good_v49 {K : Family α} {x w : α} {X : Finset α}
    (hX : X∈column K x) (hwX : w∈X)
    (hw : freq K w<5) (he : 7 < (escapePoolV15 K x w).card) :
    GoodGuardV49 K x w := by
  apply Classical.byContradiction; intro hn
  obtain ⟨b,h,_,_,_⟩ := tight_pool_v49 hw he hn
  have ht := Finset.mem_filter.mp hX
  have hx : X∈escapePoolV15 K x w := by
    rw [h]
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨ht.1,hwX⟩))
  exact (mem_escape_pool_v15.mp hx).2.1 ht.2

def SafeRowV49 (K : Family α) (V : Finset α) (x : α) (i : Finset α) : Prop :=
  ∃ w∈V, w≠x ∧ ((freq K w<5 ∧ w∈i ∧ GoodGuardV49 K x w) ∨
    (5≤freq K w ∧ w∉i ∧ i∈escapePoolV15 K x w))

def SafeReserveV49 (K : Family α) (V : Finset α) (x : α) : Prop :=
  ∃ P Q : Family α, P⊆K ∧ Q⊆K\P ∧ Q.card=3 ∧
    (∀ b∈V, min 2 (freq K b)≤freq P b) ∧ (∀ T∈Q, SafeRowV49 K V x T)

/-- Outside a tight pool all rows avoid both covering coordinates.
These rows are closed under unions, hence their maximum lies in one
exception. Every one of them extends into the pool by adding a row
of the first column. This preserves two hits on each omitted column. -/
theorem tight_reserve_v49 {K : Family α} {V : Finset α} {x w : α} {M : Finset α}
    (hK : 15≤K.card) (he : freq K x≤2)
    (hU : UC (insert M (K\column K x)))
    (hsub : ∀ T∈K\column K x, T⊆M)
    (hdet : ∀ T∈K, ∀ U∈K, (∀ b∈V, b∈T ↔ b∈U) → T=U)
    (hw : freq K w<5) (he8 : 7 < (escapePoolV15 K x w).card)
    (hbad : ¬GoodGuardV49 K x w) : SafeReserveV49 K V x := by
  obtain ⟨b,hpool,hdis,hw4,hb4⟩ := tight_pool_v49 hw he8 hbad
  let E := column K x
  let S := K\E
  let B := escapePoolV15 K x w
  let P := E∪B
  let C := K\P
  have hE : E⊆K := fun _ h=>(Finset.mem_filter.mp h).1
  have hB : B⊆S := by
    intro T hT
    have ht := mem_escape_pool_v15.mp hT
    exact Finset.mem_sdiff.mpr ⟨ht.1,fun h=>ht.2.1 (Finset.mem_filter.mp h).2⟩
  have hP : P⊆K := Finset.union_subset hE (escape_pool_sub_v15 K x w)
  have hsize : B.card=8 := by
    have hu := Finset.card_union_add_card_inter (column K w) (column K b)
    rw [hdis,Finset.card_empty,←hpool] at hu
    unfold B; unfold freq at hw4 hb4; omega
  have hcP : P.card≤10 := by
    have h := Finset.card_union_le E B
    change E.card≤2 at he
    change (E∪B).card≤10
    omega
  have hC : C⊆S := by
    intro T hT
    have ht := Finset.mem_sdiff.mp hT
    exact Finset.mem_sdiff.mpr ⟨ht.1,fun h=>ht.2 (Finset.mem_union.mpr (Or.inl h))⟩
  have hcover (T : Finset α) (hT : T∈K) : T∈B ↔ w∈T ∨ b∈T := by
    unfold B; rw [hpool]; simp [column,hT]
  have hno (T : Finset α) (hT : T∈C) : w∉T ∧ b∉T := by
    have ht := Finset.mem_sdiff.mp hT
    exact not_or.mp (fun h=>ht.2 (Finset.mem_union.mpr (Or.inr ((hcover T ht.1).mpr h))))
  obtain ⟨A,hA⟩ := Finset.card_pos.mp (show 0<(column K w).card by change 0<freq K w; omega)
  obtain ⟨D,hD⟩ := Finset.card_pos.mp (show 0<(column K b).card by change 0<freq K b; omega)
  have hAS : A∈S := hB (by unfold B; rw [hpool]; exact Finset.mem_union.mpr (Or.inl hA))
  have hDS : D∈S := hB (by unfold B; rw [hpool]; exact Finset.mem_union.mpr (Or.inr hD))
  have hwA := (Finset.mem_filter.mp hA).2
  have hbM := hsub D hDS (Finset.mem_filter.mp hD).2
  have hbA : b∉A := by
    intro h
    have hh : A∈column K w ∩ column K b := Finset.mem_inter.mpr
      ⟨hA,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA).1,h⟩⟩
    rw [hdis] at hh; simp at hh
  have hjoin {T U : Finset α} (hT : T∈C) (hU' : U∈S) (hbU : b∉U) : T∪U∈S := by
    have hh := hU T (Finset.mem_insert.mpr (Or.inr (hC hT))) U (Finset.mem_insert.mpr (Or.inr hU'))
    apply (Finset.mem_insert.mp hh).resolve_left
    intro eq
    have h : b∈T∪U := eq.symm ▸ hbM
    exact (Finset.mem_union.mp h).elim (hno T hT).2 hbU
  have hUC : UC C := by
    intro T hT U hU'
    have h := Finset.mem_sdiff.mp (hjoin hT (hC hU') (hno U hU').2)
    apply Finset.mem_sdiff.mpr
    refine ⟨h.1,?_⟩
    intro hh
    have hhit := (hcover _ h.1).mp ((Finset.mem_union.mp hh).resolve_left h.2)
    simp [(hno T hT).1,(hno T hT).2,(hno U hU').1,(hno U hU').2] at hhit
  have hcc := Finset.card_sdiff_add_card_eq_card hP
  change C.card+P.card=K.card at hcc
  obtain ⟨T,hT⟩ := Finset.card_pos.mp (show 0<C.card by omega)
  obtain ⟨N,hN,_,hmax⟩ := exists_join_bound hUC T hT C (fun _ h=>h)
  have hex : ∃ X∈E, N⊆X := by
    apply Classical.byContradiction; intro hn
    have h := Finset.mem_sdiff.mp hN
    apply h.2
    apply Finset.mem_union.mpr; right
    exact mem_escape_pool_v15.mpr ⟨h.1,fun hn=> (Finset.mem_sdiff.mp (hC hN)).2
      (Finset.mem_filter.mpr ⟨h.1,hn⟩),fun X hx _ hs=>hn ⟨X,hx,hs⟩⟩
  obtain ⟨X,hX,hNX⟩ := hex
  have hconf (U : Finset α) (hU' : U∈C) : U⊆X := fun _ h=>hNX (hmax U hU' h)
  have hhit : ∀ q∈V, min 2 (freq K q)≤freq P q := by
    apply reserve_from_missed_v18 hP
    intro q hq hm
    obtain ⟨U,hU',hqU⟩ := hm
    have hJ := hjoin hU' hAS hbA
    have hJB := (hcover _ (Finset.mem_sdiff.mp hJ).1).mpr (Or.inl (Finset.mem_union.mpr (Or.inr hwA)))
    exact two_distinct_hits_v8 (Finset.mem_union.mpr (Or.inl hX) : X∈P)
      (Finset.mem_union.mpr (Or.inr hJB)) (fun eq=>(Finset.mem_sdiff.mp hJ).2 (eq ▸ hX))
      (hconf U hU' hqU) (Finset.mem_union.mpr (Or.inl hqU))
  let Z := C.filter (fun U=>¬ PoolAssignedV49 K V x U)
  have hz : ∀ U∈Z,U∈K ∧ x∉U ∧ ¬PoolAssignedV49 K V x U := by
    intro U hU'
    have h := Finset.mem_filter.mp hU'
    have h' := Finset.mem_sdiff.mp (hC h.1)
    exact ⟨h'.1,fun hx=>h'.2 (Finset.mem_filter.mpr ⟨h'.1,hx⟩),h.2⟩
  have hi := pool_pattern_present_v49 hz (by
    intro U hu q hq hqx hqu
    have hBX : B ⊆ escapePoolV15 K x q := by
      intro V' hv
      have ht := mem_escape_pool_v15.mp hv
      refine mem_escape_pool_v15.mpr ⟨ht.1,ht.2.1,?_⟩
      intro Y hy _ hsub'
      have hye : Y∈E := hy
      have hnw : w∉Y := by
        intro hwy
        have hh := (hcover Y (hE hy)).mpr (Or.inl hwy)
        exact (Finset.mem_sdiff.mp (hB hh)).2 hye
      exact ht.2.2 Y hy hnw hsub'
    have h := Finset.card_le_card hBX
    omega) hdet
  have hzcount := fixed_pattern_count_v18 hX
    (fun U hu=>hconf U (Finset.mem_filter.mp hu).1) hi
  have hz2 : Z.card≤2 := le_trans hzcount
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : freq K x-1≤1))
  have hZC : Z⊆C := Finset.filter_subset _ _
  have hcard := Finset.card_sdiff_add_card_eq_card hZC
  obtain ⟨Q,hQ,hQc⟩ := select_card_subset_v6 (C\Z) 3 (by omega)
  refine ⟨P,Q,hP,fun U hu=>(Finset.mem_sdiff.mp (hQ hu)).1,hQc,hhit,?_⟩
  intro U hu
  have hh := Finset.mem_sdiff.mp (hQ hu)
  have hrow : PoolAssignedV49 K V x U := by
    apply Classical.byContradiction; intro hn
    exact hh.2 (Finset.mem_filter.mpr ⟨hh.1,hn⟩)
  obtain ⟨q,hq,hqx,hkind⟩ := hrow
  refine ⟨q,hq,hqx,?_⟩
  rcases hkind with h|h
  · exact Or.inl ⟨h.1,h.2.1,observed_good_v49 hX (hconf U hh.1 h.2.1) h.1 h.2.2⟩
  · exact Or.inr h

theorem safe_reserve_v49 {K : Family α} {V : Finset α} {x : α} {M : Finset α}
    (hx : x∈V) (hd : 9≤V.card) (hK : K.card=V.card+6) (he : freq K x≤2)
    (hU : UC (insert M (K\column K x)))
    (hsub : ∀ T∈K\column K x, T⊆M) (hM : M∉K\column K x)
    (hdet : ∀ T∈K, ∀ U∈K, (∀ b∈V, b∈T ↔ b∈U) → T=U) : SafeReserveV49 K V x := by
  by_cases ho : ∀ w, freq K w<5 → 7<(escapePoolV15 K x w).card → GoodGuardV49 K x w
  · obtain ⟨P,Q,hP,hQ,hc,hh,ha⟩ := weak_reserve_v49 K V x M hx hd hK he hU hsub hM hdet
    refine ⟨P,Q,hP,hQ,hc,hh,?_⟩
    intro U hu
    obtain ⟨w,hw,hne,hkind⟩ := ha U hu
    exact ⟨w,hw,hne,hkind.imp (fun h=>⟨h.1,h.2.1,ho w h.1 h.2.2⟩) id⟩
  · unfold GoodGuardV49 at ho
    have h' : ∃ w, freq K w<5 ∧ 7<(escapePoolV15 K x w).card ∧ ¬GoodGuardV49 K x w := by
      apply Classical.byContradiction; intro hn
      exact ho (fun w hw hc=>Classical.byContradiction (fun hh=>hn ⟨w,hw,hc,hh⟩))
    obtain ⟨w,hw,hc,hh⟩ := h'
    exact tight_reserve_v49 (by omega) he hU hsub hdet hw hc hh

#print axioms safe_reserve_v49
end Frankl78
