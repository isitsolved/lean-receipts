import Frankl78.TwoReserve

/-! V8. Proper x-free ideal and the no-exception branch of offset two.
The one-exception pool construction is proved mathematically in PROOF.md;
its Lean geometric assembly remains open. -/
namespace Frankl78
open scoped Classical
variable {α : Type*} [DecidableEq α]

/-- At a minimal selected threshold, the x-free upper family consists of
that threshold and exactly the x-free unused rows. -/
theorem xfree_ideal_eq_v8 {H K : Family α} {V : Finset α}
    {R : α → Finset α} {top : Finset α} {x : α}
    (hxV : x∈V) (hK : K⊆H) (hR : ∀ b∈V, Threshold H b (R b))
    (htop : x∈top) (hpart : ∀ T∈H, T=top ∨ T∈K ∨ ∃ b∈V, T=R b)
    (hmin : ∀ b∈V, R b⊆R x → R b=R x) :
    H.filter (fun T=>x∉T) = insert (R x) (K \ column K x) := by
  classical
  ext T
  constructor
  · intro hT
    have ht := Finset.mem_filter.mp hT
    rcases hpart T ht.1 with he | he | ⟨b,hb,he⟩
    · exact False.elim (ht.2 (he.symm ▸ htop))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨he,fun h=>ht.2 (Finset.mem_filter.mp h).2⟩))
    · have hs : R b⊆R x := (hR x hxV).2.2 (R b) (hR b hb).1 (he ▸ ht.2)
      exact Finset.mem_insert.mpr (Or.inl (he.trans (hmin b hb hs)))
  · intro hT
    rcases Finset.mem_insert.mp hT with he | ht
    · subst T
      exact Finset.mem_filter.mpr ⟨(hR x hxV).1,(hR x hxV).2.1⟩
    · have ht' := Finset.mem_sdiff.mp ht
      exact Finset.mem_filter.mpr ⟨hK ht'.1,fun h=>ht'.2 (Finset.mem_filter.mpr ⟨ht'.1,h⟩)⟩

/-- Exact upper frequency d+e for a minimal selected threshold, using the
full partition (not only the lower bound in Proposition 3.2). -/
theorem minimal_anchor_upper_exact_v8 {H K : Family α} {V : Finset α}
    {R : α → Finset α} {top : Finset α} {x : α}
    (hxV : x∈V) (hK : K⊆H) (hR : ∀ b∈V, Threshold H b (R b))
    (htop : x∈top) (hpart : ∀ T∈H, T=top ∨ T∈K ∨ ∃ b∈V, T=R b)
    (hmin : ∀ b∈V, R b⊆R x → R b=R x) (hRK : R x∉K)
    (hsize : H.card=K.card+V.card+1) : freq H x=V.card+freq K x := by
  classical
  have he := xfree_ideal_eq_v8 hxV hK hR htop hpart hmin
  have ha := Finset.card_filter_add_card_filter_not (s:=H) (fun T=>x∈T)
  have hk := Finset.card_sdiff_add_card_eq_card (show column K x⊆K from fun T hT=>(Finset.mem_filter.mp hT).1)
  have hn : R x∉K \ column K x := fun h=>hRK (Finset.mem_sdiff.mp h).1
  rw [he,Finset.card_insert_of_not_mem hn] at ha
  change freq H x+((K \ column K x).card+1)=H.card at ha
  change (K \ column K x).card+freq K x=K.card at hk
  omega

/-- No exception: reserve at most four proper rows plus the unique
unassigned position, then choose L distinct assigned rows. -/
theorem offset_two_no_exception_v8 {F A H K : Family α} {V : Finset α}
    {R : α → Finset α} {top : Finset α} {r : α → ℕ}
    {L M : ℕ} {x : α}
    (hF : CardMinimal F) (hA : UC A) (hsmall : A.card<F.card)
    (hsize : A.card+L=2*M+1) (hML : L<M) (hx : freq A x=M)
    (hlevels : ∀ b∈V, freq A b+r b=M) (hother : ∀ b∉V, freq A b≤M-L)
    (hbound : ∀ b∈V, freq K b≤r b+2)
    (hAbs : Absorbs A H) (hK : K⊆H) (hR : ∀ b∈V, Threshold H b (R b))
    (htop : ∀ b∈V, b∈top) (hpart : ∀ T∈H, T=top ∨ T∈K ∨ ∃ c∈V, T=R c)
    (hxV : x∈V) (hxK : ∀ T∈K, x∉T)
    (hdet : ∀ T∈K, ∀ U∈K, (∀ b∈V, b∈T ↔ b∈U) → T=U)
    (hH : UC H) (hmin : ∀ b∈V, R b⊆R x → R b=R x) (hRK : R x∉K)
    (hn : L+5≤K.card) (hpair : 2*(L+1)<K.card) : False := by
  classical
  have hcol : column K x=∅ := by
    ext T
    simp only [column,Finset.mem_filter,Finset.not_mem_empty,iff_false]
    exact fun h=>hxK T h.1 h.2
  have he := xfree_ideal_eq_v8 hxV hK hR (htop x hxV) hpart hmin
  rw [hcol,Finset.sdiff_empty] at he
  have hU : UC (insert (R x) K) := by
    rw [←he]
    intro T hT U hU
    have ht := Finset.mem_filter.mp hT
    have hu := Finset.mem_filter.mp hU
    exact Finset.mem_filter.mpr ⟨hH T ht.1 U hu.1,by simp [ht.2,hu.2]⟩
  obtain ⟨P0,hP0,hPc,hP0hit⟩ := two_reserve_proper_rows_v8 hU
    (fun T hT=>(hR x hxV).2.2 T (hK hT) (hxK T hT)) hRK
  let Z := K.filter (fun T=>¬ ZeroAssigned K V x (L+2) T)
  have hZ : Z.card≤1 := by
    have ha := zero_assigned_count (L:=L+2) hxK hdet
    have hb := Finset.card_filter_add_card_filter_not (s:=K) (ZeroAssigned K V x (L+2))
    change (K.filter (ZeroAssigned K V x (L+2))).card+Z.card=K.card at hb
    omega
  let P := P0∪Z
  have hP : P⊆K := by
    intro T hT
    rcases Finset.mem_union.mp hT with ht | ht
    · exact hP0 ht
    · exact (Finset.mem_filter.mp ht).1
  have hPcard : P.card≤5 := by
    have hh := Finset.card_union_add_card_inter P0 Z
    change (P0∪Z).card≤5
    omega
  have hhit : ∀ b∈V, min 2 (freq K b)≤freq P b := by
    intro b hb
    exact le_trans (hP0hit b) (freq_mono (show P0⊆P from fun T hT=>Finset.mem_union.mpr (Or.inl hT)) b)
  have hs := Finset.card_sdiff_add_card_eq_card hP
  obtain ⟨Q,hQ,hQc⟩ := select_card_subset_v6 (K\P) L (by omega)
  have hQK : Q⊆K := fun T hT=>(Finset.mem_sdiff.mp (hQ hT)).1
  have ha : ∀ i∈Q, ZeroAssigned K V x (L+2) i := by
    intro i hi
    by_contra hh
    exact (Finset.mem_sdiff.mp (hQ hi)).2 (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hQK hi,hh⟩)))
  let w : Finset α→α := fun i=>if h : ZeroAssigned K V x (L+2) i then Classical.choose h else x
  have hw : ∀ i∈Q, w i∈V ∧ w i≠x ∧
      ((freq K (w i)<L+2 ∧ w i∈i) ∨ (L+2≤freq K (w i) ∧ w i∉i)) := by
    intro i hi
    simpa only [w,dif_pos (ha i hi)] using Classical.choose_spec (ha i hi)
  apply offset_two_schedule_from_reserve hF hA hsmall hsize hML hx hlevels hother hbound hP hQ hQc hhit hAbs hK hR htop hpart (w:=w)
  · intro i hi
    have h := hw i hi
    refine ⟨h.1,?_⟩
    rcases h.2.2 with hp | hm
    · exact Or.inl (Finset.mem_filter.mpr ⟨hQK hi,hp.2⟩)
    · exact Or.inr hm.1
  · intro b hb hr i hi B hB hxB hwB hbB hiE
    have h := hw i hi
    have hT : ∃ T∈K, w i∉T ∧ b∉T := by
      rcases h.2.2 with hp | hm
      · have hsum : freq K b+freq K (w i)<K.card := by have hh:=hbound b hb; omega
        obtain ⟨T,hT,hbT,hwT⟩ := common_omission_of_sum_lt K b (w i) hsum
        exact ⟨T,hT,hwT,hbT⟩
      · exact ⟨i,hQK hi,hm.2,fun h=>hiE (Finset.mem_filter.mpr ⟨hQK hi,h⟩)⟩
    obtain ⟨T,hT,hwT,hbT⟩ := hT
    exact ⟨T,hT,hwT,hbT,fun hh=>hxK (B∪T) hh (Finset.mem_union.mpr (Or.inl hxB))⟩

#print axioms xfree_ideal_eq_v8
#print axioms minimal_anchor_upper_exact_v8
#print axioms offset_two_no_exception_v8
end Frankl78
