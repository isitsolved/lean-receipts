import Frankl78.CoverNineV49

namespace Frankl78
open scoped Classical
set_option maxHeartbeats 2000000
variable {α : Type*} [DecidableEq α]

theorem pool_reserve_contradiction_v49 {F A H K P Q : Family α}
    {V : Finset α} {R : α → Finset α} {top : Finset α} {r : α → ℕ}
    {M : ℕ} {x : α}
    (hF : CardMinimal F) (hA : UC A) (hsmall : A.card<F.card)
    (hsize : A.card+3=2*M+1) (hML : 3<M) (hx : freq A x=M)
    (hlevels : ∀ b∈V, freq A b+r b=M) (hother : ∀ b∉V, freq A b≤M-3)
    (hbound : ∀ b∈V, freq K b≤r b+2)
    (hP : P⊆K) (hQ : Q⊆K\P) (hQc : Q.card=3)
    (hhit : ∀ b∈V, min 2 (freq K b)≤freq P b)
    (hAbs : Absorbs A H) (hK : K⊆H) (hR : ∀ b∈V, Threshold H b (R b))
    (htop : ∀ b∈V, b∈top)
    (hpart : ∀ T∈H, T=top ∨ T∈K ∨ ∃ c∈V, T=R c)
    (hassign : ∀ i∈Q, SafeRowV49 K V x i) : False := by
  classical
  let w : Finset α→α := fun i=>if h : SafeRowV49 K V x i then Classical.choose h else x
  have hw : ∀ i∈Q, w i∈V ∧ w i≠x ∧
      ((freq K (w i)<5 ∧ w i∈i ∧ GoodGuardV49 K x (w i)) ∨
       (5≤freq K (w i) ∧ w i∉i ∧ i∈escapePoolV15 K x (w i))) := by
    intro i hi
    simpa only [w,dif_pos (hassign i hi)] using Classical.choose_spec (hassign i hi)
  apply offset_two_schedule_from_reserve hF hA hsmall hsize hML hx hlevels hother hbound hP hQ hQc hhit hAbs hK hR htop hpart (w:=w)
  · intro i hi
    obtain ⟨hwV,_,hkind⟩ := hw i hi
    refine ⟨hwV,?_⟩
    rcases hkind with h|h
    · exact Or.inl (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hQ hi)).1,h.2.1⟩)
    · exact Or.inr (by omega)
  · intro b hb hr i hi B hB hxB hwB hbB hiE
    obtain ⟨_,_,hkind⟩ := hw i hi
    have hbcap := hbound b hb
    rcases hkind with hl|hh
    · let S := escapePoolV15 K x (w i)
      have hs := escape_pool_sub_v15 K x (w i)
      obtain ⟨T,hT,hbT,hwT⟩ := hl.2.2 b (by omega)
      exact ⟨T,hs hT,hwT,hbT,pool_join_not_unused_v15 hT hxB hwB hwT⟩
    · have hbi : b∉i := fun h => hiE (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hQ hi)).1,h⟩)
      exact ⟨i,(Finset.mem_sdiff.mp (hQ hi)).1,hh.2.1,hbi,
        pool_join_not_unused_v15 hh.2.2 hxB hwB hh.2.1⟩

theorem root_no_two_offset_v49 {F : Family α} (R : Root F)
    (hd : 9≤R.d) (hh : R.h=2*R.d+7) (hex : TwoOffsetWitnessV48 R) : False := by
  classical
  obtain ⟨u,hu,hM,hmax⟩ := hex
  let V := rootVarying F R.z
  let A := lower F R.z
  let H := upper F R.z
  let M := freq A u
  let r : α→ℕ := fun b=>M-freq A b
  obtain ⟨C⟩ := root_upper_data R
  let K := C.K
  let Q := C.Q
  have hAbs := cut_absorbs R.minimal.1.1 R.z
  have hU := upper_UC R.minimal.1.1 R.z
  obtain ⟨x,hx,hxu,hxmin⟩ := exists_minimal_threshold_below V Q hu
  have hxf := threshold_frequency hAbs (C.threshold u hu) (C.threshold x hx) hxu
  have hxf' := hmax x hx
  have hxe : freq A x=M := le_antisymm hxf' hxf
  have hlevels : ∀ b∈V, freq A b+r b=M := by
    intro b hb
    have h := hmax b hb
    change freq A b≤M at h
    dsimp [r]; omega
  have hbudget : ∀ b∈V, freq K b≤r b+2 := by
    intro b hb
    have h := basic_upper_frequency_budget (R:=Q) (K:=K) (top:=C.top)
      hAbs C.sub C.threshold C.inj C.topMem C.topFull C.topNot C.selectedNot
      (fun b hb=>root_varying_combined_cap R hb) hb
    change freq A b+freq K b+R.d≤R.k at h
    have hl := hlevels b hb
    change M+R.d+2=R.k at hM
    omega
  have he : freq K x≤2 := by
    have hb := hbudget x hx
    have hl := hlevels x hx
    omega
  have hcard := root_lower_card R
  change A.card+R.h=2*R.k+1 at hcard
  change M+R.d+2=R.k at hM
  have hML : 3<M := by have h := (root_h_bounds R).2; omega
  have hsize : A.card+3=2*M+1 := by omega
  have hother : ∀ b∉V, freq A b≤M-3 := by
    intro b hb
    have h := root_nonvarying_cap R hb
    change freq A b≤R.k-R.h at h
    omega
  have hKc : K.card=V.card+6 := by
    have h := C.size
    change K.card+V.card+1=R.h at h
    change R.h=2*V.card+7 at hh
    omega
  have hfree := xfree_ideal_eq_v8 hx C.sub C.threshold (C.topFull x hx) C.part hxmin
  have hUC : UC (insert (Q x) (K\column K x)) := by
    rw [←hfree]
    intro T hT U hU'
    have ht := Finset.mem_filter.mp hT
    have hu := Finset.mem_filter.mp hU'
    exact Finset.mem_filter.mpr ⟨hU T ht.1 U hu.1,by simp [ht.2,hu.2]⟩
  have hsub : ∀ T∈K\column K x, T⊆Q x := by
    intro T ht
    have h := Finset.mem_sdiff.mp ht
    apply (C.threshold x hx).2.2 T (C.sub h.1)
    exact fun hxT=>h.2 (Finset.mem_filter.mpr ⟨h.1,hxT⟩)
  have hRx : Q x∉K\column K x := fun h=>C.selectedNot x hx (Finset.mem_sdiff.mp h).1
  obtain ⟨P,S,hP,hS,hSc,hhit,hassign⟩ := safe_reserve_v49 hx hd hKc he hUC hsub hRx C.det
  exact pool_reserve_contradiction_v49 R.minimal (lower_UC R.minimal.1.1 R.z)
    (root_lower_smaller R) hsize hML hxe hlevels hother hbudget hP hS hSc hhit
    hAbs C.sub C.threshold C.topFull C.part hassign

theorem root_nine_v49 {F : Family α} (R : Root F)
    (hd : 9≤R.d) : 2*R.d+8≤R.h := by
  obtain ⟨h,hw⟩ := root_nine_checked_v48 R hd
  apply Classical.byContradiction; intro hn
  have he : R.h=2*R.d+7 := by omega
  exact root_no_two_offset_v49 R hd he (hw he)

theorem root_k_ge_26_of_nine_v49 {F : Family α} (R : Root F)
    (hd : 9≤R.d) : 26≤R.k := by
  have hh := root_nine_v49 R hd
  have hk := (root_h_bounds R).2
  omega

theorem three_keys_length_v49 : (ThreeV48.keys 26).length=24 := by decide

def ThreeResidualV49 (α : Type*) [DecidableEq α] : Prop :=
  ∀ (F : Family α) (R : Root F) (t : ℕ), R.j=3 →
    (R.d,R.h,R.g,t) ∈ ThreeV48.keys 26 → R.k=R.h+R.g+t+2 → False

theorem three_from_keys_v49 (O : ThreeResidualV49 α) : ThreeResidualV48 α := by
  intro F R t hj hk he _
  obtain ⟨H,ht,_⟩ := (ThreeV48.keys_exact (by decide : 21≤25)).mp ⟨hk,he⟩
  have h9 := root_nine_v49 R H.2.1
  have hkey := (ThreeV48.keys_exact (k:=R.k) (d:=R.d) (h:=R.h) (g:=R.g) (t:=t)
    (by decide : 21≤26)).mpr ⟨H,ht,by omega⟩
  exact O F R t hj hkey.1 he

#print axioms root_nine_v49
#print axioms root_k_ge_26_of_nine_v49
#print axioms three_keys_length_v49
#print axioms three_from_keys_v49
end Frankl78
