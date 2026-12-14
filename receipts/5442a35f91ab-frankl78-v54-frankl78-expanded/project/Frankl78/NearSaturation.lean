import Frankl78.TwoHitCrown


namespace Frankl78
variable {α : Type*} [DecidableEq α]

private theorem missRankV13 (W T : Finset α) :
    (W\T).card+(T∩W).card=W.card := by
  have h : (T∩W) ⊆ W := fun _ hb=>(Finset.mem_inter.mp hb).2
  have he : W\(T∩W)=W\T := by ext b; simp
  have hc := Finset.card_sdiff_add_card_eq_card h
  simpa [he] using hc

/-- The exact-half residual in Lemma 6.1 is impossible. The maximal
lower coordinates are represented by all globally minimal thresholds, with
no deduplication and no assumption of distinct projected columns. -/
theorem root_no_exact_half_five_v13 {F : Family α} (R : Root F)
    (hd : 5≤R.d) (hh : R.h=2*R.d+5)
    (hex : ∃ x∈rootVarying F R.z,
      2*freq (lower F R.z) x=(lower F R.z).card ∧
      ∀ b∈rootVarying F R.z, freq (lower F R.z) b≤freq (lower F R.z) x) : False := by
  classical
  let V := rootVarying F R.z
  let A := lower F R.z
  let H := upper F R.z
  obtain ⟨u,hu,huhalf,humax⟩ := hex
  let M := freq A u
  let r : α→ℕ := fun b=>M-freq A b
  obtain ⟨C⟩ := root_upper_data R
  let K := C.K
  let Q := C.Q
  let W := V.filter (fun b => r b=0 ∧ ∀ c∈V, Q c⊆Q b → Q c=Q b)
  have hW : W⊆V := fun _ hb=>(Finset.mem_filter.mp hb).1
  have hAcard := root_lower_card R
  change A.card+R.h=2*R.k+1 at hAcard
  change 2*M=A.card at huhalf
  have hhk := (root_h_bounds R).2
  have hM : M+R.d+2=R.k := by omega
  have hM1 : 1<M := by omega
  have hsz : A.card+1=2*M+1 := by omega
  have hlevels : ∀ b∈V, freq A b+r b=M := by
    intro b hb
    have h := humax b hb
    change freq A b≤M at h
    dsimp [r]
    omega
  have hother : ∀ b∉V, freq A b≤M-1 := by
    intro b hb
    have h := root_nonvarying_cap R hb
    change freq A b≤R.k-R.h at h
    omega
  have hbudget : ∀ b∈V, freq K b≤r b+2 := by
    intro b hb
    have he := basic_upper_frequency_budget (R:=Q) (K:=K) (top:=C.top)
      (cut_absorbs R.minimal.1.1 R.z) C.sub C.threshold C.inj C.topMem C.topFull C.topNot C.selectedNot
      (fun b hb=>root_varying_combined_cap R hb) hb
    change freq A b+freq K b+R.d≤R.k at he
    have hl := hlevels b hb
    omega
  have hcap : ∀ b∈W, freq K b≤2 := by
    intro b hb
    have h := Finset.mem_filter.mp hb
    have he := hbudget b h.1
    omega
  have hpred : ∀ b∈V, r b=0 → ∃ c∈W, Q c⊆Q b := by
    intro b hb hr
    obtain ⟨c,hc,hcb,hmin⟩ := exists_minimal_threshold_below V Q hb
    have hfreq := threshold_frequency (cut_absorbs R.minimal.1.1 R.z) (C.threshold b hb) (C.threshold c hc) hcb
    have h1 := hlevels b hb
    have h2 := hlevels c hc
    change freq A b ≤ freq A c at hfreq
    exact ⟨c,Finset.mem_filter.mpr ⟨hc,by omega,hmin⟩,hcb⟩
  obtain ⟨x,hx,_⟩ := hpred u hu (by simp [r,M])
  have hxV := hW hx
  have hxf : freq A x=M := by
    have h := hlevels x hxV
    have h' := (Finset.mem_filter.mp hx).2.1
    omega
  -- Every selected threshold misses at most its own coordinate in W.
  have hQmiss : ∀ q∈V, (W\Q q).card≤1 := by
    intro q hq
    have hs : W\Q q⊆({q}:Finset α) := by
      intro b hb
      have h := Finset.mem_sdiff.mp hb
      have hbV := hW h.1
      have hmin := (Finset.mem_filter.mp h.1).2.2
      have hsub := (C.threshold b hbV).2.2 (Q q) (C.threshold q hq).1 h.2
      exact Finset.mem_singleton.mpr (C.inj hbV hq (hmin q hq hsub).symm)
    simpa using Finset.card_le_card hs
  have htopmiss : (W\C.top).card≤1 := by
    have h : W\C.top=∅ := by
      ext b
      simp only [Finset.mem_sdiff,Finset.not_mem_empty,iff_false]
      exact fun hb=>hb.2 (C.topFull b (hW hb.1))
    simp [h]
  have hcrown : CrownJoinV13 K W := by
    intro T hT U hU
    have hj := upper_UC R.minimal.1.1 R.z T (C.sub hT) U (C.sub hU)
    rcases C.part (T∪U) hj with e|h|⟨q,hq,e⟩
    · left; rw [e]; exact htopmiss
    · exact Or.inr ⟨T∪U,h,rfl⟩
    · left; rw [e]; exact hQmiss q hq
  let Z := K\coveredRows K W
  have hZeq : Z=zeroThreatRows K V r 1 := by
    ext T
    simp only [Z,zeroThreatRows,coveredRows,Finset.mem_sdiff,Finset.mem_filter]
    constructor
    · rintro ⟨hT,hzero⟩
      refine ⟨hT,?_⟩
      intro b hb hr hbT
      obtain ⟨c,hc,hcb⟩ := hpred b hb (by omega)
      have hcol := unused_column_transfer C.sub (C.threshold b hb) (C.threshold c (hW hc)) hcb
      have hct := (Finset.mem_filter.mp (hcol (Finset.mem_filter.mpr ⟨hT,hbT⟩))).2
      exact hzero ⟨hT,c,hc,hct⟩
    · rintro ⟨hT,hzero⟩
      refine ⟨hT,?_⟩
      rintro ⟨_,b,hb,hbt⟩
      exact hzero b (hW hb) (by have h: r b=0 := (Finset.mem_filter.mp hb).2.1; omega) hbt
  have hsizeK : K.card=R.d+4 := by have h := C.size; change K.card+R.d+1=R.h at h; omega
  have hcover := two_hit_crown_support_v13 hcap hcrown
  have hZcard := Finset.card_sdiff_add_card_eq_card
    (show coveredRows K W⊆K from fun T hT=>(Finset.mem_filter.mp hT).1)
  change Z.card+(coveredRows K W).card=K.card at hZcard
  have hZ3 : 3≤Z.card := by omega
  have hinj0 := high_offset_pattern_injective (F:=F) (A:=A) (H:=H) (K:=K) (V:=V)
    (R:=Q) (top:=C.top) (r:=r) (L:=1) (x:=x) (M:=M)
    R.minimal (lower_UC R.minimal.1.1 R.z) (root_lower_smaller R)
    hsz hM1 (by decide) hxf hlevels hother (cut_absorbs R.minimal.1.1 R.z)
    C.sub C.threshold C.topFull C.part C.det
  have hinj : Set.InjOn (exceptionPattern K x) (↑Z : Set (Finset α)) := by rw [hZeq]; exact hinj0
  have hpat := pattern_card_bound_v8 hinj0
  rw [←hZeq] at hpat
  let E := column K x
  have hecap : E.card≤2 := hcap x hx
  have he2 : E.card=2 := by
    have hc : E.card=0 ∨ E.card=1 ∨ E.card=2 := by omega
    change Z.card≤2^E.card at hpat
    rcases hc with e|e|e <;> rw [e] at hpat <;> norm_num at hpat <;> omega
  -- A low-rank exception has a maximal representative containing all zero
  -- rows, so one of the two pattern bits would be fixed.
  have hZzero : ∀ T∈Z, T∩W=∅ := by
    intro T hT
    ext b
    simp only [Finset.mem_inter,Finset.not_mem_empty,iff_false]
    rintro ⟨hbT,hbW⟩
    have ht := Finset.mem_sdiff.mp hT
    exact ht.2 (Finset.mem_filter.mpr ⟨ht.1,b,hbW,hbT⟩)
  have hEsub : E⊆H := fun T hT=>C.sub (Finset.mem_filter.mp hT).1
  have hZsub : Z⊆H := fun T hT=>C.sub (Finset.mem_sdiff.mp hT).1
  have hpartX : ∀ T∈H, x∈T → T∈E ∨ W.card≤(T∩W).card+1 := by
    intro T ht hxt
    rcases C.part T ht with e|h|⟨q,hq,e⟩
    · have h := missRankV13 W C.top
      right; rw [e]; omega
    · exact Or.inl (Finset.mem_filter.mpr ⟨h,hxt⟩)
    · have h := missRankV13 W (Q q)
      have h' := hQmiss q hq
      right; rw [e]; change W.card ≤ (Q q ∩ W).card+1; omega
  have hallhigh : ∀ T∈E, (W\T).card≤1 := by
    intro T ht
    apply Classical.byContradiction; intro hn
    have hm := missRankV13 W T
    obtain ⟨Y,hy,_,hY⟩ := low_exception_fixed_v9 (H:=H) (E:=E) (Z:=Z) (W:=W) (x:=x)
      (upper_UC R.minimal.1.1 R.z) hEsub hZsub (fun T hT=>(Finset.mem_filter.mp hT).2)
      hZzero hpartX (Finset.mem_image.mpr ⟨T,ht,rfl⟩) (by omega : (T∩W).card+1<W.card)
    have hC : ({Y}:Family α)⊆E := by simpa using hy
    have hfix := fixed_pattern_bound_v9 (Z:=Z) (E:=E) (C:={Y}) (P:=exceptionPattern K x)
      hC (by
        intro U hu
        constructor
        · intro B hb
          have e := Finset.mem_singleton.mp hb
          subst B
          exact Finset.mem_filter.mpr ⟨hy,hY U hu⟩
        · exact fun _ h=>(Finset.mem_filter.mp h).1) hinj
    rw [he2,Finset.card_singleton] at hfix
    norm_num at hfix
    omega
  obtain ⟨X,hX⟩ := Finset.card_pos.mp (show 0<E.card by omega)
  obtain ⟨Y,hY,hYX⟩ := pickOutsideV13 (S:=E) (P:={X}) (by simp [he2])
  have hXY : X≠Y := Ne.symm (by simpa using hYX)
  have h4 := two_crownish_anchors_support_v13 hcap (Finset.mem_filter.mp hX).1
    (Finset.mem_filter.mp hY).1 hXY (hallhigh X hX) (hallhigh Y hY)
  change Z.card≤2^E.card at hpat
  rw [he2] at hpat
  norm_num at hpat
  omega

/-- The near-saturation obligation is now a derived candidate theorem,
not an externally supplied assumption of the master assembly. -/
theorem root_near_saturation_v13 {F : Family α} (R : Root F) (hd : 5≤R.d) : 2*R.d+6≤R.h := by
  have h := (root_parity_bound R).1
  by_contra hn
  have hc : R.h=2*R.d+3 ∨ R.h=2*R.d+4 ∨ R.h=2*R.d+5 := by omega
  rcases hc with e|e|e
  · exact root_no_offset_three R e
  · exact root_no_offset_four R (by omega) e
  · exact root_no_exact_half_five_v13 R hd e (root_offset_five_exact_half R hd e)

#print axioms root_no_exact_half_five_v13
#print axioms root_near_saturation_v13
end Frankl78
