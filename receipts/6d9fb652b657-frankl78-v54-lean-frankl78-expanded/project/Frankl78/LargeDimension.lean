import Frankl78.NearSaturation
import Frankl78.ThreeCommonScalarV48
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! V14: actual-cut reduction for the large-dimension lemma. The three-hit
support assertion is explicit: its finite encoding and kernel proof are
not yet connected. The s=7, delta=2 two-reserve pool construction also
remains an independent obligation. -/
namespace Frankl78
open scoped Classical
set_option maxHeartbeats 1200000
variable {α : Type*} [DecidableEq α]

/-- Restrict the coordinates while keeping every physical row. -/
theorem crown_join_restrict_v14 {K : Family α} {W V : Finset α}
    (hWV : W⊆V) (h : CrownJoinV13 K V) : CrownJoinV13 K W := by
  intro T hT U hU
  rcases h T hT U hU with hm|⟨B,hB,hP⟩
  · left
    have hs : W\(T∪U)⊆V\(T∪U) := fun b hb => by
      obtain ⟨hbW,hbN⟩ := Finset.mem_sdiff.mp hb
      exact Finset.mem_sdiff.mpr ⟨hWV hbW,hbN⟩
    exact le_trans (Finset.card_le_card hs) hm
  · right
    refine ⟨B,hB,?_⟩
    ext b
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hb,hw⟩
      have hp : b∈B∩V := Finset.mem_inter.mpr ⟨hb,hWV hw⟩
      rw [hP] at hp
      exact ⟨(Finset.mem_inter.mp hp).1,hw⟩
    · rintro ⟨hb,hw⟩
      have hp : b∈(T∪U)∩V := Finset.mem_inter.mpr ⟨hb,hWV hw⟩
      rw [←hP] at hp
      exact ⟨(Finset.mem_inter.mp hp).1,hw⟩

/-- Every positive physical row contributes at least one incidence. -/
theorem covered_le_incidence_v14 (K : Family α) (W : Finset α) :
    (coveredRows K W).card ≤ ∑ b ∈ W, freq K b := by
  classical
  induction W using Finset.induction_on with
  | empty => simp [coveredRows]
  | @insert b W hb ih =>
    have he : coveredRows K (insert b W)=column K b∪coveredRows K W := by
      ext T
      simp only [coveredRows,column,Finset.mem_filter,Finset.mem_insert,Finset.mem_union]
      constructor
      · rintro ⟨hT,q,hq,hqT⟩
        rcases hq with he|hq
        · subst q; exact Or.inl ⟨hT,hqT⟩
        · exact Or.inr ⟨hT,q,hq,hqT⟩
      · rintro (⟨hT,hbT⟩|⟨hT,q,hq,hqT⟩)
        · exact ⟨hT,b,Or.inl rfl,hbT⟩
        · exact ⟨hT,q,Or.inr hq,hqT⟩
    rw [he,Finset.sum_insert hb]
    have h := Finset.card_union_add_card_inter (column K b) (coveredRows K W)
    change (column K b∪coveredRows K W).card+(column K b∩coveredRows K W).card =
      freq K b+(coveredRows K W).card at h
    omega

/-- A three-hit support obligation, phrased on actual rows, not on the
list obtained by collapsing repeated projections. -/
def ThreeHitSupportV14 (α : Type*) [DecidableEq α] : Prop :=
  ∀ (K : Family α) (W : Finset α),
    (∀ b∈W, freq K b≤3) → CrownJoinV13 K W → (coveredRows K W).card≤9

/-- Three exceptional rows that are each near-full leave at most three
more incidences. This arithmetic consequence is independent of closure. -/
theorem three_crownish_anchors_v14 {K E : Family α} {W : Finset α}
    (hE : E⊆K) (he : E.card=3)
    (hcap : ∀ b∈W, freq K b≤3)
    (hmiss : ∀ T∈E, (W\T).card≤1) : (coveredRows K W).card≤6 := by
  classical
  have hr : ∀ b∈W, freq (K\E) b≤(E.filter (fun T=>b∉T)).card := by
    intro b hb
    have hh := hcap b hb
    have hs := freq_sdiff_exact_v8 hE b
    have ht := Finset.card_filter_add_card_filter_not (s:=E) (fun T=>b∈T)
    change freq E b+(E.filter (fun T=>b∉T)).card=E.card at ht
    omega
  have hsum : (∑ b ∈ W, (E.filter (fun T=>b∉T)).card) =
      ∑ T ∈ E, (W\T).card := by
    classical
    calc
      _ = ∑ b ∈ W, ∑ T ∈ E, (if b∉T then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro b hb
        rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ T ∈ E, ∑ b ∈ W, (if b∉T then 1 else 0 : ℕ) := by rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro T hT
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext b; simp
  have hsum2 : (∑ T ∈ E, (W\T).card)≤3 := by
    calc
      _ ≤ ∑ _T ∈ E, (1:ℕ) := Finset.sum_le_sum (fun T hT=>hmiss T hT)
      _ = 3 := by simp [he]
  have hcount := covered_le_incidence_v14 (K\E) W
  have hi := Finset.sum_le_sum hr
  have hs : coveredRows K W ⊆ coveredRows (K\E) W ∪ E := by
    intro T hT
    obtain ⟨ht,b,hb,hbt⟩ : T∈K ∧ ∃ b∈W, b∈T := by
      simpa only [coveredRows,Finset.mem_filter] using hT
    by_cases h : T∈E
    · exact Finset.mem_union.mpr (Or.inr h)
    · exact Finset.mem_union.mpr (Or.inl ((by
        simp only [coveredRows,Finset.mem_filter]
        exact ⟨Finset.mem_sdiff.mpr ⟨ht,h⟩,b,hb,hbt⟩)))
  have hf := Finset.card_le_card hs
  have hu := Finset.card_union_add_card_inter (coveredRows (K\E) W) E
  omega

/-- With a q=3 support bound, s=6 and the last offset of s=7 reduce to
contradictory containment-pattern bounds. -/
theorem three_hit_pattern_gap_v14 {d N e v z : ℕ}
    (hd : 10≤d) (hv : v≤9) (hn : N=v+z)
    (hcases : (N=d+5 ∧ e≤2) ∨ (N=d+6 ∧ e≤3))
    (hpat : z≤2^e) : N=d+6 ∧ e=3 ∧ 7≤z := by
  have he : e=0 ∨ e=1 ∨ e=2 ∨ e=3 := by omega
  rcases he with h|h|h|h <;> rw [h] at hpat <;> norm_num at hpat <;> omega

/-- Once e=3 and z>=7, a fixed bit or three near-full rows contradict
respectively the pattern bound or the residual-incidence bound. -/
theorem three_hit_last_gap_v14 {d N v z : ℕ}
    (hd : 10≤d) (hn : N=d+6) (hs : N=v+z)
    (hz : z≤8) (hcases : z≤4 ∧ 7≤z ∨ v≤6) : False := by omega

/-- A counterexample to the support bound has a witness projection onto
at most ten coordinates. This keeps the family of physical rows intact. -/
theorem witness_projection_v14 {K : Family α} {W : Finset α}
    (hbad : 10≤(coveredRows K W).card) :
    ∃ I⊆W, I.card≤10 ∧ 10≤(coveredRows K I).card := by
  classical
  obtain ⟨G,hG,hGc⟩ := select_card_subset_v6 (coveredRows K W) 10 hbad
  have hw : ∀ T∈G, ∃ b∈W, b∈T := by
    intro T hT
    have h : T∈K ∧ ∃ b∈W, b∈T := by
      simpa only [coveredRows,Finset.mem_filter] using hG hT
    exact h.2
  let f : Finset α→α := fun T => if h : T∈G then Classical.choose (hw T h)
    else Classical.choose (show ∃ b : α, b∈W from by
      obtain ⟨T,hT⟩ := Finset.card_pos.mp (show 0<G.card by omega)
      obtain ⟨b,hb,_⟩ := hw T hT
      exact ⟨b,hb⟩)
  let I := G.image f
  have hf : ∀ T∈G, f T∈W ∧ f T∈T := by
    intro T hT
    simpa only [f,dif_pos hT] using Classical.choose_spec (hw T hT)
  refine ⟨I,?_,?_,?_⟩
  · intro b hb
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hb
    exact (hf T hT).1
  · exact le_trans Finset.card_image_le (by omega : G.card≤10)
  · have hsub : G⊆coveredRows K I := by
      intro T hT
      have h : T∈K ∧ ∃ b∈W, b∈T := by
        simpa only [coveredRows,Finset.mem_filter] using hG hT
      simp only [coveredRows,Finset.mem_filter]
      exact ⟨h.1,f T,Finset.mem_image.mpr ⟨T,hT,rfl⟩,(hf T hT).2⟩
    have h := Finset.card_le_card hsub
    omega

/-- Retain one coordinate from each distinct physical occurrence column.
No projected physical row is merged, and the cover remains unchanged. -/
theorem dedup_columns_v14 (K : Family α) (W : Finset α) :
    ∃ I⊆W, (∀ b∈I, ∀ c∈I, column K b=column K c → b=c) ∧
      coveredRows K I=coveredRows K W := by
  classical
  let C := W.image (column K)
  have h : ∀ B∈C, ∃ b∈W, column K b=B := by
    intro B hB
    exact Finset.mem_image.mp hB
  by_cases h0 : W.Nonempty
  · let f : Family α→α := fun B => if hB : B∈C then Classical.choose (h B hB) else Classical.choose (show ∃ b : α, b∈W from h0)
    let I := C.image f
    have hf : ∀ B∈C, f B∈W ∧ column K (f B)=B := by
      intro B hB
      simpa only [f,dif_pos hB] using Classical.choose_spec (h B hB)
    refine ⟨I,?_,?_,?_⟩
    · intro b hb
      obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hb
      exact (hf B hB).1
    · intro b hb c hc he
      obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hc
      rw [(hf B hB).2,(hf D hD).2] at he
      exact congrArg f he
    · ext T
      simp only [coveredRows,Finset.mem_filter]
      constructor
      · rintro ⟨hT,b,hb,hbT⟩
        obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hb
        exact ⟨hT,f B,(hf B hB).1,hbT⟩
      · rintro ⟨hT,b,hb,hbT⟩
        have hB : column K b∈C := Finset.mem_image.mpr ⟨b,hb,rfl⟩
        have ht : T∈column K b := Finset.mem_filter.mpr ⟨hT,hbT⟩
        rw [←(hf (column K b) hB).2] at ht
        exact ⟨hT,f (column K b),Finset.mem_image.mpr ⟨column K b,hB,rfl⟩,
          (Finset.mem_filter.mp ht).2⟩
  · have he : W=∅ := Finset.not_nonempty_iff_eq_empty.mp h0
    subst W
    exact ⟨∅,by simp,by simp,rfl⟩

/-- Instantiate the three-hit support bound on actual minimal threatened
thresholds. The only input not already in the V13 candidate chain is the
explicit support assertion. No numerical verdict is imported. -/
theorem root_large_three_hit_v48 {F : Family α} (R : Root F)
    (support : ThreeHitSupportV14 α) (hd : 9≤R.d)
    {s δ : ℕ} (hh : R.h=2*R.d+s)
    (hcase : (s=6 ∧ δ=2) ∨ (s=7 ∧ δ=3))
    {u : α} (hu : u∈rootVarying F R.z)
    (hM : freq (lower F R.z) u+R.d+δ=R.k)
    (humax : ∀ b∈rootVarying F R.z, freq (lower F R.z) b≤freq (lower F R.z) u) : False := by
  classical
  let V := rootVarying F R.z
  let A := lower F R.z
  let H := upper F R.z
  let M := freq A u
  let L := s-2*δ
  let r : α→ℕ := fun b=>M-freq A b
  obtain ⟨C⟩ := root_upper_data R
  let K := C.K
  let Q := C.Q
  let W := V.filter (fun b => r b<L ∧ ∀ c∈V, Q c⊆Q b → Q c=Q b)
  have hW : W⊆V := fun _ hb=>(Finset.mem_filter.mp hb).1
  have hAcard := root_lower_card R
  change A.card+R.h=2*R.k+1 at hAcard
  change M+R.d+δ=R.k at hM
  have hhk := (root_h_bounds R).2
  have hL : 0<L := by dsimp [L]; rcases hcase with h|h <;> omega
  have hML : L<M := by dsimp [L]; rcases hcase with h|h <;> omega
  have hsz : A.card+L=2*M+1 := by dsimp [L]; rcases hcase with h|h <;> omega
  have hlevels : ∀ b∈V, freq A b+r b=M := by
    intro b hb
    have h := humax b hb
    change freq A b≤M at h
    dsimp [r]; omega
  have hother : ∀ b∉V, freq A b≤M-L := by
    intro b hb
    have h := root_nonvarying_cap R hb
    change freq A b≤R.k-R.h at h
    dsimp [L]; rcases hcase with h|h <;> omega
  have hbudget : ∀ b∈V, freq K b≤r b+δ := by
    intro b hb
    have h := basic_upper_frequency_budget (R:=Q) (K:=K) (top:=C.top)
      (cut_absorbs R.minimal.1.1 R.z) C.sub C.threshold C.inj C.topMem C.topFull C.topNot C.selectedNot
      (fun b hb=>root_varying_combined_cap R hb) hb
    change freq A b+freq K b+R.d≤R.k at h
    have hl := hlevels b hb
    omega
  have hcap : ∀ b∈W, freq K b≤3 := by
    intro b hb
    have hb' := Finset.mem_filter.mp hb
    have h := hbudget b hb'.1
    have hr := hb'.2.1
    dsimp [L] at hr
    rcases hcase with h'|h' <;> omega
  have hpred : ∀ b∈V, r b<L → ∃ c∈W, Q c⊆Q b := by
    intro b hb hr
    obtain ⟨c,hc,hcb,hmin⟩ := exists_minimal_threshold_below V Q hb
    have hfreq := threshold_frequency (cut_absorbs R.minimal.1.1 R.z) (C.threshold b hb) (C.threshold c hc) hcb
    change freq A b ≤ freq A c at hfreq
    have h1 := hlevels b hb
    have h2 := hlevels c hc
    exact ⟨c,Finset.mem_filter.mpr ⟨hc,by omega,hmin⟩,hcb⟩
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
  have hZeq : Z=zeroThreatRows K V r L := by
    ext T
    simp only [Z,zeroThreatRows,coveredRows,Finset.mem_sdiff,Finset.mem_filter]
    constructor
    · rintro ⟨hT,hzero⟩
      refine ⟨hT,?_⟩
      intro b hb hr hbT
      obtain ⟨c,hc,hcb⟩ := hpred b hb hr
      have hcol := unused_column_transfer C.sub (C.threshold b hb) (C.threshold c (hW hc)) hcb
      have hct := (Finset.mem_filter.mp (hcol (Finset.mem_filter.mpr ⟨hT,hbT⟩))).2
      exact hzero ⟨hT,c,hc,hct⟩
    · rintro ⟨hT,hzero⟩
      refine ⟨hT,?_⟩
      rintro ⟨_,b,hb,hbt⟩
      exact hzero b (hW hb) (Finset.mem_filter.mp hb).2.1 hbt
  have hsizeK : K.card+1=R.d+s := by have h:=C.size; change K.card+R.d+1=R.h at h; omega
  have hcover := support K W hcap hcrown
  have hZcard := Finset.card_sdiff_add_card_eq_card
    (show coveredRows K W⊆K from fun T hT=>(Finset.mem_filter.mp hT).1)
  change Z.card+(coveredRows K W).card=K.card at hZcard
  have hinj0 := high_offset_pattern_injective (F:=F) (A:=A) (H:=H) (K:=K) (V:=V)
    (R:=Q) (top:=C.top) (r:=r) (L:=L) (x:=u) (M:=M)
    R.minimal (lower_UC R.minimal.1.1 R.z) (root_lower_smaller R)
    hsz hML hL rfl hlevels hother (cut_absorbs R.minimal.1.1 R.z)
    C.sub C.threshold C.topFull C.part C.det
  have hinj : Set.InjOn (exceptionPattern K u) (↑Z : Set (Finset α)) := by rw [hZeq]; exact hinj0
  have hpat := pattern_card_bound_v8 hinj0
  rw [←hZeq] at hpat
  let E := column K u
  have hecap : E.card≤δ := by
    have h := hbudget u hu
    simpa [E,freq,r,M] using h
  have hecases : (K.card=R.d+5 ∧ E.card≤2) ∨ (K.card=R.d+6 ∧ E.card≤3) := by
    rcases hcase with h|h
    · left; omega
    · right; omega
  have heq := ThreeV48.pattern_gap hd hcover (by omega : K.card=(coveredRows K W).card+Z.card)
    hecases (show Z.card≤2^E.card from hpat)
  obtain ⟨hn,he3,hz6⟩ := heq
  have hz8 : Z.card≤8 := by change Z.card≤2^E.card at hpat; rw [he3] at hpat; norm_num at hpat; exact hpat
  have hZzero : ∀ T∈Z, T∩W=∅ := by
    intro T hT
    ext b
    simp only [Finset.mem_inter,Finset.not_mem_empty,iff_false]
    rintro ⟨hbT,hbW⟩
    have ht := Finset.mem_sdiff.mp hT
    exact ht.2 (Finset.mem_filter.mpr ⟨ht.1,b,hbW,hbT⟩)
  have hEsub : E⊆H := fun T hT=>C.sub (Finset.mem_filter.mp hT).1
  have hZsub : Z⊆H := fun T hT=>C.sub (Finset.mem_sdiff.mp hT).1
  have hm : ∀ T : Finset α, (W\T).card+(T∩W).card=W.card := by
    intro T
    have hs : T∩W⊆W := fun _ hb=>(Finset.mem_inter.mp hb).2
    have he : W\(T∩W)=W\T := by ext b; simp
    simpa [he] using Finset.card_sdiff_add_card_eq_card hs
  have hpartX : ∀ T∈H, u∈T → T∈E ∨ W.card≤(T∩W).card+1 := by
    intro T ht huT
    rcases C.part T ht with e|h|⟨q,hq,e⟩
    · have h := hm C.top; right; rw [e]; omega
    · exact Or.inl (Finset.mem_filter.mpr ⟨h,huT⟩)
    · have h := hm (Q q); have h' := hQmiss q hq; right; rw [e]; change W.card≤(Q q∩W).card+1; omega
  have hallhigh : ∀ T∈E, (W\T).card≤1 := by
    intro T ht
    apply Classical.byContradiction
    intro hlow
    have h := hm T
    obtain ⟨Y,hy,_,hY⟩ := low_exception_fixed_v9 (H:=H) (E:=E) (Z:=Z) (W:=W) (x:=u)
      (upper_UC R.minimal.1.1 R.z) hEsub hZsub (fun T hT=>(Finset.mem_filter.mp hT).2)
      hZzero hpartX (Finset.mem_image.mpr ⟨T,ht,rfl⟩) (by omega : (T∩W).card+1<W.card)
    have hC : ({Y}:Family α)⊆E := by simpa using hy
    have hfix := fixed_pattern_bound_v9 (Z:=Z) (E:=E) (C:={Y}) (P:=exceptionPattern K u)
      hC (by
        intro U hu
        constructor
        · intro B hb
          have e := Finset.mem_singleton.mp hb
          subst B
          exact Finset.mem_filter.mpr ⟨hy,hY U hu⟩
        · exact fun _ h=>(Finset.mem_filter.mp h).1) hinj
    rw [he3,Finset.card_singleton] at hfix
    norm_num at hfix
    omega
  have hv := three_crownish_anchors_v14 (show E⊆K from fun T hT=>(Finset.mem_filter.mp hT).1) he3 hcap hallhigh
  omega

/-- Preserve the V14 interface for earlier callers. -/
theorem root_large_three_hit_v14 {F : Family α} (R : Root F)
    (support : ThreeHitSupportV14 α) (hd : 10≤R.d)
    {s δ : ℕ} (hh : R.h=2*R.d+s)
    (hcase : (s=6 ∧ δ=2) ∨ (s=7 ∧ δ=3))
    {u : α} (hu : u∈rootVarying F R.z)
    (hM : freq (lower F R.z) u+R.d+δ=R.k)
    (humax : ∀ b∈rootVarying F R.z, freq (lower F R.z) b≤freq (lower F R.z) u) : False :=
  root_large_three_hit_v48 R support (by omega) hh hcase hu hM humax

-- The next statement is a precise remaining interface, rather than a new
-- axiom or an assertion that the numerical search already proves a theorem.
def LargePoolResidualV14 (α : Type*) [DecidableEq α] : Prop :=
  ∀ (F : Family α) (R : Root F), 10≤R.d → R.h=2*R.d+7 →
    (∃ x∈rootVarying F R.z,
      freq (lower F R.z) x+R.d+2=R.k ∧
      ∀ b∈rootVarying F R.z, freq (lower F R.z) b≤freq (lower F R.z) x) → False

/-- Conditional assembly of the actual V21 large-dimension lemma. -/
theorem root_large_dimension_v14 {F : Family α} (R : Root F)
    (support : ThreeHitSupportV14 α) (pools : LargePoolResidualV14 α)
    (hd : 10≤R.d) : 2*R.d+8≤R.h := by
  have hnear := root_near_saturation_v13 R (by omega)
  by_contra hn
  let s := R.h-2*R.d
  have hs : 4≤s := by dsimp [s]; omega
  have hsd : s≤R.d := by dsimp [s]; omega
  have hh : R.h=2*R.d+s := by dsimp [s]; omega
  obtain ⟨u,hu,δ,hM,hmax,hlo,hhi⟩ := root_residual_offsets R hs hsd hh
  have hcases : (s=6 ∧ δ=2) ∨ (s=7 ∧ δ=3) ∨ (s=7 ∧ δ=2) := by
    dsimp [s] at *; omega
  rcases hcases with h|h|h
  · exact root_large_three_hit_v14 R support hd hh (Or.inl h) hu hM hmax
  · exact root_large_three_hit_v14 R support hd hh (Or.inr h) hu hM hmax
  · exact pools F R hd (by omega) ⟨u,hu,by omega,hmax⟩

#print axioms root_large_three_hit_v48
#print axioms root_large_three_hit_v14
#print axioms root_large_dimension_v14
#print axioms crown_join_restrict_v14
#print axioms covered_le_incidence_v14
#print axioms three_crownish_anchors_v14
#print axioms three_hit_pattern_gap_v14
end Frankl78
