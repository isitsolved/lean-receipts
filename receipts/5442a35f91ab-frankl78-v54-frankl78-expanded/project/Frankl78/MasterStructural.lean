import Frankl78.Master
import Frankl78.HighOffset


namespace Frankl78
open scoped Classical
variable {α : Type*} [DecidableEq α]

/-- All selected upper thresholds and unused members come from the same cut. -/
structure RootUpperData {F : Family α} (R : Root F) where
  Q : α → Finset α
  top : Finset α
  K : Family α
  threshold : ∀ q ∈ rootVarying F R.z, Threshold (upper F R.z) q (Q q)
  inj : Set.InjOn Q (↑(rootVarying F R.z) : Set α)
  topMem : top ∈ upper F R.z
  topFull : ∀ q ∈ rootVarying F R.z, q ∈ top
  sub : K ⊆ upper F R.z
  topNot : top ∉ K
  selectedNot : ∀ q ∈ rootVarying F R.z, Q q ∉ K
  part : ∀ T ∈ upper F R.z, T = top ∨ T ∈ K ∨ ∃ c ∈ rootVarying F R.z, T = Q c
  size : K.card + R.d + 1 = R.h
  det : ∀ T ∈ K, ∀ U ∈ K, (∀ b ∈ rootVarying F R.z, b ∈ T ↔ b ∈ U) → T = U

theorem root_upper_data {F : Family α} (R : Root F) : Nonempty (RootUpperData R) := by
  classical
  let V := rootVarying F R.z
  let H := upper F R.z
  have hU : UC H := upper_UC R.minimal.1.1 R.z
  have hv : ∀ q ∈ V, Varies H q := fun q hq => root_varying_is_varying R.minimal.1.1 R.zActive hq
  have he : ∀ q : α, ∃ T : Finset α, q ∈ V → Threshold H q T := by
    intro q
    by_cases hq : q ∈ V
    · obtain ⟨T,hT⟩ := exists_threshold hU q (hv q hq).2
      exact ⟨T,fun _ => hT⟩
    · exact ⟨∅,fun h => False.elim (hq h)⟩
  let Q : α → Finset α := fun q => Classical.choose (he q)
  have hQ : ∀ q ∈ V, Threshold H q (Q q) := fun q => Classical.choose_spec (he q)
  have hne : ∀ q ∈ V, q ≠ R.z := fun q hq => (Finset.mem_erase.mp (Finset.mem_sdiff.mp hq).1).1
  have hact : ∀ q ∈ V, Active F q := fun q hq =>
    mem_activeGround.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hq).1).2
  have hi : Set.InjOn Q (↑V : Set α) := by
    intro q hq u hu hEq
    by_contra hn
    exact cut_threshold_distinct R.minimal.1 R.supportMinimal (hne q hq) (hne u hu)
      (hact q hq) hn (hQ q hq) (hQ u hu) hEq
  obtain ⟨T,hT,hzT⟩ := R.zActive
  have hTH : T.erase R.z ∈ H := Finset.mem_image.mpr
    ⟨T,Finset.mem_filter.mpr ⟨hT,hzT⟩,rfl⟩
  obtain ⟨M,hM,_,hMtop⟩ := exists_join_bound hU _ hTH H (fun _ h => h)
  have hf : ∀ q ∈ V, q ∈ M := by
    intro q hq
    obtain ⟨S,hS,hqS⟩ := (hv q hq).1
    exact hMtop S hS hqS
  let C := insert M (V.image Q)
  let K := H \ C
  have hMC : M ∉ V.image Q := by
    intro hm
    obtain ⟨q,hq,hqm⟩ := Finset.mem_image.mp hm
    exact (hQ q hq).2.1 (hqm.symm ▸ hf q hq)
  have hCH : C ⊆ H := by
    intro S hS
    rcases Finset.mem_insert.mp hS with e | hsel
    · subst S; exact hM
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hsel
      exact (hQ q hq).1
  have hCcard : C.card = V.card+1 := by
    change (insert M (V.image Q)).card = V.card+1
    rw [Finset.card_insert_of_not_mem hMC,Finset.card_image_of_injOn hi]
  have hsum := Finset.card_sdiff_add_card_eq_card hCH
  have hsize : K.card + R.d + 1 = R.h := by
    change K.card + C.card = H.card at hsum
    change K.card + V.card + 1 = H.card
    omega
  refine ⟨⟨Q,M,K,hQ,hi,hM,hf,?_,?_,?_,?_,hsize,?_⟩⟩
  · exact fun _ h => (Finset.mem_sdiff.mp h).1
  · exact fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)
  · intro q hq h
    exact (Finset.mem_sdiff.mp h).2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨q,hq,rfl⟩)))
  · intro S hS
    by_cases hC : S ∈ C
    · rcases Finset.mem_insert.mp hC with e | hsel
      · exact Or.inl e
      · obtain ⟨q,hq,heq⟩ := Finset.mem_image.mp hsel
        exact Or.inr (Or.inr ⟨q,hq,heq.symm⟩)
    · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hS,hC⟩))
  · intro T hT U hU heq
    apply root_upper_projection_inj (Finset.mem_sdiff.mp hT).1 (Finset.mem_sdiff.mp hU).1
    ext q
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hq,hqV⟩; exact ⟨(heq q hqV).mp hq,hqV⟩
    · rintro ⟨hq,hqV⟩; exact ⟨(heq q hqV).mpr hq,hqV⟩

theorem root_varying_combined_cap {F : Family α} (R : Root F) {b : α}
    (hb : b ∈ rootVarying F R.z) : freq (lower F R.z) b + freq (upper F R.z) b ≤ R.k := by
  rw [lower_upper_freq_identity F (Finset.mem_erase.mp (Finset.mem_sdiff.mp hb).1).1]
  exact root_cap R b

/-- Nonvarying lower frequencies are bounded even for inactive coordinates. -/
theorem root_nonvarying_cap {F : Family α} (R : Root F) {b : α}
    (hb : b ∉ rootVarying F R.z) : freq (lower F R.z) b ≤ R.k-R.h := by
  classical
  by_cases ha : Active (lower F R.z) b
  · obtain ⟨B,hB,hbB⟩ := ha
    have hh := Finset.mem_filter.mp hB
    have hne : b ≠ R.z := fun he => hh.2 (he ▸ hbB)
    have hact : Active F b := ⟨B,hh.1,hbB⟩
    have hc : b ∈ rootCommon F R.z := by
      by_contra hnot
      exact hb (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne,mem_activeGround.mpr hact⟩,hnot⟩)
    have hcol : column (upper F R.z) b = upper F R.z := by
      ext T
      simp only [column,Finset.mem_filter]
      exact ⟨And.left,fun hT => ⟨hT,(root_common_mem.mp hc).2.2 T hT⟩⟩
    have hu : freq (upper F R.z) b = R.h := by unfold freq Root.h; rw [hcol]
    have he := lower_upper_freq_identity F hne
    have hcap := root_cap R b
    omega
  · rw [freq_eq_zero_of_not_active ha]; exact Nat.zero_le _

theorem root_lower_smaller {F : Family α} (R : Root F) : (lower F R.z).card < F.card := by
  have h := root_lower_card R
  have hp := (root_h_bounds R).1
  have hs := R.size
  omega

theorem root_d_ge_three {F : Family α} (R : Root F) : 3 ≤ R.d := by
  have hb := root_basic_dimension R
  have hp := root_strict_power_bound R
  by_contra hn
  have hc : R.d = 0 ∨ R.d = 1 ∨ R.d = 2 := by omega
  rcases hc with e|e|e <;> rw [e] at hb hp <;> norm_num at hb hp <;> omega

/-- The previously generic zero-offset theorem, now applied to a real Root. -/
theorem root_no_top_offset {F : Family α} (R : Root F) {s : ℕ}
    (hs : 0 < s) (hsd : s ≤ R.d) (hh : R.h = 2*R.d+s)
    {x : α} (hxV : x ∈ rootVarying F R.z)
    (hx : freq (lower F R.z) x = R.k-R.d) : False := by
  obtain ⟨C⟩ := root_upper_data R
  have hcut : (lower F R.z).card + (upper F R.z).card = F.card := by
    have h := root_lower_card R
    have hm := R.size
    change (lower F R.z).card+R.h=F.card
    omega
  have hK : C.K.card+1=R.d+s := by have h := C.size; omega
  exact no_zero_offset_in_band (R := C.Q) (top := C.top) (K := C.K)
    R.minimal (lower_UC R.minimal.1.1 R.z) (root_lower_smaller R)
    R.size hcut (root_h_bounds R).2 hh hs hsd (le_trans (by decide : 2 ≤ 3) (root_d_ge_three R))
    hK hxV hx (cut_absorbs R.minimal.1.1 R.z) C.sub C.threshold C.inj C.topMem
    C.topFull C.topNot C.selectedNot (fun b hb => root_varying_combined_cap R hb)
    (fun b hb => root_nonvarying_cap R hb) C.part C.det

/-- Lemmas 3.3--3.4: s=1 or 2 forces a forbidden zero offset. -/
theorem root_parity_bound {F : Family α} (R : Root F) :
    2*R.d+3 ≤ R.h ∧ (R.h%2=0 → 2*R.d+4 ≤ R.h) := by
  have hb := root_basic_dimension R
  have hd := root_d_ge_three R
  have hmain : 2*R.d+3 ≤ R.h := by
    by_contra hn
    let s := R.h-2*R.d
    have hs : 0 < s := by dsimp [s]; omega
    have hs2 : s ≤ 2 := by dsimp [s]; omega
    have hh : R.h=2*R.d+s := by dsimp [s]; omega
    obtain ⟨x,hx,hhalf⟩ := root_lower_half R
    have hf := root_basic_lower_cap R hx
    have hcard := root_lower_card R
    have hmax : freq (lower F R.z) x=R.k-R.d := by omega
    exact root_no_top_offset R hs (by omega) hh hx hmax
  exact ⟨hmain,fun he => by omega⟩

/-- Instantiates the zero/one-offset elimination for any actual root in the
stated band. The existential anchor is selected by actual lower frequency. -/
theorem root_residual_offsets {F : Family α} (R : Root F) {s : ℕ}
    (hs : 4 ≤ s) (hsd : s ≤ R.d) (hh : R.h=2*R.d+s) :
    ∃ x ∈ rootVarying F R.z, ∃ δ : ℕ,
      freq (lower F R.z) x+R.d+δ=R.k ∧
      (∀ b ∈ rootVarying F R.z, freq (lower F R.z) b ≤ freq (lower F R.z) x) ∧
      2 ≤ δ ∧ 2*δ+1 ≤ s := by
  obtain ⟨b,hb,hhalf⟩ := root_lower_half R
  obtain ⟨x,hx,hmax,_⟩ := exists_lex_anchor (lower F R.z) (upper F R.z) (rootVarying F R.z) ⟨b,hb⟩
  have hxhalf : (lower F R.z).card ≤ 2*freq (lower F R.z) x := by
    have h := hmax b hb
    omega
  have hcap := root_basic_lower_cap R hx
  let δ := R.k-(freq (lower F R.z) x+R.d)
  have hδ : freq (lower F R.z) x+R.d+δ=R.k := by dsimp [δ]; omega
  obtain ⟨C⟩ := root_upper_data R
  have hcut : (lower F R.z).card + (upper F R.z).card = F.card := by
    have h := root_lower_card R
    have hm := R.size
    change (lower F R.z).card+R.h=F.card
    omega
  have hK : C.K.card+1=R.d+s := by have h := C.size; omega
  have hres := residual_offset_in_band (R := C.Q) (top := C.top) (K := C.K)
    R.minimal (lower_UC R.minimal.1.1 R.z) (upper_UC R.minimal.1.1 R.z)
    (root_lower_smaller R) R.size hcut (root_h_bounds R).2 hh hs hsd hK
    hx hδ hxhalf hmax (cut_absorbs R.minimal.1.1 R.z) C.sub C.threshold C.inj C.topMem
    C.topFull C.topNot C.selectedNot (fun b hb => root_varying_combined_cap R hb)
    (fun b hb => root_nonvarying_cap R hb) C.part C.det
  exact ⟨x,hx,δ,hδ,hmax,hres.1,hres.2⟩

theorem root_no_offset_four {F : Family α} (R : Root F) (hd : 4 ≤ R.d) :
    R.h ≠ 2*R.d+4 := by
  intro hh
  obtain ⟨x,hx,δ,hδ,hmax,hlo,hhi⟩ := root_residual_offsets R (by decide : 4 ≤ 4) hd hh
  omega

/-- At s=5 the only possible remaining offset is the exact lower half. -/
theorem root_offset_five_exact_half {F : Family α} (R : Root F) (hd : 5 ≤ R.d)
    (hh : R.h=2*R.d+5) :
    ∃ x ∈ rootVarying F R.z, 2*freq (lower F R.z) x=(lower F R.z).card ∧
      ∀ b ∈ rootVarying F R.z, freq (lower F R.z) b ≤ freq (lower F R.z) x := by
  obtain ⟨x,hx,δ,hδ,hmax,hlo,hhi⟩ := root_residual_offsets R (by decide : 4 ≤ 5) hd hh
  have hc := root_lower_card R
  exact ⟨x,hx,by omega,hmax⟩

/-- Rows which meet a set of columns. -/
noncomputable def coveredRows (K : Family α) (W : Finset α) : Family α := by
  classical
  exact K.filter (fun T => ∃ b ∈ W, b ∈ T)

/-- If each column contains at most one row, their union has at most
as many rows as there are columns. No symmetry or search is used. -/
theorem singleton_columns_cover_bound (K : Family α) (W : Finset α)
    (h : ∀ b ∈ W, freq K b ≤ 1) : (coveredRows K W).card ≤ W.card := by
  classical
  induction W using Finset.induction_on with
  | empty => simp [coveredRows]
  | @insert b W hb ih =>
    have h' : ∀ q ∈ W, freq K q ≤ 1 := fun q hq => h q (Finset.mem_insert.mpr (Or.inr hq))
    have hbc := h b (Finset.mem_insert_self _ _)
    have he : coveredRows K (insert b W) = column K b ∪ coveredRows K W := by
      ext T
      simp only [coveredRows,column,Finset.mem_filter,Finset.mem_insert,Finset.mem_union]
      constructor
      · rintro ⟨hT,q,hq,hqT⟩
        rcases hq with he | hq
        · subst q; exact Or.inl ⟨hT,hqT⟩
        · exact Or.inr ⟨hT,q,hq,hqT⟩
      · rintro (⟨hT,hbT⟩ | ⟨hT,q,hq,hqT⟩)
        · exact ⟨hT,b,Or.inl rfl,hbT⟩
        · exact ⟨hT,q,Or.inr hq,hqT⟩
    rw [he,Finset.card_insert_of_not_mem hb]
    have hu := Finset.card_union_add_card_inter (column K b) (coveredRows K W)
    have hi := ih h'
    change (column K b).card ≤ 1 at hbc
    omega

/-- The abstract contradiction behind h=2d+3. The full varying ground
separates physical rows, and at most two of them omit every maximal column. -/
theorem singleton_column_gap_impossible {K : Family α} {V W : Finset α}
    (hWV : W ⊆ V) (hK : K.card=V.card+2)
    (hfreq : ∀ b ∈ W, freq K b ≤ 1)
    (hzero : (K \ coveredRows K W).card ≤ 2)
    (hdet : ∀ T ∈ K, ∀ U ∈ K, (∀ b ∈ V, b ∈ T ↔ b ∈ U) → T=U) : False := by
  classical
  have hc := singleton_columns_cover_bound K W hfreq
  have hsub : coveredRows K W ⊆ K := fun _ ht => (Finset.mem_filter.mp ht).1
  have hs := Finset.card_sdiff_add_card_eq_card hsub
  have hWVcard := Finset.card_le_card hWV
  have heq : W.card=V.card := by omega
  have hW := Finset.eq_of_subset_of_card_le hWV (by omega : V.card ≤ W.card)
  let Z := K \ coveredRows K W
  have hZ : 2 ≤ Z.card := by change 2 ≤ (K \ coveredRows K W).card; omega
  obtain ⟨T,hT⟩ := Finset.card_pos.mp (show 0 < Z.card by omega)
  have hsmall : Z ⊆ ({T} : Family α) := by
    intro U hU
    have hT' := Finset.mem_sdiff.mp hT
    have hU' := Finset.mem_sdiff.mp hU
    apply Finset.mem_singleton.mpr
    apply hdet U hU'.1 T hT'.1
    intro b hb
    have hbW : b ∈ W := hW.symm ▸ hb
    have hUb : b ∉ U := fun h => hU'.2 (Finset.mem_filter.mpr ⟨hU'.1,b,hbW,h⟩)
    have hTb : b ∉ T := fun h => hT'.2 (Finset.mem_filter.mpr ⟨hT'.1,b,hbW,h⟩)
    simp [hUb,hTb]
  have hz := Finset.card_le_card hsmall
  simp at hz
  omega

/-- Exclude s=3 by the zero-offset result or the singleton-column
contradiction. This replaces the first near-saturation layer and does
not depend on a small-budget computer search. -/
theorem root_no_offset_three {F : Family α} (R : Root F) (hh : R.h=2*R.d+3) : False := by
  classical
  let V := rootVarying F R.z
  let A := lower F R.z
  let H := upper F R.z
  have hd := root_d_ge_three R
  have hc := root_lower_card R
  have hhcap := (root_h_bounds R).2
  obtain ⟨b,hb,hhalf⟩ := root_lower_half R
  obtain ⟨x,hx,hmax,_⟩ := exists_lex_anchor A H V ⟨b,hb⟩
  have hxh : A.card ≤ 2*freq A x := by
    have h := hmax b hb
    change A.card ≤ 2*freq A b at hhalf
    omega
  have hcap := root_basic_lower_cap R hx
  have hm : freq A x+R.d=R.k ∨ freq A x+R.d+1=R.k := by
    change freq A x+R.d ≤ R.k at hcap
    change A.card+R.h=2*R.k+1 at hc
    omega
  rcases hm with h0 | h1
  · exact root_no_top_offset R (by decide : 0 < 3) hd hh hx (by dsimp only [A] at h0; omega)
  · obtain ⟨C⟩ := root_upper_data R
    let M := freq A x
    let r : α → ℕ := fun q => M-freq A q
    let W := V.filter (fun q => r q < 1)
    have hlevels : ∀ q ∈ V, freq A q+r q=M := by
      intro q hq
      have h := hmax q hq
      dsimp [r,M]
      omega
    have hbudget : ∀ q ∈ V, freq C.K q ≤ r q+1 := by
      intro q hq
      have he := basic_upper_frequency_budget (R := C.Q) (K := C.K) (top := C.top)
        (cut_absorbs R.minimal.1.1 R.z) C.sub C.threshold C.inj C.topMem C.topFull C.topNot C.selectedNot
        (fun b hb => root_varying_combined_cap R hb) hq
      have hl := hlevels q hq
      change freq A q+freq C.K q+R.d ≤ R.k at he
      change freq A x+R.d+1=R.k at h1
      change freq A q+r q=freq A x at hl
      omega
    have hxK : freq C.K x ≤ 1 := by
      have h := hbudget x hx
      simpa [r,M] using h
    have hsize : A.card+1=2*M+1 := by
      change A.card+R.h=2*R.k+1 at hc
      dsimp [M]
      omega
    have hML : 1 < M := by dsimp [M]; omega
    have hother : ∀ q ∉ V, freq A q ≤ M-1 := by
      intro q hq
      have he := root_nonvarying_cap R hq
      change freq A q ≤ R.k-R.h at he
      dsimp [M]
      omega
    have hpat := high_offset_pattern_injective (F := F) (A := A) (H := H)
      (K := C.K) (V := V) (R := C.Q) (top := C.top) (r := r) (L := 1) (x := x) (M := M)
      R.minimal (lower_UC R.minimal.1.1 R.z) (root_lower_smaller R)
      hsize hML (by decide) rfl hlevels hother (cut_absorbs R.minimal.1.1 R.z)
      C.sub C.threshold C.topFull C.part C.det
    have hbound := pattern_card_bound_v8 hpat
    have htwo : (zeroThreatRows C.K V r 1).card ≤ 2 := by
      have hh' : freq C.K x=0 ∨ freq C.K x=1 := by omega
      rcases hh' with e|e <;> rw [e] at hbound <;> norm_num at hbound <;> omega
    have heq : zeroThreatRows C.K V r 1 = C.K \ coveredRows C.K W := by
      ext T
      simp only [zeroThreatRows,coveredRows,W,Finset.mem_filter,Finset.mem_sdiff]
      constructor
      · rintro ⟨hT,hzero⟩
        refine ⟨hT,?_⟩
        rintro ⟨_,q,⟨hq,hr⟩,hqT⟩
        exact hzero q hq hr hqT
      · rintro ⟨hT,hn⟩
        refine ⟨hT,?_⟩
        intro q hq hr hqT
        exact hn ⟨hT,q,⟨hq,hr⟩,hqT⟩
    have hK : C.K.card=V.card+2 := by
      have h := C.size
      change C.K.card=R.d+2
      omega
    have hw : W ⊆ V := fun q hq => (Finset.mem_filter.mp hq).1
    have hfw : ∀ q ∈ W, freq C.K q ≤ 1 := by
      intro q hq
      have h := Finset.mem_filter.mp hq
      have hc := hbudget q h.1
      omega
    exact singleton_column_gap_impossible hw hK hfw (heq ▸ htwo) C.det

/-- After the parity refinement, the varying dimension is at least four. -/
theorem root_d_ge_four {F : Family α} (R : Root F) : 4 ≤ R.d := by
  have hd := root_d_ge_three R
  have hh := (root_parity_bound R).1
  have hp := root_strict_power_bound R
  by_contra hn
  have he : R.d=3 := by omega
  rw [he] at hh hp
  norm_num at hh hp
  omega

/-- The low-frequency gate is now derived without the shape search at h=10,11,12. -/
theorem root_min_frequency {F : Family α} (R : Root F) : 13 ≤ R.h := by
  have hd := root_d_ge_four R
  have hp := (root_parity_bound R).1
  have h3 : R.h ≠ 2*R.d+3 := root_no_offset_three R
  have h4 := root_no_offset_four R hd
  omega

/-- Counting singleton-side rows without merging physical members. -/
def oneSide (A : Family α) (p q : α) : Family α :=
  A.filter (fun T => p ∈ T ∧ q ∉ T)

theorem oneSide_width {A : Family α} {J : Finset α} {Q : α → Finset α}
    (hQ : ∀ q ∈ J, Threshold A q (Q q))
    (ha : ∀ p ∈ J, ∀ q ∈ J, Q p ⊆ Q q → p = q)
    {p q : α} (hp : p ∈ J) (hq : q ∈ J) (t : ℕ)
    (hbudget : freq (properUnselected A J Q) p ≤ t) : (oneSide A p q).card ≤ t+1 := by
  classical
  let U := column (properUnselected A J Q) p
  have hsub : oneSide A p q ⊆ insert (Q q) U := by
    intro T hT
    have h := Finset.mem_filter.mp hT
    by_cases hsel : T ∈ selected J Q
    · obtain ⟨r,hr,he⟩ := Finset.mem_image.mp hsel
      have hs : Q r ⊆ Q q := by rw [he]; exact (hQ q hq).2.2 T h.1 h.2.2
      have heq := ha r hr q hq hs
      subst r
      exact Finset.mem_insert.mpr (Or.inl he.symm)
    · have hproper : T ∈ properUnselected A J Q := Finset.mem_filter.mpr
        ⟨h.1,⟨⟨p,Finset.mem_inter.mpr ⟨h.2.1,hp⟩⟩,fun hs => h.2.2 (hs hq),hsel⟩⟩
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hproper,h.2.1⟩))
  have hn : Q q ∉ U := by
    intro h
    have h' := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.2.2
    exact h' (Finset.mem_image.mpr ⟨q,hq,rfl⟩)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_not_mem hn] at hc
  change U.card ≤ t at hbudget
  omega

/-- Each p-pair has a distinct singleton-side endpoint on the two coordinates. -/
theorem pair_side_count {A : Family α} {p q : α} (hpq : p ≠ q) :
    (physicalSources A p).card ≤ (oneSide A p q).card+(oneSide A q p).card := by
  classical
  let S := physicalSources A p
  let L := oneSide A p q
  let R := oneSide A q p
  let f : Finset α → Finset α := fun T => if q ∈ T then T else insert p T
  have hmaps : ∀ T ∈ S, f T ∈ L ∪ R := by
    intro T hT
    have h := Finset.mem_filter.mp hT
    by_cases hq : q ∈ T
    · have hr : T ∈ R := Finset.mem_filter.mpr ⟨h.1,hq,h.2.1⟩
      exact Finset.mem_union.mpr (Or.inr (by simpa [f,hq] using hr))
    · have hq' : q ∉ insert p T := by simp [Finset.mem_insert,Ne.symm hpq,hq]
      have hl : insert p T ∈ L := Finset.mem_filter.mpr ⟨h.2.2,by simp [hq']⟩
      exact Finset.mem_union.mpr (Or.inl (by simpa [f,hq] using hl))
  have hinv : ∀ T ∈ S, (f T).erase p=T := by
    intro T hT
    have hn := (Finset.mem_filter.mp hT).2.1
    by_cases hq : q ∈ T <;> simp [f,hq,hn]
  have hi : Set.InjOn f (↑S : Set (Finset α)) := by
    intro T hT U hU he
    calc
      T = (f T).erase p := (hinv T hT).symm
      _ = (f U).erase p := congrArg (fun B : Finset α => B.erase p) he
      _ = U := hinv U hU
  have hc : S.card ≤ (L∪R).card := by
    apply Finset.card_le_card_of_injOn f hmaps
    exact hi
  have hsum := Finset.card_union_add_card_inter L R
  change S.card ≤ L.card+R.card
  omega

/-- The slackTwo field is now derived from the actual common cut rather than
assumed. Comparable thresholds force t≥4; otherwise the two widths suffice. -/
theorem root_slack_two {F : Family α} (R : Root F) (t : ℕ)
    (hj : 2 ≤ R.j) (ht : R.h+R.j+R.g+t=R.k+1) : 2 ≤ t := by
  classical
  let J := rootCommon F R.z
  let A := lower F R.z
  obtain ⟨Q,hQ⟩ := exists_common_thresholds R.minimal.1.1 R.emptyMember R.z J
  have hc : ∀ q ∈ J, q ≠ R.z ∧ ∀ T ∈ upper F R.z, q ∈ T := by
    intro q hq
    have hh := root_common_mem.mp hq
    exact ⟨hh.1,hh.2.2⟩
  have hpairs : ∀ q ∈ J, 5 ≤ (physicalSources A q).card := by
    intro q hq
    exact common_five_sources R.minimal R.supportMinimal R.k R.size
      (root_common_mem.mp hq).2.1 (hc q hq).1 (hc q hq).2
  have hbudget : ∀ q ∈ J, freq (properUnselected A J Q) q ≤ t := by
    intro q hq
    have h := actual_common_trace_budget R.minimal.1 R.supportMinimal R.zActive R.k R.size J hc Q hQ hq
    change R.h+R.j+R.g+freq (properUnselected A J Q) q ≤ R.k+1 at h
    omega
  by_contra hn
  have ha : ∀ p ∈ J, ∀ q ∈ J, Q p ⊆ Q q → p=q := by
    intro p hp q hq hs
    by_contra hne
    have hC : ∀ r ∈ ({q} : Finset α), r ∈ J ∧ r ≠ p ∧ Q p ⊆ Q r ∧ Q r ⊆ Q q := by
      intro r hr
      have he := Finset.mem_singleton.mp hr
      subst r
      exact ⟨hq,Ne.symm hne,hs,fun _ h => h⟩
    have hchain : ∀ r ∈ ({q} : Finset α), ∀ s ∈ ({q} : Finset α), Q r ⊆ Q s ∨ Q s ⊆ Q r := by
      intro r hr s hs'
      have er := Finset.mem_singleton.mp hr
      have es := Finset.mem_singleton.mp hs'
      subst r; subst s
      exact Or.inl (fun _ h => h)
    have h := common_chain_budget hQ hp hq hs ({q} : Finset α) hC hchain
      (fun r hr => hpairs r (hC r hr).1)
    have hp' := hbudget p hp
    simp only [Finset.card_singleton, mul_one] at h
    dsimp only [A] at hp'; omega
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < J.card by change 0 < R.j; omega)
  have hcard := Finset.card_erase_add_one hp
  have hJ : 2 ≤ J.card := hj
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < (J.erase p).card by omega)
  have hq' := Finset.mem_erase.mp hq
  have hL := oneSide_width hQ ha hp hq'.2 t (hbudget p hp)
  have hR := oneSide_width hQ ha hq'.2 hp t (hbudget q hq'.2)
  have hpair := pair_side_count (A := A) (Ne.symm hq'.1)
  have hp' := hpairs p hp
  dsimp only [A] at hpair hp'; omega

#print axioms root_upper_data
#print axioms root_parity_bound
#print axioms root_residual_offsets
#print axioms root_no_offset_three
#print axioms root_min_frequency
#print axioms root_slack_two
end Frankl78
