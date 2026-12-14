import Frankl78.MatchingSource

/-! V24: final two-target source, six singleton members.
The arithmetic packet is separated from the
actual double erasure and the physical pair witness. No external PASS is used. -/
namespace Frankl78
set_option maxHeartbeats 2000000
open scoped Classical
variable {α : Type*} [DecidableEq α]

/-- A fixed missing member outside the doubles supplies one extra absence. -/
theorem source_extra_absence_v24 {A H : Family α} {x : α} {T : Finset α}
    (hT : T∈H) (hx : x∉T) (hTA : T∉A) :
    freq H x + (A∩H).card - freq (A∩H) x + 1 ≤ H.card := by
  classical
  let D := A∩H
  let N := D.filter (fun B=>x∉B)
  have hn : N.card+freq D x=D.card := by
    have h := Finset.card_filter_add_card_filter_not (s:=D) (fun B=>x∈B)
    change freq D x+N.card=D.card at h
    omega
  have hnot : T∉N := by
    intro h
    exact hTA (Finset.mem_inter.mp (Finset.mem_filter.mp h).1).1
  have hsub : insert T N⊆H.filter (fun B=>x∉B) := by
    intro B hB
    rcases Finset.mem_insert.mp hB with rfl|hB
    · exact Finset.mem_filter.mpr ⟨hT,hx⟩
    · obtain ⟨hBD,hBx⟩ := Finset.mem_filter.mp hB
      exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hBD).2,hBx⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_not_mem hnot] at hle
  have hc := Finset.card_filter_add_card_filter_not (s:=H) (fun B=>x∈B)
  change freq H x+(H.filter (fun B=>x∉B)).card=H.card at hc
  change freq H x+D.card-freq D x+1≤H.card
  omega

/-- The six-singleton projection packet. Every numerical input is an exact
physical count or a one-sided bound, with separate geometry below. -/
theorem source_six_packet_v24 {F A H : Family α} {k : ℕ} {x : α}
    (hmin : CardMinimal F) (hsize : F.card=2*k+1) (hk : 13≤k)
    (hU : UC (A∪H)) (hAbs : Absorbs A H) (hH : UC H)
    (hcard : (A∪H).card+(A∩H).card+6=F.card)
    (hh : H.card+3=k) (hD : (A∩H).card≤5)
    (ha : 1≤freq (A∩H) x)
    (hx : freq A x+freq H x=k-2)
    (hcap : ∀ y, freq A y+freq H y≤k-2)
    (hmiss : ∀ y, Active A y → (∃ B∈A,x∈B ∧ y∉B) →
       freq A y+freq H y≤k-6 ∧ 2≤freq (A∩H) y)
    (hupperMiss : ∃ T∈H,x∉T ∧ T∉A) : False := by
  classical
  let P := A∪H
  let D := A∩H
  let e := D.card
  let a := freq D x
  let r := e+2-2*a
  have hAe := freq_le_card D x
  change a≤e at hAe
  have hae : 1≤a := ha
  have he5 : e≤5 := hD
  have hre : r≤e := by dsimp [r]; omega
  have hrineq : e+2≤2*a+r := by dsimp [r]; omega
  have hPcard : P.card+e+6=2*k+1 := hcard.trans hsize
  have hsplit : ∀ y, freq P y+freq D y=freq A y+freq H y :=
    freq_union_inter A H
  obtain ⟨T,hT,hTx,hTA⟩ := hupperMiss
  have habs := source_extra_absence_v24 hT hTx hTA
  change freq H x+e-a+1≤H.card at habs
  have hAonly : freq (A\H) x+a=freq A x := by
    have h := freq_sdiff_exact_v8 (Finset.inter_subset_left : D⊆A) x
    have heq : A\D=A\H := by
      ext B; simp only [D,Finset.mem_sdiff,Finset.mem_inter]; tauto
    rw [heq] at h
    exact h
  let C : Finset α → Prop := fun B=>B∉H ∧ x∈B
  have hclass : P.filter C=column (A\H) x := by
    ext B
    simp only [P,C,column,Finset.mem_filter,Finset.mem_union,Finset.mem_sdiff]
    tauto
  have hav : r≤(P.filter C).card := by
    rw [hclass]
    change r≤freq (A\H) x
    dsimp [r]
    omega
  obtain ⟨G,hGP,hGU,hGc,_,hfreq⟩ := safe_packet (F:=P) hU (lower_only_operand hAbs hH x) r hav
  have hG2 : 2≤G.card := by omega
  have hGsmall : G.card<F.card := by omega
  apply hmin.2 G hGsmall
  refine ⟨hGU,nontrivial_of_card_ge_two hG2,?_⟩
  intro y hy
  have hmono := freq_mono hGP y
  have hsum := hsplit y
  have hcy := hcap y
  by_cases hyA : Active A y
  · by_cases hm : ∃ B∈A,x∈B ∧ y∉B
    · obtain ⟨hmisscap,hmissdouble⟩ := hmiss y hyA hm
      -- Since e+r≤10, even the largest possible missed column is strict.
      change 2≤freq D y at hmissdouble; omega
    · have hforced : ∀ B∈A,x∈B→y∈B := by
        intro B hB hxB
        apply Classical.byContradiction; intro hny
        exact hm ⟨B,hB,hxB,hny⟩
      have hcol : column D x⊆column D y := by
        intro B hB
        obtain ⟨hBD,hBx⟩ := Finset.mem_filter.mp hB
        exact Finset.mem_filter.mpr ⟨hBD,hforced B (Finset.mem_inter.mp hBD).1 hBx⟩
      have hdy := Finset.card_le_card hcol
      change a≤freq D y at hdy
      have hf := hfreq y (by
        intro B hB hC
        have hBA := (Finset.mem_union.mp hB).resolve_right hC.1
        exact hforced B hBA hC.2)
      omega
  · have hz := freq_eq_zero_of_not_active hyA
    have hcol : column P y⊆H\D := by
      intro B hB
      obtain ⟨hBP,hBy⟩ := Finset.mem_filter.mp hB
      have hnA : B∉A := fun h=>hyA ⟨B,h,hBy⟩
      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hBP).resolve_left hnA,?_⟩
      exact fun hd=>hnA (Finset.mem_inter.mp hd).1
    have hbound := Finset.card_le_card hcol
    change freq P y≤(H\D).card at hbound
    have hc := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right : D⊆H)
    change (H\D).card+e=H.card at hc
    omega

/-- Removing two coordinates is a literal map; the common bits are not
counted as two independent collisions. -/
def pairTagV24 (q r : α) (B : Finset α) : Finset α := (B.erase q).erase r

theorem pairTag_mem_v24 {q r y : α} {B : Finset α} :
    y∈pairTagV24 q r B ↔ y≠q ∧ y≠r ∧ y∈B := by
  simp only [pairTagV24,Finset.mem_erase]
  tauto

theorem pairTag_union_v24 (q r : α) (B T : Finset α) :
    pairTagV24 q r (B∪T)=pairTagV24 q r B∪pairTagV24 q r T := by
  ext y
  simp only [Finset.mem_union,pairTag_mem_v24]
  tauto

theorem pairTag_fixed_v24 {q r : α} {B : Finset α} (hq : q∉B) (hr : r∉B) :
    pairTagV24 q r B=B := by
  simp [pairTagV24,Finset.erase_eq_of_not_mem hq,Finset.erase_eq_of_not_mem hr]

theorem pairTag_full_inj_v24 {q r : α} {A B : Finset α}
    (hAq : q∈A) (hAr : r∈A) (hBq : q∈B) (hBr : r∈B)
    (he : pairTagV24 q r A=pairTagV24 q r B) : A=B := by
  ext y
  by_cases hq : y=q
  · subst y; simp [hAq,hBq]
  · by_cases hr : y=r
    · subst y; simp [hAr,hBr]
    · have h := Iff.of_eq (congrArg (fun S : Finset α=>y∈S) he)
      simpa [pairTag_mem_v24,hq,hr] using h

/-- Exactly the singleton rows removed before projecting. -/
def singletonRowsV24 (F : Family α) (q r : α) : Family α :=
  sink10V23 F q r∪sink01V23 F q r

def emptyRowsV24 (F : Family α) (q r : α) : Family α :=
  F.filter (fun B=>q∉B ∧ r∉B)

def fullRowsV24 (F : Family α) (q r : α) : Family α :=
  F.filter (fun B=>q∈B ∧ r∈B)

def fullTagsV24 (F : Family α) (q r : α) : Family α :=
  (fullRowsV24 F q r).image (pairTagV24 q r)

theorem singletonRows_sub_v24 (F : Family α) (q r : α) : singletonRowsV24 F q r⊆F := by
  intro B hB
  rcases Finset.mem_union.mp hB with h|h <;> exact (Finset.mem_filter.mp h).1

theorem retained_trace_v24 {F : Family α} {q r : α} {B : Finset α} :
    B∈F\singletonRowsV24 F q r ↔ B∈F ∧ (q∈B↔r∈B) := by
  simp only [singletonRowsV24,sink10V23,sink01V23,Finset.mem_sdiff,
    Finset.mem_union,Finset.mem_filter]
  tauto

theorem retained_UC_v24 {F : Family α} (hU : UC F) (q r : α) :
    UC (F\singletonRowsV24 F q r) := by
  intro A hA B hB
  obtain ⟨hAF,ha⟩ := retained_trace_v24.mp hA
  obtain ⟨hBF,hb⟩ := retained_trace_v24.mp hB
  refine retained_trace_v24.mpr ⟨hU A hAF B hBF,?_⟩
  simp only [Finset.mem_union]; tauto

theorem retained_partition_v24 (F : Family α) (q r : α) :
    F\singletonRowsV24 F q r=emptyRowsV24 F q r∪fullRowsV24 F q r := by
  ext B
  rw [retained_trace_v24]
  simp only [emptyRowsV24,fullRowsV24,Finset.mem_union,Finset.mem_filter]
  tauto

theorem empty_full_disjoint_v24 (F : Family α) (q r : α) :
    Disjoint (emptyRowsV24 F q r) (fullRowsV24 F q r) := by
  apply Finset.disjoint_left.mpr
  intro B hB hC
  exact (Finset.mem_filter.mp hB).2.1 (Finset.mem_filter.mp hC).2.1

theorem fullTags_card_v24 (F : Family α) (q r : α) :
    (fullTagsV24 F q r).card=(fullRowsV24 F q r).card := by
  unfold fullTagsV24
  apply Finset.card_image_of_injOn
  intro A hA B hB he
  exact pairTag_full_inj_v24 (Finset.mem_filter.mp hA).2.1 (Finset.mem_filter.mp hA).2.2
    (Finset.mem_filter.mp hB).2.1 (Finset.mem_filter.mp hB).2.2 he

theorem fullTags_freq_v24 (F : Family α) {q r y : α} (hq : y≠q) (hr : y≠r) :
    freq (fullTagsV24 F q r) y=freq (fullRowsV24 F q r) y := by
  have he : column (fullTagsV24 F q r) y=(column (fullRowsV24 F q r) y).image (pairTagV24 q r) := by
    ext B
    constructor
    · intro hB
      obtain ⟨hBH,hyB⟩ := Finset.mem_filter.mp hB
      obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hBH
      exact Finset.mem_image.mpr ⟨T,Finset.mem_filter.mpr ⟨hT,(pairTag_mem_v24.mp hyB).2.2⟩,rfl⟩
    · intro hB
      obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨hTF,hyT⟩ := Finset.mem_filter.mp hT
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨T,hTF,rfl⟩,
        pairTag_mem_v24.mpr ⟨hq,hr,hyT⟩⟩
  unfold freq
  rw [he]
  apply Finset.card_image_of_injOn
  intro A hA B hB h
  have ha := Finset.mem_filter.mp (Finset.mem_filter.mp hA).1
  have hb := Finset.mem_filter.mp (Finset.mem_filter.mp hB).1
  exact pairTag_full_inj_v24 ha.2.1 ha.2.2 hb.2.1 hb.2.2 h

/-- The projected upper is absorbing, including all original upper members
with the cut bit p retained. -/
theorem actual_projection_v24 {F : Family α} (hU : UC F) (q r : α) :
    UC (emptyRowsV24 F q r∪fullTagsV24 F q r) ∧
    UC (fullTagsV24 F q r) ∧ Absorbs (emptyRowsV24 F q r) (fullTagsV24 F q r) := by
  classical
  let E := emptyRowsV24 F q r
  let H := fullTagsV24 F q r
  have hEU : UC E := by
    intro A hA B hB
    obtain ⟨hAF,haq,har⟩ := Finset.mem_filter.mp hA
    obtain ⟨hBF,hbq,hbr⟩ := Finset.mem_filter.mp hB
    exact Finset.mem_filter.mpr ⟨hU A hAF B hBF,by simp [haq,har,hbq,hbr]⟩
  have hHU : UC H := by
    intro A hA B hB
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨hSF,hsq,hsr⟩ := Finset.mem_filter.mp hS
    obtain ⟨hTF,htq,htr⟩ := Finset.mem_filter.mp hT
    exact Finset.mem_image.mpr ⟨S∪T,Finset.mem_filter.mpr ⟨hU S hSF T hTF,by simp [hsq,hsr]⟩,
      pairTag_union_v24 q r S T⟩
  have hAbs : Absorbs E H := by
    intro A hA B hB
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨hAF,haq,har⟩ := Finset.mem_filter.mp hA
    obtain ⟨hTF,htq,htr⟩ := Finset.mem_filter.mp hT
    refine Finset.mem_image.mpr ⟨A∪T,Finset.mem_filter.mpr ⟨hU A hAF T hTF,by simp [htq,htr]⟩,?_⟩
    rw [pairTag_union_v24,pairTag_fixed_v24 haq har]
  refine ⟨?_,hHU,hAbs⟩
  intro A hA B hB
  rcases Finset.mem_union.mp hA with hA|hA <;> rcases Finset.mem_union.mp hB with hB|hB
  · exact Finset.mem_union.mpr (Or.inl (hEU A hA B hB))
  · exact Finset.mem_union.mpr (Or.inr (hAbs A hA B hB))
  · exact Finset.mem_union.mpr (Or.inr (by simpa [Finset.union_comm] using hAbs B hB A hA))
  · exact Finset.mem_union.mpr (Or.inr (hHU A hA B hB))

end Frankl78

namespace Frankl78
set_option maxHeartbeats 2000000
open scoped Classical
variable {α : Type*} [DecidableEq α]

def toggleV24 (i : α) (B : Finset α) : Finset α :=
  if i∈B then B.erase i else insert i B

def edgeRowsV24 (F : Family α) (q r i : α) : Family α :=
  (singletonRowsV24 F q r).filter (fun B=>toggleV24 i B∈F)

theorem singletonRows_symm_v24 (F : Family α) (q r : α) :
    singletonRowsV24 F q r=singletonRowsV24 F r q := by
  have h1 : sink10V23 F q r=sink01V23 F r q := rfl
  have h2 : sink01V23 F q r=sink10V23 F r q := rfl
  unfold singletonRowsV24
  rw [h1,h2,Finset.union_comm]

theorem physical_edge_rows_v24 {F : Family α} {q r : α} (hqr : q≠r) :
    (physicalSources F q).card≤(edgeRowsV24 F q r q).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun B : Finset α=>if r∈B then B else insert q B)
  · intro B hB
    obtain ⟨hBF,hBq,hi⟩ := Finset.mem_filter.mp hB
    by_cases hr : r∈B
    · simp only [if_pos hr]
      exact Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inr
        (Finset.mem_filter.mpr ⟨hBF,hr,hBq⟩)),by simpa [toggleV24,hBq] using hi⟩
    · simp only [if_neg hr]
      have hri : r∉insert q B := by simp [Ne.symm hqr,hr]
      exact Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inl
        (Finset.mem_filter.mpr ⟨hi,by simp,hri⟩)),by
          simpa [toggleV24,hBq] using hBF⟩
  · intro A hA B hB he
    have ha := (Finset.mem_filter.mp hA).2.1
    have hb := (Finset.mem_filter.mp hB).2.1
    have h := congrArg (fun T : Finset α=>T.erase q) he
    by_cases hra : r∈A <;> by_cases hrb : r∈B <;>
      simpa [hra,hrb,ha,hb] using h

/-- Both mates of a singleton row give the same tag in the empty and full
projected fibres. The row remains a physical row until the final projection. -/
theorem double_edge_tag_v24 {F : Family α} {q r : α} {B : Finset α}
    (hqr : q≠r) (hq : B∈edgeRowsV24 F q r q) (hr : B∈edgeRowsV24 F q r r) :
    pairTagV24 q r B∈emptyRowsV24 F q r∩fullTagsV24 F q r := by
  obtain ⟨hBD,hqmate⟩ := Finset.mem_filter.mp hq
  have hrmate := (Finset.mem_filter.mp hr).2
  have hE : pairTagV24 q r B∈emptyRowsV24 F q r := by
    rcases Finset.mem_union.mp hBD with hB|hB
    · obtain ⟨_,hBq,hBr⟩ := Finset.mem_filter.mp hB
      have he : B.erase q=pairTagV24 q r B := by
        ext y; simp only [Finset.mem_erase,pairTag_mem_v24]
        constructor
        · rintro ⟨hyq,hyB⟩
          exact ⟨hyq,fun h=>hBr (h ▸ hyB),hyB⟩
        · rintro ⟨hyq,_,hyB⟩; exact ⟨hyq,hyB⟩
      have hm : B.erase q∈F := by simpa [toggleV24,hBq] using hqmate
      refine Finset.mem_filter.mpr ⟨he ▸ hm,?_,?_⟩ <;>
        simp [pairTag_mem_v24]
    · obtain ⟨_,hBr,hBq⟩ := Finset.mem_filter.mp hB
      have he : B.erase r=pairTagV24 q r B := by
        simp [pairTagV24,Finset.erase_eq_of_not_mem hBq]
      have hm : B.erase r∈F := by simpa [toggleV24,hBr] using hrmate
      refine Finset.mem_filter.mpr ⟨he ▸ hm,?_,?_⟩ <;>
        simp [pairTag_mem_v24]
  have hH : pairTagV24 q r B∈fullTagsV24 F q r := by
    rcases Finset.mem_union.mp hBD with hB|hB
    · obtain ⟨_,hBq,hBr⟩ := Finset.mem_filter.mp hB
      have hm : insert r B∈F := by simpa [toggleV24,hBr] using hrmate
      apply Finset.mem_image.mpr
      refine ⟨insert r B,Finset.mem_filter.mpr ⟨hm,by simp [hBq],by simp⟩,?_⟩
      ext y; simp only [pairTag_mem_v24,Finset.mem_insert]; tauto
    · obtain ⟨_,hBr,hBq⟩ := Finset.mem_filter.mp hB
      have hm : insert q B∈F := by simpa [toggleV24,hBq] using hqmate
      apply Finset.mem_image.mpr
      refine ⟨insert q B,Finset.mem_filter.mpr ⟨hm,by simp,by simp [hBr]⟩,?_⟩
      ext y; simp only [pairTag_mem_v24,Finset.mem_insert]; tauto
  exact Finset.mem_inter.mpr ⟨hE,hH⟩

/-- Five edges in each direction and six singleton rows force an x-free
physical row with both mates if only two singleton rows contain x. -/
theorem source_overlap_witness_v24 {F : Family α} {q r x : α} (hqr : q≠r)
    (hu : (singletonRowsV24 F q r).card=6)
    (hq : 5≤(physicalSources F q).card) (hr : 5≤(physicalSources F r).card)
    (hx : freq (singletonRowsV24 F q r) x=2) :
    ∃ B∈singletonRowsV24 F q r, x∉B ∧
      pairTagV24 q r B∈emptyRowsV24 F q r∩fullTagsV24 F q r := by
  classical
  let Q := edgeRowsV24 F q r q
  let R := edgeRowsV24 F q r r
  let D := singletonRowsV24 F q r
  have hQ : 5≤Q.card := le_trans hq (physical_edge_rows_v24 hqr)
  have hR : 5≤R.card := by
    have h := le_trans hr (physical_edge_rows_v24 (Ne.symm hqr) (F:=F))
    unfold edgeRowsV24 at h
    rw [singletonRows_symm_v24 F r q] at h
    exact h
  have hsub : Q∪R⊆D := by
    intro B hB
    rcases Finset.mem_union.mp hB with hB|hB <;> exact (Finset.mem_filter.mp hB).1
  have hc := Finset.card_union_add_card_inter Q R
  have hle := Finset.card_le_card hsub
  have hD6 : D.card=6 := hu
  have h4 : 4≤(Q∩R).card := by omega
  have hex : ∃ B∈Q∩R,x∉B := by
    apply Classical.byContradiction; intro hn
    push_neg at hn
    have hsub' : Q∩R⊆column D x := by
      intro B hB
      exact Finset.mem_filter.mpr ⟨hsub (Finset.mem_union.mpr (Or.inl
        (Finset.mem_inter.mp hB).1)),hn B hB⟩
    have h := Finset.card_le_card hsub'
    change (Q∩R).card≤freq D x at h
    have h2 : freq D x=2 := hx
    omega
  obtain ⟨B,hB,hBx⟩ := hex
  exact ⟨B,hsub (Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hB).1)),hBx,
    double_edge_tag_v24 hqr (Finset.mem_inter.mp hB).1 (Finset.mem_inter.mp hB).2⟩

/-- Exact physical singleton cardinality in a source cut. -/
theorem source_singleton_count_v24 {F : Family α} {p q r : α}
    (hq : ProperImpliesV23 F p q) (hr : ProperImpliesV23 F p r) :
    (singletonRowsV24 F q r).card=(oneSide (lower F p) q r).card+
      (oneSide (lower F p) r q).card := by
  have heX : sink10V23 F q r=oneSide (lower F p) q r := by
    ext B
    simp only [sink10V23,oneSide,lower,Finset.mem_filter]
    constructor
    · rintro ⟨hBF,hBq,hBr⟩
      exact ⟨⟨hBF,fun h=>hBr (hr.2 B hBF h)⟩,hBq,hBr⟩
    · rintro ⟨⟨hBF,_⟩,hBq,hBr⟩; exact ⟨hBF,hBq,hBr⟩
  have heY : sink01V23 F q r=oneSide (lower F p) r q := by
    ext B
    simp only [sink01V23,oneSide,lower,Finset.mem_filter]
    constructor
    · rintro ⟨hBF,hBr,hBq⟩
      exact ⟨⟨hBF,fun h=>hBq (hq.2 B hBF h)⟩,hBr,hBq⟩
    · rintro ⟨⟨hBF,_⟩,hBr,hBq⟩; exact ⟨hBF,hBr,hBq⟩
  have hd : Disjoint (sink10V23 F q r) (sink01V23 F q r) := by
    apply Finset.disjoint_left.mpr
    intro B hB hC
    exact (Finset.mem_filter.mp hC).2.2 (Finset.mem_filter.mp hB).2.1
  rw [singletonRowsV24,Finset.card_union_of_disjoint hd,heX,heY]

end Frankl78

namespace Frankl78
set_option maxHeartbeats 2000000
open scoped Classical
variable {α : Type*} [DecidableEq α]

/-- Final six-singleton branch of Lemma 9.1. The proof uses the actual
physical families and retains the cut coordinate while deleting both targets. -/
theorem root_two_target_six_impossible_v24 {F : Family α} (R : Root F)
    (hspan : R.k≤R.h+8) {p q r : α} (hp : Active F p) (hqr : q≠r)
    (hq : ProperImpliesV23 F p q) (hr : ProperImpliesV23 F p r)
    (hsix : (oneSide (lower F p) q r).card+(oneSide (lower F p) r q).card=6) : False := by
  classical
  let J := rootCommon F p
  let X := sink10V23 F q r
  let Y := sink01V23 F q r
  let D := X∪Y
  let S := F\D
  let G := F.filter (fun T=>q∉T ∧ r∉T)
  let C := F.filter (fun T=>q∈T ∧ r∈T)
  obtain ⟨hj,hh,hg,_,_⟩ := root_two_target_width_v23 R hspan hp hqr hq hr
  have hqA : Active F q := by
    obtain ⟨T,hT,hpT⟩ := hp
    exact ⟨T,hT,hq.2 T hT hpT⟩
  have hrA : Active F r := by
    obtain ⟨T,hT,hpT⟩ := hp
    exact ⟨T,hT,hr.2 T hT hpT⟩
  have hqJ : q∈J := by
    unfold J; rw [←source_common_eq_v23 hp]
    exact mem_impSucc_v23.mpr ⟨mem_activeGround.mpr hqA,hq⟩
  have hrJ : r∈J := by
    unfold J; rw [←source_common_eq_v23 hp]
    exact mem_impSucc_v23.mpr ⟨mem_activeGround.mpr hrA,hr⟩
  have hJ : J=({q,r} : Finset α) := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl <;> assumption
    · simp [J,hqr,hj]
  have hXe : X=oneSide (lower F p) q r := by
    ext T
    simp only [X,sink10V23,oneSide,lower,Finset.mem_filter]
    constructor
    · rintro ⟨hTF,hqT,hrT⟩
      exact ⟨⟨hTF,fun h=>hrT (hr.2 T hTF h)⟩,hqT,hrT⟩
    · rintro ⟨⟨hTF,_⟩,hqT,hrT⟩
      exact ⟨hTF,hqT,hrT⟩
  have hYe : Y=oneSide (lower F p) r q := by
    ext T
    simp only [Y,sink01V23,oneSide,lower,Finset.mem_filter]
    constructor
    · rintro ⟨hTF,hrT,hqT⟩
      exact ⟨⟨hTF,fun h=>hqT (hq.2 T hTF h)⟩,hrT,hqT⟩
    · rintro ⟨⟨hTF,_⟩,hrT,hqT⟩
      exact ⟨hTF,hrT,hqT⟩
  have hXY : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro T hTX hTY
    exact (Finset.mem_filter.mp hTY).2.2 (Finset.mem_filter.mp hTX).2.1
  have hu : D.card=6 := by
    rw [Finset.card_union_of_disjoint hXY,hXe,hYe]
    exact hsix
  have hsub : D⊆F := by
    intro T hT
    rcases Finset.mem_union.mp hT with h|h
    · exact (Finset.mem_filter.mp h).1
    · exact (Finset.mem_filter.mp h).1
  obtain ⟨Q,hQ⟩ := exists_common_thresholds R.minimal.1.1 R.emptyMember p J
  have hqR := source_threshold_coatom_v23 R hspan hp hQ hrJ hqJ hqr
  have hrR := source_threshold_coatom_v23 R hspan hp hQ hqJ hrJ (Ne.symm hqr)
  have hXN : X.Nonempty := by
    rw [hXe]
    exact ⟨Q r,Finset.mem_filter.mpr ⟨(hQ r hrJ).1,hqR,(hQ r hrJ).2.1⟩⟩
  have hYN : Y.Nonempty := by
    rw [hYe]
    exact ⟨Q q,Finset.mem_filter.mpr ⟨(hQ q hqJ).1,hrR,(hQ q hqJ).2.1⟩⟩
  have hX : UC X := by
    intro A hA B hB
    obtain ⟨hAF,hAq,hAr⟩ := Finset.mem_filter.mp hA
    obtain ⟨hBF,hBq,hBr⟩ := Finset.mem_filter.mp hB
    exact Finset.mem_filter.mpr ⟨R.minimal.1.1 A hAF B hBF,by simp [hAq,hAr,hBr]⟩
  have hY : UC Y := by
    intro A hA B hB
    obtain ⟨hAF,hAr,hAq⟩ := Finset.mem_filter.mp hA
    obtain ⟨hBF,hBr,hBq⟩ := Finset.mem_filter.mp hB
    exact Finset.mem_filter.mpr ⟨R.minimal.1.1 A hAF B hBF,by simp [hAr,hAq,hBq]⟩
  have hGX : Absorbs G X := by
    intro A hA B hB
    obtain ⟨hAF,hAq,hAr⟩ := Finset.mem_filter.mp hA
    obtain ⟨hBF,hBq,hBr⟩ := Finset.mem_filter.mp hB
    exact Finset.mem_filter.mpr ⟨R.minimal.1.1 A hAF B hBF,by simp [hBq,hAr,hBr]⟩
  have hGY : Absorbs G Y := by
    intro A hA B hB
    obtain ⟨hAF,hAq,hAr⟩ := Finset.mem_filter.mp hA
    obtain ⟨hBF,hBr,hBq⟩ := Finset.mem_filter.mp hB
    exact Finset.mem_filter.mpr ⟨R.minimal.1.1 A hAF B hBF,by simp [hBr,hAq,hBq]⟩
  have hSiff : ∀ T,T∈S ↔ T∈F ∧ (q∈T↔r∈T) := by
    intro T
    simp only [S,D,X,Y,sink10V23,sink01V23,Finset.mem_sdiff,Finset.mem_union,Finset.mem_filter]
    tauto
  have hS : UC S := by
    intro A hA B hB
    obtain ⟨hAF,hAe⟩ := (hSiff A).mp hA
    obtain ⟨hBF,hBe⟩ := (hSiff B).mp hB
    refine (hSiff (A∪B)).mpr ⟨R.minimal.1.1 A hAF B hBF,?_⟩
    simp only [Finset.mem_union]; tauto
  have hGsub : G⊆S := by
    intro T hT
    obtain ⟨hTF,hnq,hnr⟩ := Finset.mem_filter.mp hT
    exact (hSiff T).mpr ⟨hTF,by tauto⟩
  have hop : ∀ x, OperandClass S (fun T=>T∈G ∧ x∈T) := by
    intro x A hA B hB hab
    obtain ⟨_,hnq,hnr⟩ := Finset.mem_filter.mp hab.1
    have hAF := ((hSiff A).mp hA).1
    have hBF := ((hSiff B).mp hB).1
    have hAG : A∈G := Finset.mem_filter.mpr ⟨hAF,fun h=>hnq (Finset.mem_union.mpr (Or.inl h)),
      fun h=>hnr (Finset.mem_union.mpr (Or.inl h))⟩
    have hBG : B∈G := Finset.mem_filter.mpr ⟨hBF,fun h=>hnq (Finset.mem_union.mpr (Or.inr h)),
      fun h=>hnr (Finset.mem_union.mpr (Or.inr h))⟩
    rcases Finset.mem_union.mp hab.2 with h|h
    · exact Or.inl ⟨hAG,h⟩
    · exact Or.inr ⟨hBG,h⟩
  have hCp : C.filter (fun T=>p∈T)=column F p := by
    ext T
    simp only [C,column,Finset.mem_filter]
    constructor
    · rintro ⟨⟨hTF,_,_⟩,hpT⟩; exact ⟨hTF,hpT⟩
    · rintro ⟨hTF,hpT⟩; exact ⟨⟨hTF,hq.2 T hTF hpT,hr.2 T hTF hpT⟩,hpT⟩
  have hCn : C.filter (fun T=>p∉T)=fullTrace (lower F p) J := by
    ext T
    simp only [C,fullTrace,lower,Finset.mem_filter,hJ]
    constructor
    · rintro ⟨⟨hTF,hqT,hrT⟩,hpT⟩
      refine ⟨⟨hTF,hpT⟩,?_⟩
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl <;> assumption
    · rintro ⟨⟨hTF,hpT⟩,hsub⟩
      exact ⟨⟨hTF,hsub (by simp),hsub (by simp)⟩,hpT⟩
  have hcc := Finset.card_filter_add_card_filter_not (s:=C) (fun T=>p∈T)
  rw [hCp,hCn] at hcc
  have hpc : (upper F p).card=freq F p := upper_card F p
  change freq F p+(fullTrace (lower F p) J).card=C.card at hcc
  have hCcap : C.card=R.k-3 := by dsimp only [J] at hcc; omega
  have hScover : S⊆G∪C := by
    intro T hT
    obtain ⟨hTF,hEq⟩ := (hSiff T).mp hT
    by_cases hqT : q∈T
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hTF,hqT,hEq.mp hqT⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hTF,hqT,fun h=>hqT (hEq.mpr h)⟩))
  have hDwidth : (singletonRowsV24 F q r).card=6 := hu
  have hSsize := Finset.card_sdiff_add_card_eq_card hsub
  change S.card+D.card=F.card at hSsize
  have hphys := root_pairs R p hp
  have hh5 := Finset.card_le_card (Finset.inter_subset_right : lower F p∩upper F p⊆upper F p)
  have hk : 13≤R.k := by omega
  have hS2 : 2≤S.card := by have hs := R.size; omega
  obtain ⟨MX,hMX,hMXG⟩ := sink_fibre_top_v23 hX hXN hGX
  obtain ⟨MY,hMY,hMYG⟩ := sink_fibre_top_v23 hY hYN hGY
  have hsplit : ∀ y, freq S y+freq X y+freq Y y=freq F y := by
    intro y
    have h := freq_sdiff_exact_v8 hsub y
    rw [sink_freq_disjoint_v23 hXY y] at h
    change freq S y+freq X y+freq Y y=freq F y
    rw [Nat.add_assoc]; exact h
  have hScap : ∀ y, freq S y≤R.k-2 := by
    intro y
    by_cases hy : Active G y
    · have h1 := sink_fibre_top_hit_v23 hMX (hMXG y hy)
      have h2 := sink_fibre_top_hit_v23 hMY (hMYG y hy)
      have hf := hsplit y
      have hc := root_cap R y
      omega
    · have hcol : column S y⊆C := by
        intro B hB
        obtain ⟨hBS,hyB⟩ := Finset.mem_filter.mp hB
        rcases Finset.mem_union.mp (hScover hBS) with hBG|hBC
        · exact False.elim (hy ⟨B,hBG,hyB⟩)
        · exact hBC
      have h := Finset.card_le_card hcol
      change freq S y≤C.card at h
      omega
  have hSsmall : S.card<F.card := by omega
  obtain ⟨x,hx,hhalf⟩ := half_of_not_strict hS (nontrivial_of_card_ge_two hS2)
    (R.minimal.2 S hSsmall)
  have hxS : freq S x=R.k-2 := by have hc := hScap x; have hs := R.size; omega
  have hxG : Active G x := by
    apply Classical.byContradiction; intro hn
    have hcol : column S x⊆C := by
      intro B hB
      obtain ⟨hBS,hBx⟩ := Finset.mem_filter.mp hB
      rcases Finset.mem_union.mp (hScover hBS) with hBG|hBC
      · exact False.elim (hn ⟨B,hBG,hBx⟩)
      · exact hBC
    have h := Finset.card_le_card hcol
    change freq S x≤C.card at h
    omega
  have hfx := hsplit x
  have hcapx := root_cap R x
  have hxX := sink_fibre_top_hit_v23 hMX (hMXG x hxG)
  have hxY := sink_fibre_top_hit_v23 hMY (hMYG x hxG)
  have h1X : freq X x=1 := by omega
  have h1Y : freq Y x=1 := by omega
  have hDx : freq (singletonRowsV24 F q r) x=2 := by
    change freq (X∪Y) x=2
    rw [sink_freq_disjoint_v23 hXY x,h1X,h1Y]
  have hq5 := root_pairs R q hqA
  have hr5 := root_pairs R r hrA
  rw [←sources_eq_doubles] at hq5 hr5
  obtain ⟨B,hBD,hBx,hBtag⟩ := source_overlap_witness_v24 hqr hDwidth hq5 hr5 hDx
  let H := fullTagsV24 F q r
  let T := pairTagV24 q r B
  have hTG : T∈G := (Finset.mem_inter.mp hBtag).1
  have hTH : T∈H := (Finset.mem_inter.mp hBtag).2
  have hTx : x∉T := fun h=>hBx (pairTag_mem_v24.mp h).2.2
  obtain ⟨hPU,hHU,hAbs⟩ := actual_projection_v24 R.minimal.1.1 q r
  have hGU : UC G := by
    intro A hA B hB
    obtain ⟨hAF,haq,har⟩ := Finset.mem_filter.mp hA
    obtain ⟨hBF,hbq,hbr⟩ := Finset.mem_filter.mp hB
    exact Finset.mem_filter.mpr ⟨R.minimal.1.1 A hAF B hBF,by simp [haq,har,hbq,hbr]⟩
  obtain ⟨M,hMG,_,hMtop⟩ := exists_join_bound hGU T hTG G (fun _ h=>h)
  have hMH : M∈H := by
    have h := hAbs M hMG T hTH
    rwa [Finset.union_eq_left.mpr (hMtop T hTG)] at h
  have hxM : x∈M := by
    obtain ⟨U,hU,hUx⟩ := hxG
    exact hMtop U hU hUx
  have hTne : T≠M := fun h=>hTx (h.symm ▸ hxM)
  have hDpos : 1≤freq (G∩H) x := freq_pos_of_active ⟨M,Finset.mem_inter.mpr ⟨hMG,hMH⟩,hxM⟩
  have hHcard : H.card=C.card := fullTags_card_v24 F q r
  have hpart : S=G∪C := retained_partition_v24 F q r
  have hsep : Disjoint G C := empty_full_disjoint_v24 F q r
  have hprojcard : (G∪H).card+(G∩H).card+6=F.card := by
    have hgc := Finset.card_union_of_disjoint hsep
    rw [←hpart] at hgc
    have hh := Finset.card_union_add_card_inter G H
    omega
  have hGp : ∀ U∈G,p∉U := by
    intro U hU hpU
    obtain ⟨hUF,hUq,_⟩ := Finset.mem_filter.mp hU
    exact hUq (hq.2 U hUF hpU)
  have hDle : (G∩H).card≤5 := by
    have hsub' : G∩H⊆(C.filter (fun U=>p∉U)).image (pairTagV24 q r) := by
      intro U hU
      obtain ⟨hUG,hUH⟩ := Finset.mem_inter.mp hU
      obtain ⟨V,hVC,he⟩ := Finset.mem_image.mp hUH
      have hVp : p∉V := by
        intro hpV
        apply hGp U hUG
        rw [←he]
        exact pairTag_mem_v24.mpr ⟨hq.1,hr.1,hpV⟩
      exact Finset.mem_image.mpr ⟨V,Finset.mem_filter.mpr ⟨hVC,hVp⟩,he⟩
    have h := Finset.card_le_card hsub'
    have h' : ((C.filter (fun U=>p∉U)).image (pairTagV24 q r)).card ≤
        (C.filter (fun U=>p∉U)).card := Finset.card_image_le
    have hf := h.trans h'
    rw [hCn,show (fullTrace (lower F p) J).card=5 from hg] at hf
    exact hf
  have hfreqid : ∀ y, y≠q → y≠r → freq G y+freq H y=freq S y := by
    intro y hyq hyr
    have h := sink_freq_disjoint_v23 hsep y
    rw [←hpart] at h
    rw [fullTags_freq_v24 F hyq hyr]
    exact h.symm
  have hxq : x≠q := by
    obtain ⟨U,hU,hUx⟩ := hxG
    exact fun h=>(Finset.mem_filter.mp hU).2.1 (h ▸ hUx)
  have hxr : x≠r := by
    obtain ⟨U,hU,hUx⟩ := hxG
    exact fun h=>(Finset.mem_filter.mp hU).2.2 (h ▸ hUx)
  have hxp : x≠p := by
    obtain ⟨U,hU,hUx⟩ := hxG
    exact fun h=>hGp U hU (h ▸ hUx)
  have hxsum : freq G x+freq H x=R.k-2 := (hfreqid x hxq hxr).trans hxS
  have hcap : ∀ y,freq G y+freq H y≤R.k-2 := by
    intro y
    by_cases hq' : y=q
    · subst y
      have h1 : ¬Active G q := by
        rintro ⟨U,hU,hUq⟩; exact (Finset.mem_filter.mp hU).2.1 hUq
      have h2 : ¬Active H q := by
        rintro ⟨U,hU,hUq⟩
        obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hU
        exact (pairTag_mem_v24.mp hUq).1 rfl
      simp [freq_eq_zero_of_not_active h1,freq_eq_zero_of_not_active h2]
    · by_cases hr' : y=r
      · subst y
        have h1 : ¬Active G r := by
          rintro ⟨U,hU,hUr⟩; exact (Finset.mem_filter.mp hU).2.2 hUr
        have h2 : ¬Active H r := by
          rintro ⟨U,hU,hUr⟩
          obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hU
          exact (pairTag_mem_v24.mp hUr).2.1 rfl
        simp [freq_eq_zero_of_not_active h1,freq_eq_zero_of_not_active h2]
      · rw [hfreqid y hq' hr']; exact hScap y
  have hmiss : ∀ y, Active G y → (∃ U∈G,x∈U ∧ y∉U) →
      freq G y+freq H y≤R.k-6 ∧ 2≤freq (G∩H) y := by
    intro y hyG hy
    obtain ⟨U,hUG,hUx,hUy⟩ := hy
    have hallX : ∀ V∈X,y∈V := fun V hV=>sink_unique_top_forcing_v23
      hGX hMX (hMXG x hxG) (hMXG y hyG) h1X hUG hUx hUy hV
    have hallY : ∀ V∈Y,y∈V := fun V hV=>sink_unique_top_forcing_v23
      hGY hMY (hMYG x hxG) (hMYG y hyG) h1Y hUG hUx hUy hV
    have hallD : ∀ V∈D,y∈V := by
      intro V hV
      rcases Finset.mem_union.mp hV with hV|hV
      · exact hallX V hV
      · exact hallY V hV
    have hcolD : column D y=D := by
      ext V; simp only [column,Finset.mem_filter]; exact ⟨And.left,fun h=>⟨h,hallD V h⟩⟩
    have hfd := freq_sdiff_exact_v8 hsub y
    unfold freq at hfd
    rw [hcolD] at hfd
    change freq S y+D.card=freq F y at hfd
    have hc := root_cap R y
    obtain ⟨V,hVG,hyV⟩ := hyG
    have hyq : y≠q := fun h=>(Finset.mem_filter.mp hVG).2.1 (h ▸ hyV)
    have hyr : y≠r := fun h=>(Finset.mem_filter.mp hVG).2.2 (h ▸ hyV)
    have hyT : y∈T := pairTag_mem_v24.mpr ⟨hyq,hyr,hallD B hBD⟩
    have hyM : y∈M := hMtop V hVG hyV
    have htwo : ({T,M} : Family α)⊆column (G∩H) y := by
      intro W hW
      simp only [Finset.mem_insert,Finset.mem_singleton] at hW
      rcases hW with rfl|rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hTG,hTH⟩,hyT⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hMG,hMH⟩,hyM⟩
    have htwo' := Finset.card_le_card htwo
    simp [hTne] at htwo'
    refine ⟨?_,htwo'⟩
    rw [hfreqid y hyq hyr]
    omega
  have hupperMiss : ∃ U∈H,x∉U ∧ U∉G := by
    have hxF : Active F x := by
      obtain ⟨V,hV,hVx⟩ := hxG
      exact ⟨V,(Finset.mem_filter.mp hV).1,hVx⟩
    have hnotJ : x∉J := by rw [hJ]; simp [hxq,hxr]
    have hnot : ¬∀ U∈upper F p,x∈U := fun h=>hnotJ (root_common_mem.mpr ⟨hxp,hxF,h⟩)
    push_neg at hnot
    obtain ⟨U,hU,hUx⟩ := hnot
    obtain ⟨V,hV,he⟩ := Finset.mem_image.mp hU
    obtain ⟨hVF,hVp⟩ := Finset.mem_filter.mp hV
    have hVC : V∈C := Finset.mem_filter.mpr ⟨hVF,hq.2 V hVF hVp,hr.2 V hVF hVp⟩
    refine ⟨pairTagV24 q r V,Finset.mem_image.mpr ⟨V,hVC,rfl⟩,?_,?_⟩
    · intro hxV
      apply hUx
      rw [←he]
      exact Finset.mem_erase.mpr ⟨hxp,(pairTag_mem_v24.mp hxV).2.2⟩
    · intro hG
      exact hGp _ hG (pairTag_mem_v24.mpr ⟨hq.1,hr.1,hVp⟩)
  exact source_six_packet_v24 R.minimal R.size hk hPU hAbs hHU hprojcard
    (by change H.card+3=R.k; omega) hDle hDpos hxsum hcap hmiss hupperMiss

/-- The remaining V23 shared-source obligation is now derived from the
physical projection packet, not supplied as an external hypothesis. -/
theorem root_no_shared_source_v24 {F : Family α} (R : Root F)
    (hspan : R.k≤R.h+8) : NoSharedSourceV23 F := by
  classical
  apply Classical.byContradiction; intro hn
  obtain ⟨p,q,r,hp,hqr,hq,hr,_,_,_,hsix⟩ := root_shared_source_residual_v23 R hspan hn
  exact root_two_target_six_impossible_v24 R hspan hp hqr hq hr hsix

/-- A Lean formulation of Lemma 9.1, including both degree bounds
and exclusion of a vertex with an incoming and an outgoing proper edge. -/
theorem root_matching_v24 {F : Family α} (R : Root F) (hspan : R.k≤R.h+8) :
    (∀ v, (impPredV23 F v).card≤1) ∧
    (∀ p, Active F p→(impSuccV23 F p).card≤1) ∧
    (∀ p v w, Active F p→ProperImpliesV23 F p v→ProperImpliesV23 F v w→False) := by
  exact ⟨root_pred_card_v23 R hspan,
    fun p hp=>root_succ_card_v23 (root_no_shared_source_v24 R hspan) hp,
    fun p v w hp h1 h2=>root_no_imp_path_v23 R hspan hp h1 h2⟩

/-- Actual missing pairs are disjoint without a remaining shared-source
premise (conditional only on the root and the span hypothesis). -/
theorem root_missing_pairs_disjoint_v24 {F : Family α} (R : Root F)
    (hspan : R.k≤R.h+8) {v w : α} (hv : v∈activeGround F) (hw : w∈activeGround F)
    (hn : v≠w) (h2v : (missingV23 F v).card=2) (h2w : (missingV23 F w).card=2) :
    Disjoint (missingV23 F v) (missingV23 F w) :=
  root_missing_pairs_disjoint_v23 R hspan (root_no_shared_source_v24 R hspan) hv hw hn h2v h2w

#print axioms source_six_packet_v24
#print axioms root_two_target_six_impossible_v24
#print axioms root_matching_v24
end Frankl78

namespace Frankl78
set_option maxHeartbeats 2000000
open scoped Classical
variable {α : Type*} [DecidableEq α]

/-- The actual j≤1 branch lies in the span-eight matching domain. -/
theorem root_crown_span_v24 {F : Family α} (R : Root F)
    (hn : 13≤(activeGround F).card) (hj : R.j≤1) (hl : 2*R.d+8≤R.h) :
    R.k≤R.h+8 := by
  have he := root_n_identity R
  have hk := R.kBound
  omega

/-- A lower half point with a minimal selected threshold has at least d
upper occurrences and cannot be the source of any proper implication. -/
theorem root_crown_anchor_v24 {F : Family α} (R : Root F)
    (hspan : R.k≤R.h+8) :
    ∃ y∈rootVarying F R.z, (lower F R.z).card≤2*freq (lower F R.z) y ∧
      R.d≤freq (upper F R.z) y ∧ (impSuccV23 F y).card=0 := by
  classical
  let V := rootVarying F R.z
  obtain ⟨b,hb,hhalf⟩ := root_lower_half R
  obtain ⟨U⟩ := root_upper_data R
  obtain ⟨y,hy,hsub,hmin⟩ := exists_minimal_threshold_below V U.Q hb
  have hlo := threshold_frequency (cut_absorbs R.minimal.1.1 R.z)
    (U.threshold b hb) (U.threshold y hy) hsub
  have hhi := minimal_threshold_frequency_lower (K:=(∅ : Family α)) hy
    (by simp) U.threshold U.inj hmin U.topMem U.topFull (by simp) (by simp)
  have hhi' : R.d≤freq (upper F R.z) y := by
    simpa [Root.d,V,freq,column] using hhi
  have hya : Active F y := mem_activeGround.mp
    (Finset.mem_erase.mp (Finset.mem_sdiff.mp hy).1).2
  have hyz : y≠R.z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hy).1).1
  have he : impSuccV23 F y=∅ := by
    ext v
    constructor
    · intro hv
      exfalso
      obtain ⟨hvA,himp⟩ := mem_impSucc_v23.mp hv
      by_cases hvz : v=R.z
      · subst v
        have hg := root_imp_gap_v23 R hya himp
        have hl := R.zLeast y hya
        omega
      · by_cases hvJ : v∈rootCommon F R.z
        · have hzv : ProperImpliesV23 F R.z v :=
            (mem_impSucc_v23.mp ((source_common_eq_v23 R.zActive).symm ▸ hvJ)).2
          exact root_no_shared_sink_v23 R hspan hyz hya R.zActive himp hzv
        · have hvV : v∈V := Finset.mem_sdiff.mpr
            ⟨Finset.mem_erase.mpr ⟨hvz,hvA⟩,hvJ⟩
          have hvabs : y∉U.Q v := by
            intro hym
            obtain ⟨B,hB,hBQ⟩ := Finset.mem_image.mp (U.threshold v hvV).1
            obtain ⟨hBF,hBz⟩ := Finset.mem_filter.mp hB
            have hyB : y∈B := Finset.mem_of_mem_erase (hBQ.symm ▸ hym)
            have hvB := himp.2 B hBF hyB
            exact (U.threshold v hvV).2.1 (hBQ ▸ Finset.mem_erase.mpr ⟨hvz,hvB⟩)
          have hcont := (U.threshold y hy).2.2 (U.Q v) (U.threshold v hvV).1 hvabs
          have hEq := U.inj hvV hy (hmin v hvV hcont)
          exact himp.1 hEq.symm
    · intro hv; simp at hv
  refine ⟨y,hy,by omega,hhi',?_⟩
  simp [he]

/-- The chosen anchor has the original lower-half and full-frequency bounds
needed by the scalar case list; no crown-specific search is used. -/
theorem root_crown_anchor_bounds_v24 {F : Family α} (R : Root F)
    (hn : 13≤(activeGround F).card) (hj : R.j≤1) (hl : 2*R.d+8≤R.h) :
    ∃ y∈rootVarying F R.z, (impSuccV23 F y).card=0 ∧
      R.h≤freq F y ∧ freq F y≤R.k ∧
      (lower F R.z).card≤2*freq (lower F R.z) y ∧
      R.d≤freq (upper F R.z) y := by
  obtain ⟨y,hy,hlo,hhi,hsucc⟩ := root_crown_anchor_v24 R (root_crown_span_v24 R hn hj hl)
  have hya : Active F y := mem_activeGround.mp
    (Finset.mem_erase.mp (Finset.mem_sdiff.mp hy).1).2
  have hm := R.zLeast y hya
  have hh : R.h=freq F R.z := upper_card F R.z
  exact ⟨y,hy,hsucc,by omega,root_cap R y,hlo,hhi⟩

#print axioms root_crown_anchor_bounds_v24
end Frankl78

namespace Frankl78
set_option maxHeartbeats 2000000
open scoped Classical
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

/-- The actual rank-two missing masks, not a guessed matching geometry. -/
noncomputable def crownPairsActualV24 (F : Family α) : Family α := by
  classical
  exact ((activeGround F).filter (fun v=>(missingV23 F v).card=2)).image (missingV23 F)

theorem root_crown_pairs_actual_v24 {F : Family α} (R : Root F)
    (hspan : R.k≤R.h+8) : CrownPairsV22 (activeGround F) (crownPairsActualV24 F) := by
  classical
  constructor
  · intro A hA
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨hvG,hv2⟩ := Finset.mem_filter.mp hv
    exact ⟨missing_subset_ground_v23 hvG,hv2⟩
  · intro A hA B hB hn
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨hvG,hv2⟩ := Finset.mem_filter.mp hv
    obtain ⟨hwG,hw2⟩ := Finset.mem_filter.mp hw
    exact root_missing_pairs_disjoint_v24 R hspan hvG hwG
      (fun he=>hn (congrArg (missingV23 F) he)) hv2 hw2

theorem root_crown_link_bound_v24 {F : Family α} (R : Root F) (hspan : R.k≤R.h+8) :
    2*(crownPairsActualV24 F).card≤(activeGround F).card := by
  classical
  let J := crownPairsActualV24 F
  have hJ := root_crown_pairs_actual_v24 R hspan
  have hu : J.biUnion id⊆activeGround F := by
    intro x hx
    obtain ⟨B,hB,hxB⟩ := Finset.mem_biUnion.mp hx
    exact (hJ.1 B hB).1 hxB
  have hs := crown_disjoint_blocks_v22 J id (fun A hA B hB hn=>hJ.2 A hA B hB hn)
  have he : (∑ A∈J,A.card)=2*J.card := by
    calc
      _ = ∑ _A∈J,(2:ℕ) := Finset.sum_congr rfl (fun A hA=>(hJ.1 A hA).2)
      _ = _ := by simp [Nat.mul_comm]
  change (J.biUnion id).card=∑ A∈J,A.card at hs
  rw [he] at hs
  have hc := Finset.card_le_card hu
  rw [hs] at hc
  exact hc

#print axioms root_crown_pairs_actual_v24
#print axioms root_crown_link_bound_v24
end Frankl78
