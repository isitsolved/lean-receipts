import Frankl78.FibreBounds
import Frankl78.PoolReserve
import Frankl78.FourTraceArithmetic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases


namespace Frankl78
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000
variable {α : Type*} [DecidableEq α]

abbrev Trace4 := Finset (Fin 4)

def trace4 (l : Fin 4 → α) (B : Finset α) : Trace4 :=
  Finset.univ.filter (fun i => l i ∈ B)

def traceFibre4 (A : Family α) (l : Fin 4 → α) (T : Trace4) : Family α :=
  A.filter (fun B => trace4 l B=T)

def traceCount4 (A : Family α) (l : Fin 4 → α) (T : Trace4) : ℕ :=
  (traceFibre4 A l T).card

theorem mem_trace4 {l : Fin 4→α} {B : Finset α} {i : Fin 4} :
    i∈trace4 l B ↔ l i∈B := by simp [trace4]

theorem trace4_insert {l : Fin 4→α} (hl : Function.Injective l) (i : Fin 4) (B : Finset α) :
    trace4 l (insert (l i) B)=insert i (trace4 l B) := by
  ext j
  simp [mem_trace4,Finset.mem_insert,hl.eq_iff]

theorem trace4_union (l : Fin 4→α) (B C : Finset α) :
    trace4 l (B∪C)=trace4 l B∪trace4 l C := by
  ext i
  simp [mem_trace4,Finset.mem_union]

theorem trace4_full_iff {I B : Finset α} {l : Fin 4→α}
    (hI : Finset.univ.image l=I) : trace4 l B=Finset.univ ↔ I⊆B := by
  constructor
  · intro h i hi
    rw [←hI] at hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    apply mem_trace4.mp
    rw [h]
    exact Finset.mem_univ j
  · intro h
    apply Finset.Subset.antisymm (Finset.subset_univ _)
    intro i _
    apply mem_trace4.mpr
    apply h
    rw [←hI]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem trace4_nonempty_iff {I B : Finset α} {l : Fin 4→α}
    (hI : Finset.univ.image l=I) : (trace4 l B).Nonempty ↔ (B∩I).Nonempty := by
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨l i,Finset.mem_inter.mpr ⟨mem_trace4.mp hi,?_⟩⟩
    rw [←hI]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  · rintro ⟨a,ha⟩
    have h := Finset.mem_inter.mp ha
    have h' : a∈Finset.univ.image l := hI.symm ▸ h.2
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h'
    exact ⟨i,mem_trace4.mpr h.1⟩

/-- A list of distinct trace fibres is disjoint even when several physical
rows have the same trace. -/
theorem trace_count_list_le_v16 (A : Family α) (l : Fin 4→α)
    (S : List Trace4) (hn : S.Nodup) (W : Family α)
    (hs : ∀ T∈S, traceFibre4 A l T⊆W) :
    (S.map (traceCount4 A l)).sum≤W.card := by
  classical
  induction S generalizing W with
  | nil => simp
  | cons T S ih =>
    have hn' := List.nodup_cons.mp hn
    let G := traceFibre4 A l T
    have hG : G⊆W := hs T (by simp)
    have hr : ∀ T'∈S, traceFibre4 A l T'⊆W\G := by
      intro T' hT' B hB
      refine Finset.mem_sdiff.mpr ⟨hs T' (by simp [hT']) hB,?_⟩
      intro hBG
      have he : T'=T := (Finset.mem_filter.mp hB).2.symm.trans (Finset.mem_filter.mp hBG).2
      exact hn'.1 (he ▸ hT')
    have hsum := ih hn'.2 (W\G) hr
    have hc := Finset.card_sdiff_add_card_eq_card hG
    change (traceCount4 A l T)+(S.map (traceCount4 A l)).sum≤W.card
    change G.card+_≤W.card
    omega

/-- Cover by a list of trace fibres with upper bounds. Repetition in the
list can only enlarge the upper bound. -/
theorem trace_cover_card_le_v16 (l : Fin 4→α) (S : List Trace4)
    (v : Trace4→ℕ) (W : Family α)
    (hc : ∀ B∈W, trace4 l B∈S)
    (hb : ∀ T∈S, traceCount4 W l T≤v T) : W.card≤(S.map v).sum := by
  classical
  induction S generalizing W with
  | nil =>
    have he : W=∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro B hB
      simpa using hc B hB
    simp [he]
  | cons T S ih =>
    let G := traceFibre4 W l T
    have hG : G⊆W := fun B hB=>(Finset.mem_filter.mp hB).1
    have hr : ∀ B∈W\G, trace4 l B∈S := by
      intro B hB
      have hh := Finset.mem_sdiff.mp hB
      rcases List.mem_cons.mp (hc B hh.1) with he|he
      · exact False.elim (hh.2 (Finset.mem_filter.mpr ⟨hh.1,he⟩))
      · exact he
    have hb' : ∀ T'∈S, traceCount4 (W\G) l T'≤v T' := by
      intro T' hT'
      apply le_trans _ (hb T' (by simp [hT']))
      apply Finset.card_le_card
      intro B hB
      have h := Finset.mem_filter.mp hB
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp h.1).1,h.2⟩
    have hsum := ih (W\G) hr hb'
    have hG' := hb T (by simp)
    have hcard := Finset.card_sdiff_add_card_eq_card hG
    change G.card≤v T at hG'
    change W.card≤v T+(S.map v).sum
    omega

/-- Under the antichain condition all selected thresholds have distinct
coatom traces on the four labels. -/
theorem threshold_coatom_trace4 {A : Family α} {I : Finset α}
    {Q : α→Finset α} {l : Fin 4→α} (hI : Finset.univ.image l=I)
    (hQ : ∀ i∈I, Threshold A i (Q i))
    (ha : ∀ i∈I, ∀ j∈I, Q i⊆Q j → i=j)
    (hl : Function.Injective l) (i : Fin 4) : trace4 l (Q (l i))=Finset.univ.erase i := by
  have hmem : ∀ j : Fin 4, l j∈I := fun j=>hI ▸ Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  ext j
  simp only [mem_trace4,Finset.mem_erase,Finset.mem_univ,and_true]
  constructor
  · intro h he
    subst j
    exact (hQ (l i) (hmem i)).2.1 h
  · intro hne
    by_contra hn
    have hs := (hQ (l j) (hmem j)).2.2 (Q (l i)) (hQ (l i) (hmem i)).1 hn
    exact hne (hl (ha (l i) (hmem i) (l j) (hmem j) hs)).symm

/-- The selected fibre is at most one row, and is empty unless a coatom. -/
theorem selected_trace4_bound {A : Family α} {I : Finset α}
    {Q : α→Finset α} {l : Fin 4→α} (hI : Finset.univ.image l=I)
    (hQ : ∀ i∈I, Threshold A i (Q i))
    (ha : ∀ i∈I, ∀ j∈I, Q i⊆Q j → i=j)
    (hl : Function.Injective l) (T : Trace4) :
    traceCount4 (selected I Q) l T≤if T.card=3 then 1 else 0 := by
  classical
  let W := traceFibre4 (selected I Q) l T
  have hdesc : ∀ B∈W, ∃ i : Fin 4, B=Q (l i) ∧ T=Finset.univ.erase i := by
    intro B hB
    have h := Finset.mem_filter.mp hB
    obtain ⟨q,hq,hqB⟩ := Finset.mem_image.mp h.1
    rw [←hI] at hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    refine ⟨i,hqB.symm,?_⟩
    rw [←h.2,←hqB]
    exact threshold_coatom_trace4 hI hQ ha hl i
  by_cases hn : W.Nonempty
  · obtain ⟨B,hB⟩ := hn
    obtain ⟨i,hi,hT⟩ := hdesc B hB
    have hs : W⊆{B} := by
      intro C hC
      obtain ⟨j,hj,hT'⟩ := hdesc C hC
      have he : i=j := by
        by_contra hne
        have hm : i∈(Finset.univ : Trace4).erase j := by simp [hne]
        rw [←hT',hT] at hm
        simp at hm
      subst j
      simp [hi,hj]
    have hcard := Finset.card_le_card hs
    have hTc : T.card=3 := by rw [hT,Finset.card_erase_of_mem (Finset.mem_univ i)]; decide
    change W.card≤if T.card=3 then 1 else 0
    simpa [hTc] using hcard
  · have he := Finset.not_nonempty_iff_eq_empty.mp hn
    change W.card≤if T.card=3 then 1 else 0
    simp [he]

/-- Every nonempty proper fibre is partitioned between selected and
unselected rows. -/
theorem proper_trace4_count_bound {A : Family α} {I : Finset α}
    {Q : α→Finset α} {l : Fin 4→α} (hI : Finset.univ.image l=I)
    (hQ : ∀ i∈I, Threshold A i (Q i))
    (ha : ∀ i∈I, ∀ j∈I, Q i⊆Q j → i=j)
    (hl : Function.Injective l) {T : Trace4} (hn : T.Nonempty) (hfull : T≠Finset.univ) :
    traceCount4 A l T ≤ traceCount4 (properUnselected A I Q) l T + (if T.card=3 then 1 else 0) := by
  classical
  let U := traceFibre4 (properUnselected A I Q) l T
  let V := traceFibre4 (selected I Q) l T
  have hs : traceFibre4 A l T⊆U∪V := by
    intro B hB
    have h := Finset.mem_filter.mp hB
    by_cases he : B∈selected I Q
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨he,h.2⟩))
    · have hp : B∈properUnselected A I Q := by
        refine Finset.mem_filter.mpr ⟨h.1,?_,?_,he⟩
        · exact (trace4_nonempty_iff hI).mp (h.2.symm ▸ hn)
        · intro hh
          exact hfull (h.2.symm.trans ((trace4_full_iff hI).mpr hh))
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hp,h.2⟩))
  have hc := Finset.card_le_card hs
  have hsum := Finset.card_union_add_card_inter U V
  have hv := selected_trace4_bound hI hQ ha hl T
  change (traceFibre4 A l T).card≤U.card+_
  change V.card≤_ at hv
  omega

/-- The exact count of all unselected physical sources in one direction. -/
theorem unselected_edge_four_v16 {A : Family α} {I : Finset α}
    {Q : α→Finset α} {l : Fin 4→α} (hI : Finset.univ.image l=I)
    (hQ : ∀ i∈I, Threshold A i (Q i))
    (ha : ∀ i∈I, ∀ j∈I, Q i⊆Q j → i=j)
    (hl : Function.Injective l) (i : Fin 4) (T : Trace4) (hit : i∉T) :
    traceCount4 (unselectedSources A I Q (l i)) l T ≤
    (if T=∅ then traceCount4 (properUnselected A I Q) l {i}
     else if insert i T=Finset.univ then traceCount4 (properUnselected A I Q) l T
     else min (traceCount4 (properUnselected A I Q) l T)
       (traceCount4 (properUnselected A I Q) l (insert i T)+(if (insert i T).card=3 then 1 else 0))) := by
  classical
  let W := traceFibre4 (unselectedSources A I Q (l i)) l T
  let U := properUnselected A I Q
  have hsource : T.Nonempty → W⊆traceFibre4 U l T := by
    intro hn B hB
    have h := Finset.mem_filter.mp hB
    have hS := Finset.mem_filter.mp h.1
    have hP := Finset.mem_filter.mp hS.1
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨hP.1,?_,?_,hS.2⟩,h.2⟩
    · exact (trace4_nonempty_iff hI).mp (h.2.symm ▸ hn)
    · intro hh
      have he : T=Finset.univ := h.2.symm.trans ((trace4_full_iff hI).mpr hh)
      exact hit (he.symm ▸ Finset.mem_univ i)
  have htarget : W.card≤traceCount4 A l (insert i T) := by
    apply Finset.card_le_card_of_injOn (fun B:Finset α=>insert (l i) B)
    · intro B hB
      have h := Finset.mem_filter.mp hB
      have hS := Finset.mem_filter.mp h.1
      have hP := Finset.mem_filter.mp hS.1
      exact Finset.mem_filter.mpr ⟨hP.2.2,by rw [trace4_insert hl,h.2]⟩
    · intro B hB C hC he
      have hnB := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1).2.1
      have hnC := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1).2.1
      simpa [hnB,hnC] using congrArg (fun D:Finset α=>D.erase (l i)) he
  by_cases he : T=∅
  · subst T
    have hn : ({i}:Trace4).Nonempty := by simp
    have hcard : ({i}:Trace4).card=1 := by simp
    have hproper : ({i}:Trace4)≠Finset.univ := by
      intro hh
      have := congrArg Finset.card hh
      simp at this
    have hh := proper_trace4_count_bound hI hQ ha hl hn hproper
    simp [hcard] at hh
    simp only [if_pos rfl]
    change W.card≤traceCount4 U l {i}
    simpa using le_trans htarget hh
  · have hn := Finset.nonempty_iff_ne_empty.mpr he
    have hs := Finset.card_le_card (hsource hn)
    simp only [if_neg he]
    by_cases hf : insert i T=Finset.univ
    · simpa [hf] using hs
    · have hn' : (insert i T).Nonempty := by simp
      have hh := proper_trace4_count_bound hI hQ ha hl hn' hf
      simp only [if_neg hf]
      exact le_min hs (le_trans htarget hh)

/-- The only closure needed by the arithmetic obstruction is singleton union. -/
theorem singleton_union_positive_v16 {A : Family α} {I : Finset α}
    {Q : α→Finset α} {l : Fin 4→α} (hI : Finset.univ.image l=I)
    (hQ : ∀ i∈I, Threshold A i (Q i))
    (ha : ∀ i∈I, ∀ j∈I, Q i⊆Q j → i=j)
    (hl : Function.Injective l) (hA : UC A) (i j : Fin 4) (hne : i≠j)
    (hi : 0<traceCount4 (properUnselected A I Q) l {i})
    (hj : 0<traceCount4 (properUnselected A I Q) l {j}) :
    0<traceCount4 (properUnselected A I Q) l {i,j} := by
  classical
  obtain ⟨B,hB⟩ := Finset.card_pos.mp hi
  obtain ⟨C,hC⟩ := Finset.card_pos.mp hj
  have hb := Finset.mem_filter.mp hB
  have hc := Finset.mem_filter.mp hC
  have hBC : B∪C∈traceFibre4 A l {i,j} := by
    apply Finset.mem_filter.mpr
    refine ⟨hA B (Finset.mem_filter.mp hb.1).1 C (Finset.mem_filter.mp hc.1).1,?_⟩
    rw [trace4_union,hb.2,hc.2]
    ext q
    simp [Finset.mem_union,Finset.mem_insert]
  have hpos : 0<traceCount4 A l {i,j} := Finset.card_pos.mpr ⟨B∪C,hBC⟩
  have hcard : ({i,j}:Trace4).card=2 := by simp [hne]
  have hn : ({i,j}:Trace4).Nonempty := by simp
  have hp : ({i,j}:Trace4)≠Finset.univ := by
    intro he
    have h := congrArg Finset.card he
    rw [hcard] at h
    simp at h
  have hh := proper_trace4_count_bound hI hQ ha hl hn hp
  simp [hcard] at hh
  omega

set_option maxHeartbeats 4000000 in
/-- Restrict the actual lower family to four labelled common coordinates,
with no merging of members. This supplies all hypotheses of the pure
arithmetic contradiction. -/
theorem four_trace_actual_obstruction_v16 {A : Family α} {I : Finset α}
    {Q : α→Finset α} {l : Fin 4→α} (hI : Finset.univ.image l=I)
    (hQ : ∀ i∈I, Threshold A i (Q i))
    (ha : ∀ i∈I, ∀ j∈I, Q i⊆Q j → i=j)
    (hl : Function.Injective l) (hA : UC A)
    (hbudget : ∀ i∈I, freq (properUnselected A I Q) i≤3)
    (hpair : ∀ i∈I, 5≤(physicalSources A i).card) : False := by
  classical
  let U := properUnselected A I Q
  let u := traceCount4 U l
  have hmem : ∀ i : Fin 4, l i∈I := by
    intro i
    rw [←hI]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  let B0 : List Trace4 := [{0}, {0,1}, {0,2}, {0,3}, {0,1,2}, {0,1,3}, {0,2,3}]
  have hb0 : (u {0}) + (u {0,1}) + (u {0,2}) + (u {0,3}) + (u {0,1,2}) + (u {0,1,3}) + (u {0,2,3}) ≤ 3 := by
    have hn : B0.Nodup := by decide
    have hin : ∀ T∈B0, (0:Fin 4)∈T := by decide
    have hs : ∀ T∈B0, traceFibre4 U l T⊆column U (l 0) := by
      intro T hT B hB
      have h := Finset.mem_filter.mp hB
      exact Finset.mem_filter.mpr ⟨h.1,mem_trace4.mp (h.2.symm ▸ hin T hT)⟩
    have h := trace_count_list_le_v16 U l B0 hn (column U (l 0)) hs
    have hcap := hbudget (l 0) (hmem 0)
    change (B0.map u).sum ≤ freq U (l 0) at h
    simp only [B0,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h
    dsimp only [U] at h; omega
  let B1 : List Trace4 := [{1}, {0,1}, {1,2}, {1,3}, {0,1,2}, {0,1,3}, {1,2,3}]
  have hb1 : (u {1}) + (u {0,1}) + (u {1,2}) + (u {1,3}) + (u {0,1,2}) + (u {0,1,3}) + (u {1,2,3}) ≤ 3 := by
    have hn : B1.Nodup := by decide
    have hin : ∀ T∈B1, (1:Fin 4)∈T := by decide
    have hs : ∀ T∈B1, traceFibre4 U l T⊆column U (l 1) := by
      intro T hT B hB
      have h := Finset.mem_filter.mp hB
      exact Finset.mem_filter.mpr ⟨h.1,mem_trace4.mp (h.2.symm ▸ hin T hT)⟩
    have h := trace_count_list_le_v16 U l B1 hn (column U (l 1)) hs
    have hcap := hbudget (l 1) (hmem 1)
    change (B1.map u).sum ≤ freq U (l 1) at h
    simp only [B1,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h
    dsimp only [U] at h; omega
  let B2 : List Trace4 := [{2}, {0,2}, {1,2}, {2,3}, {0,1,2}, {0,2,3}, {1,2,3}]
  have hb2 : (u {2}) + (u {0,2}) + (u {1,2}) + (u {2,3}) + (u {0,1,2}) + (u {0,2,3}) + (u {1,2,3}) ≤ 3 := by
    have hn : B2.Nodup := by decide
    have hin : ∀ T∈B2, (2:Fin 4)∈T := by decide
    have hs : ∀ T∈B2, traceFibre4 U l T⊆column U (l 2) := by
      intro T hT B hB
      have h := Finset.mem_filter.mp hB
      exact Finset.mem_filter.mpr ⟨h.1,mem_trace4.mp (h.2.symm ▸ hin T hT)⟩
    have h := trace_count_list_le_v16 U l B2 hn (column U (l 2)) hs
    have hcap := hbudget (l 2) (hmem 2)
    change (B2.map u).sum ≤ freq U (l 2) at h
    simp only [B2,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h
    dsimp only [U] at h; omega
  let B3 : List Trace4 := [{3}, {0,3}, {1,3}, {2,3}, {0,1,3}, {0,2,3}, {1,2,3}]
  have hb3 : (u {3}) + (u {0,3}) + (u {1,3}) + (u {2,3}) + (u {0,1,3}) + (u {0,2,3}) + (u {1,2,3}) ≤ 3 := by
    have hn : B3.Nodup := by decide
    have hin : ∀ T∈B3, (3:Fin 4)∈T := by decide
    have hs : ∀ T∈B3, traceFibre4 U l T⊆column U (l 3) := by
      intro T hT B hB
      have h := Finset.mem_filter.mp hB
      exact Finset.mem_filter.mpr ⟨h.1,mem_trace4.mp (h.2.symm ▸ hin T hT)⟩
    have h := trace_count_list_le_v16 U l B3 hn (column U (l 3)) hs
    have hcap := hbudget (l 3) (hmem 3)
    change (B3.map u).sum ≤ freq U (l 3) at h
    simp only [B3,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h
    dsimp only [U] at h; omega
  let W0 := unselectedSources A I Q (l 0)
  let L0 : List Trace4 := [∅, {1}, {2}, {3}, {1,2}, {1,3}, {2,3}, {1,2,3}]
  have hw0 : 4≤W0.card := four_unselected_sources hQ (hpair (l 0) (hmem 0))
  have hcomp0 : ∀ T : Trace4, (0:Fin 4)∉T → T∈L0 := by decide
  have hcover0 : ∀ B∈W0, trace4 l B∈L0 := by
    intro B hB
    apply hcomp0
    intro hi
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2.1 (mem_trace4.mp hi)
  have hsum0 := trace_cover_card_le_v16 l L0 (traceCount4 W0 l) W0 hcover0 (fun _ _=>le_rfl)
  simp only [L0,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hsum0
  have hEdge0_0 : traceCount4 W0 l ∅ ≤ (u {0}) := by
    have h := unselected_edge_four_v16 hI hQ ha hl (0:Fin 4) (∅:Trace4) (by decide)
    simp only [if_pos rfl] at h
    exact h
  have hEdge0_1 : traceCount4 W0 l {1} ≤ min (u {1}) (u {0,1}) := by
    have h := unselected_edge_four_v16 hI hQ ha hl (0:Fin 4) ({1}:Trace4) (by decide)
    have hn : ({1}:Trace4)≠∅ := by decide
    have ht : insert (0:Fin 4) ({1}:Trace4)={0,1} := by decide
    rw [ht] at h
    have hf : ({0,1}:Trace4)≠Finset.univ := by decide
    have hc : ({0,1}:Trace4).card≠3 := by decide
    simpa only [if_neg hn,if_neg hf,if_neg hc,add_zero] using h
  have hEdge0_2 : traceCount4 W0 l {2} ≤ min (u {2}) (u {0,2}) := by
    have h := unselected_edge_four_v16 hI hQ ha hl (0:Fin 4) ({2}:Trace4) (by decide)
    have hn : ({2}:Trace4)≠∅ := by decide
    have ht : insert (0:Fin 4) ({2}:Trace4)={0,2} := by decide
    rw [ht] at h
    have hf : ({0,2}:Trace4)≠Finset.univ := by decide
    have hc : ({0,2}:Trace4).card≠3 := by decide
    simpa only [if_neg hn,if_neg hf,if_neg hc,add_zero] using h
  have hEdge0_3 : traceCount4 W0 l {3} ≤ min (u {3}) (u {0,3}) := by
    have h := unselected_edge_four_v16 hI hQ ha hl (0:Fin 4) ({3}:Trace4) (by decide)
    have hn : ({3}:Trace4)≠∅ := by decide
    have ht : insert (0:Fin 4) ({3}:Trace4)={0,3} := by decide
    rw [ht] at h
    have hf : ({0,3}:Trace4)≠Finset.univ := by decide
    have hc : ({0,3}:Trace4).card≠3 := by decide
    simpa only [if_neg hn,if_neg hf,if_neg hc,add_zero] using h
  have hEdge0_4 : traceCount4 W0 l {1,2} ≤ min (u {1,2}) (1+(u {0,1,2})) := by
    have h := unselected_edge_four_v16 hI hQ ha hl (0:Fin 4) ({1,2}:Trace4) (by decide)
    have hn : ({1,2}:Trace4)≠∅ := by decide
    have ht : insert (0:Fin 4) ({1,2}:Trace4)={0,1,2} := by decide
    rw [ht] at h
    have hf : ({0,1,2}:Trace4)≠Finset.univ := by decide
    have hc : ({0,1,2}:Trace4).card=3 := by decide
    simpa only [if_neg hn,if_neg hf,if_pos hc,add_comm] using h
  have hEdge0_5 : traceCount4 W0 l {1,3} ≤ min (u {1,3}) (1+(u {0,1,3})) := by
    have h := unselected_edge_four_v16 hI hQ ha hl (0:Fin 4) ({1,3}:Trace4) (by decide)
    have hn : ({1,3}:Trace4)≠∅ := by decide
    have ht : insert (0:Fin 4) ({1,3}:Trace4)={0,1,3} := by decide
    rw [ht] at h
    have hf : ({0,1,3}:Trace4)≠Finset.univ := by decide
    have hc : ({0,1,3}:Trace4).card=3 := by decide
    simpa only [if_neg hn,if_neg hf,if_pos hc,add_comm] using h
  have hEdge0_6 : traceCount4 W0 l {2,3} ≤ min (u {2,3}) (1+(u {0,2,3})) := by
    have h := unselected_edge_four_v16 hI hQ ha hl (0:Fin 4) ({2,3}:Trace4) (by decide)
    have hn : ({2,3}:Trace4)≠∅ := by decide
    have ht : insert (0:Fin 4) ({2,3}:Trace4)={0,2,3} := by decide
    rw [ht] at h
    have hf : ({0,2,3}:Trace4)≠Finset.univ := by decide
    have hc : ({0,2,3}:Trace4).card=3 := by decide
    simpa only [if_neg hn,if_neg hf,if_pos hc,add_comm] using h
  have hEdge0_7 : traceCount4 W0 l {1,2,3} ≤ (u {1,2,3}) := by
    have h := unselected_edge_four_v16 hI hQ ha hl (0:Fin 4) ({1,2,3}:Trace4) (by decide)
    have hn : ({1,2,3}:Trace4)≠∅ := by decide
    have ht : insert (0:Fin 4) ({1,2,3}:Trace4)={0,1,2,3} := by decide
    rw [ht] at h
    have hf : ({0,1,2,3}:Trace4)=Finset.univ := by decide
    simpa only [if_neg hn,if_pos hf] using h
  have he0 : 4 ≤ (u {0}) + min (u {1}) (u {0,1}) + min (u {2}) (u {0,2}) + min (u {3}) (u {0,3}) + min (u {1,2}) (1+(u {0,1,2})) + min (u {1,3}) (1+(u {0,1,3})) + min (u {2,3}) (1+(u {0,2,3})) + (u {1,2,3}) := by omega
  let W1 := unselectedSources A I Q (l 1)
  let L1 : List Trace4 := [∅, {0}, {2}, {3}, {0,2}, {0,3}, {2,3}, {0,2,3}]
  have hw1 : 4≤W1.card := four_unselected_sources hQ (hpair (l 1) (hmem 1))
  have hcomp1 : ∀ T : Trace4, (1:Fin 4)∉T → T∈L1 := by decide
  have hcover1 : ∀ B∈W1, trace4 l B∈L1 := by
    intro B hB
    apply hcomp1
    intro hi
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2.1 (mem_trace4.mp hi)
  have hsum1 := trace_cover_card_le_v16 l L1 (traceCount4 W1 l) W1 hcover1 (fun _ _=>le_rfl)
  simp only [L1,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hsum1
  have hEdge1_0 : traceCount4 W1 l ∅ ≤ (u {1}) := by
    have h := unselected_edge_four_v16 hI hQ ha hl (1:Fin 4) (∅:Trace4) (by decide)
    simp only [if_pos rfl] at h
    exact h
  have hEdge1_1 : traceCount4 W1 l {0} ≤ min (u {0}) (u {0,1}) := by
    have h := unselected_edge_four_v16 hI hQ ha hl (1:Fin 4) ({0}:Trace4) (by decide)
    have hn : ({0}:Trace4)≠∅ := by decide
    have ht : insert (1:Fin 4) ({0}:Trace4)={0,1} := by decide
    rw [ht] at h
    have hf : ({0,1}:Trace4)≠Finset.univ := by decide
    have hc : ({0,1}:Trace4).card≠3 := by decide
    simpa only [if_neg hn,if_neg hf,if_neg hc,add_zero] using h
  have hEdge1_2 : traceCount4 W1 l {2} ≤ min (u {2}) (u {1,2}) := by
    have h := unselected_edge_four_v16 hI hQ ha hl (1:Fin 4) ({2}:Trace4) (by decide)
    have hn : ({2}:Trace4)≠∅ := by decide
    have ht : insert (1:Fin 4) ({2}:Trace4)={1,2} := by decide
    rw [ht] at h
    have hf : ({1,2}:Trace4)≠Finset.univ := by decide
    have hc : ({1,2}:Trace4).card≠3 := by decide
    simpa only [if_neg hn,if_neg hf,if_neg hc,add_zero] using h
  have hEdge1_3 : traceCount4 W1 l {3} ≤ min (u {3}) (u {1,3}) := by
    have h := unselected_edge_four_v16 hI hQ ha hl (1:Fin 4) ({3}:Trace4) (by decide)
    have hn : ({3}:Trace4)≠∅ := by decide
    have ht : insert (1:Fin 4) ({3}:Trace4)={1,3} := by decide
    rw [ht] at h
    have hf : ({1,3}:Trace4)≠Finset.univ := by decide
    have hc : ({1,3}:Trace4).card≠3 := by decide
    simpa only [if_neg hn,if_neg hf,if_neg hc,add_zero] using h
  have hEdge1_4 : traceCount4 W1 l {0,2} ≤ min (u {0,2}) (1+(u {0,1,2})) := by
    have h := unselected_edge_four_v16 hI hQ ha hl (1:Fin 4) ({0,2}:Trace4) (by decide)
    have hn : ({0,2}:Trace4)≠∅ := by decide
    have ht : insert (1:Fin 4) ({0,2}:Trace4)={0,1,2} := by decide
    rw [ht] at h
    have hf : ({0,1,2}:Trace4)≠Finset.univ := by decide
    have hc : ({0,1,2}:Trace4).card=3 := by decide
    simpa only [if_neg hn,if_neg hf,if_pos hc,add_comm] using h
  have hEdge1_5 : traceCount4 W1 l {0,3} ≤ min (u {0,3}) (1+(u {0,1,3})) := by
    have h := unselected_edge_four_v16 hI hQ ha hl (1:Fin 4) ({0,3}:Trace4) (by decide)
    have hn : ({0,3}:Trace4)≠∅ := by decide
    have ht : insert (1:Fin 4) ({0,3}:Trace4)={0,1,3} := by decide
    rw [ht] at h
    have hf : ({0,1,3}:Trace4)≠Finset.univ := by decide
    have hc : ({0,1,3}:Trace4).card=3 := by decide
    simpa only [if_neg hn,if_neg hf,if_pos hc,add_comm] using h
  have hEdge1_6 : traceCount4 W1 l {2,3} ≤ min (u {2,3}) (1+(u {1,2,3})) := by
    have h := unselected_edge_four_v16 hI hQ ha hl (1:Fin 4) ({2,3}:Trace4) (by decide)
    have hn : ({2,3}:Trace4)≠∅ := by decide
    have ht : insert (1:Fin 4) ({2,3}:Trace4)={1,2,3} := by decide
    rw [ht] at h
    have hf : ({1,2,3}:Trace4)≠Finset.univ := by decide
    have hc : ({1,2,3}:Trace4).card=3 := by decide
    simpa only [if_neg hn,if_neg hf,if_pos hc,add_comm] using h
  have hEdge1_7 : traceCount4 W1 l {0,2,3} ≤ (u {0,2,3}) := by
    have h := unselected_edge_four_v16 hI hQ ha hl (1:Fin 4) ({0,2,3}:Trace4) (by decide)
    have hn : ({0,2,3}:Trace4)≠∅ := by decide
    have ht : insert (1:Fin 4) ({0,2,3}:Trace4)={0,1,2,3} := by decide
    rw [ht] at h
    have hf : ({0,1,2,3}:Trace4)=Finset.univ := by decide
    simpa only [if_neg hn,if_pos hf] using h
  have he1 : 4 ≤ (u {1}) + min (u {0}) (u {0,1}) + min (u {2}) (u {1,2}) + min (u {3}) (u {1,3}) + min (u {0,2}) (1+(u {0,1,2})) + min (u {0,3}) (1+(u {0,1,3})) + min (u {2,3}) (1+(u {1,2,3})) + (u {0,2,3}) := by omega
  let W2 := unselectedSources A I Q (l 2)
  let L2 : List Trace4 := [∅, {0}, {1}, {3}, {0,1}, {0,3}, {1,3}, {0,1,3}]
  have hw2 : 4≤W2.card := four_unselected_sources hQ (hpair (l 2) (hmem 2))
  have hcomp2 : ∀ T : Trace4, (2:Fin 4)∉T → T∈L2 := by decide
  have hcover2 : ∀ B∈W2, trace4 l B∈L2 := by
    intro B hB
    apply hcomp2
    intro hi
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2.1 (mem_trace4.mp hi)
  have hsum2 := trace_cover_card_le_v16 l L2 (traceCount4 W2 l) W2 hcover2 (fun _ _=>le_rfl)
  simp only [L2,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hsum2
  have hEdge2_0 : traceCount4 W2 l ∅ ≤ (u {2}) := by
    have h := unselected_edge_four_v16 hI hQ ha hl (2:Fin 4) (∅:Trace4) (by decide)
    simp only [if_pos rfl] at h
    exact h
  have hEdge2_1 : traceCount4 W2 l {0} ≤ min (u {0}) (u {0,2}) := by
    have h := unselected_edge_four_v16 hI hQ ha hl (2:Fin 4) ({0}:Trace4) (by decide)
    have hn : ({0}:Trace4)≠∅ := by decide
    have ht : insert (2:Fin 4) ({0}:Trace4)={0,2} := by decide
    rw [ht] at h
    have hf : ({0,2}:Trace4)≠Finset.univ := by decide
    have hc : ({0,2}:Trace4).card≠3 := by decide
    simpa only [if_neg hn,if_neg hf,if_neg hc,add_zero] using h
  have hEdge2_2 : traceCount4 W2 l {1} ≤ min (u {1}) (u {1,2}) := by
    have h := unselected_edge_four_v16 hI hQ ha hl (2:Fin 4) ({1}:Trace4) (by decide)
    have hn : ({1}:Trace4)≠∅ := by decide
    have ht : insert (2:Fin 4) ({1}:Trace4)={1,2} := by decide
    rw [ht] at h
    have hf : ({1,2}:Trace4)≠Finset.univ := by decide
    have hc : ({1,2}:Trace4).card≠3 := by decide
    simpa only [if_neg hn,if_neg hf,if_neg hc,add_zero] using h
  have hEdge2_3 : traceCount4 W2 l {3} ≤ min (u {3}) (u {2,3}) := by
    have h := unselected_edge_four_v16 hI hQ ha hl (2:Fin 4) ({3}:Trace4) (by decide)
    have hn : ({3}:Trace4)≠∅ := by decide
    have ht : insert (2:Fin 4) ({3}:Trace4)={2,3} := by decide
    rw [ht] at h
    have hf : ({2,3}:Trace4)≠Finset.univ := by decide
    have hc : ({2,3}:Trace4).card≠3 := by decide
    simpa only [if_neg hn,if_neg hf,if_neg hc,add_zero] using h
  have hEdge2_4 : traceCount4 W2 l {0,1} ≤ min (u {0,1}) (1+(u {0,1,2})) := by
    have h := unselected_edge_four_v16 hI hQ ha hl (2:Fin 4) ({0,1}:Trace4) (by decide)
    have hn : ({0,1}:Trace4)≠∅ := by decide
    have ht : insert (2:Fin 4) ({0,1}:Trace4)={0,1,2} := by decide
    rw [ht] at h
    have hf : ({0,1,2}:Trace4)≠Finset.univ := by decide
    have hc : ({0,1,2}:Trace4).card=3 := by decide
    simpa only [if_neg hn,if_neg hf,if_pos hc,add_comm] using h
  have hEdge2_5 : traceCount4 W2 l {0,3} ≤ min (u {0,3}) (1+(u {0,2,3})) := by
    have h := unselected_edge_four_v16 hI hQ ha hl (2:Fin 4) ({0,3}:Trace4) (by decide)
    have hn : ({0,3}:Trace4)≠∅ := by decide
    have ht : insert (2:Fin 4) ({0,3}:Trace4)={0,2,3} := by decide
    rw [ht] at h
    have hf : ({0,2,3}:Trace4)≠Finset.univ := by decide
    have hc : ({0,2,3}:Trace4).card=3 := by decide
    simpa only [if_neg hn,if_neg hf,if_pos hc,add_comm] using h
  have hEdge2_6 : traceCount4 W2 l {1,3} ≤ min (u {1,3}) (1+(u {1,2,3})) := by
    have h := unselected_edge_four_v16 hI hQ ha hl (2:Fin 4) ({1,3}:Trace4) (by decide)
    have hn : ({1,3}:Trace4)≠∅ := by decide
    have ht : insert (2:Fin 4) ({1,3}:Trace4)={1,2,3} := by decide
    rw [ht] at h
    have hf : ({1,2,3}:Trace4)≠Finset.univ := by decide
    have hc : ({1,2,3}:Trace4).card=3 := by decide
    simpa only [if_neg hn,if_neg hf,if_pos hc,add_comm] using h
  have hEdge2_7 : traceCount4 W2 l {0,1,3} ≤ (u {0,1,3}) := by
    have h := unselected_edge_four_v16 hI hQ ha hl (2:Fin 4) ({0,1,3}:Trace4) (by decide)
    have hn : ({0,1,3}:Trace4)≠∅ := by decide
    have ht : insert (2:Fin 4) ({0,1,3}:Trace4)={0,1,2,3} := by decide
    rw [ht] at h
    have hf : ({0,1,2,3}:Trace4)=Finset.univ := by decide
    simpa only [if_neg hn,if_pos hf] using h
  have he2 : 4 ≤ (u {2}) + min (u {0}) (u {0,2}) + min (u {1}) (u {1,2}) + min (u {3}) (u {2,3}) + min (u {0,1}) (1+(u {0,1,2})) + min (u {0,3}) (1+(u {0,2,3})) + min (u {1,3}) (1+(u {1,2,3})) + (u {0,1,3}) := by omega
  let W3 := unselectedSources A I Q (l 3)
  let L3 : List Trace4 := [∅, {0}, {1}, {2}, {0,1}, {0,2}, {1,2}, {0,1,2}]
  have hw3 : 4≤W3.card := four_unselected_sources hQ (hpair (l 3) (hmem 3))
  have hcomp3 : ∀ T : Trace4, (3:Fin 4)∉T → T∈L3 := by decide
  have hcover3 : ∀ B∈W3, trace4 l B∈L3 := by
    intro B hB
    apply hcomp3
    intro hi
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2.1 (mem_trace4.mp hi)
  have hsum3 := trace_cover_card_le_v16 l L3 (traceCount4 W3 l) W3 hcover3 (fun _ _=>le_rfl)
  simp only [L3,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hsum3
  have hEdge3_0 : traceCount4 W3 l ∅ ≤ (u {3}) := by
    have h := unselected_edge_four_v16 hI hQ ha hl (3:Fin 4) (∅:Trace4) (by decide)
    simp only [if_pos rfl] at h
    exact h
  have hEdge3_1 : traceCount4 W3 l {0} ≤ min (u {0}) (u {0,3}) := by
    have h := unselected_edge_four_v16 hI hQ ha hl (3:Fin 4) ({0}:Trace4) (by decide)
    have hn : ({0}:Trace4)≠∅ := by decide
    have ht : insert (3:Fin 4) ({0}:Trace4)={0,3} := by decide
    rw [ht] at h
    have hf : ({0,3}:Trace4)≠Finset.univ := by decide
    have hc : ({0,3}:Trace4).card≠3 := by decide
    simpa only [if_neg hn,if_neg hf,if_neg hc,add_zero] using h
  have hEdge3_2 : traceCount4 W3 l {1} ≤ min (u {1}) (u {1,3}) := by
    have h := unselected_edge_four_v16 hI hQ ha hl (3:Fin 4) ({1}:Trace4) (by decide)
    have hn : ({1}:Trace4)≠∅ := by decide
    have ht : insert (3:Fin 4) ({1}:Trace4)={1,3} := by decide
    rw [ht] at h
    have hf : ({1,3}:Trace4)≠Finset.univ := by decide
    have hc : ({1,3}:Trace4).card≠3 := by decide
    simpa only [if_neg hn,if_neg hf,if_neg hc,add_zero] using h
  have hEdge3_3 : traceCount4 W3 l {2} ≤ min (u {2}) (u {2,3}) := by
    have h := unselected_edge_four_v16 hI hQ ha hl (3:Fin 4) ({2}:Trace4) (by decide)
    have hn : ({2}:Trace4)≠∅ := by decide
    have ht : insert (3:Fin 4) ({2}:Trace4)={2,3} := by decide
    rw [ht] at h
    have hf : ({2,3}:Trace4)≠Finset.univ := by decide
    have hc : ({2,3}:Trace4).card≠3 := by decide
    simpa only [if_neg hn,if_neg hf,if_neg hc,add_zero] using h
  have hEdge3_4 : traceCount4 W3 l {0,1} ≤ min (u {0,1}) (1+(u {0,1,3})) := by
    have h := unselected_edge_four_v16 hI hQ ha hl (3:Fin 4) ({0,1}:Trace4) (by decide)
    have hn : ({0,1}:Trace4)≠∅ := by decide
    have ht : insert (3:Fin 4) ({0,1}:Trace4)={0,1,3} := by decide
    rw [ht] at h
    have hf : ({0,1,3}:Trace4)≠Finset.univ := by decide
    have hc : ({0,1,3}:Trace4).card=3 := by decide
    simpa only [if_neg hn,if_neg hf,if_pos hc,add_comm] using h
  have hEdge3_5 : traceCount4 W3 l {0,2} ≤ min (u {0,2}) (1+(u {0,2,3})) := by
    have h := unselected_edge_four_v16 hI hQ ha hl (3:Fin 4) ({0,2}:Trace4) (by decide)
    have hn : ({0,2}:Trace4)≠∅ := by decide
    have ht : insert (3:Fin 4) ({0,2}:Trace4)={0,2,3} := by decide
    rw [ht] at h
    have hf : ({0,2,3}:Trace4)≠Finset.univ := by decide
    have hc : ({0,2,3}:Trace4).card=3 := by decide
    simpa only [if_neg hn,if_neg hf,if_pos hc,add_comm] using h
  have hEdge3_6 : traceCount4 W3 l {1,2} ≤ min (u {1,2}) (1+(u {1,2,3})) := by
    have h := unselected_edge_four_v16 hI hQ ha hl (3:Fin 4) ({1,2}:Trace4) (by decide)
    have hn : ({1,2}:Trace4)≠∅ := by decide
    have ht : insert (3:Fin 4) ({1,2}:Trace4)={1,2,3} := by decide
    rw [ht] at h
    have hf : ({1,2,3}:Trace4)≠Finset.univ := by decide
    have hc : ({1,2,3}:Trace4).card=3 := by decide
    simpa only [if_neg hn,if_neg hf,if_pos hc,add_comm] using h
  have hEdge3_7 : traceCount4 W3 l {0,1,2} ≤ (u {0,1,2}) := by
    have h := unselected_edge_four_v16 hI hQ ha hl (3:Fin 4) ({0,1,2}:Trace4) (by decide)
    have hn : ({0,1,2}:Trace4)≠∅ := by decide
    have ht : insert (3:Fin 4) ({0,1,2}:Trace4)={0,1,2,3} := by decide
    rw [ht] at h
    have hf : ({0,1,2,3}:Trace4)=Finset.univ := by decide
    simpa only [if_neg hn,if_pos hf] using h
  have he3 : 4 ≤ (u {3}) + min (u {0}) (u {0,3}) + min (u {1}) (u {1,3}) + min (u {2}) (u {2,3}) + min (u {0,1}) (1+(u {0,1,3})) + min (u {0,2}) (1+(u {0,2,3})) + min (u {1,2}) (1+(u {1,2,3})) + (u {0,1,2}) := by omega
  apply four_trace_arithmetic_v16 (u {0}) (u {1}) (u {2}) (u {3}) (u {0,1}) (u {0,2}) (u {0,3}) (u {1,2}) (u {1,3}) (u {2,3}) (u {0,1,2}) (u {0,1,3}) (u {0,2,3}) (u {1,2,3})
  · exact hb0
  · exact hb1
  · exact hb2
  · exact hb3
  · exact he0
  · exact he1
  · exact he2
  · exact he3
  · exact singleton_union_positive_v16 hI hQ ha hl hA (0:Fin 4) (1:Fin 4) (by decide)
  · exact singleton_union_positive_v16 hI hQ ha hl hA (0:Fin 4) (2:Fin 4) (by decide)
  · exact singleton_union_positive_v16 hI hQ ha hl hA (0:Fin 4) (3:Fin 4) (by decide)
  · exact singleton_union_positive_v16 hI hQ ha hl hA (1:Fin 4) (2:Fin 4) (by decide)
  · exact singleton_union_positive_v16 hI hQ ha hl hA (1:Fin 4) (3:Fin 4) (by decide)
  · exact singleton_union_positive_v16 hI hQ ha hl hA (2:Fin 4) (3:Fin 4) (by decide)

/-- Actual master-root slack-four gate, with no assumed finite-search result. -/
theorem root_slack_four_v16 {F : Family α} (R : Root F) (t : ℕ)
    (hj : 4≤R.j) (ht : ActualSlack R t) : 4≤t := by
  classical
  by_contra hn
  let J := rootCommon F R.z
  let A := lower F R.z
  obtain ⟨Q,hQ⟩ := exists_common_thresholds R.minimal.1.1 R.emptyMember R.z J
  have hc : ∀ q∈J, q≠R.z ∧ ∀ T∈upper F R.z, q∈T := by
    intro q hq
    exact ⟨(root_common_mem.mp hq).1,(root_common_mem.mp hq).2.2⟩
  have hpairs : ∀ q∈J, 5≤(physicalSources A q).card := by
    intro q hq
    exact common_five_sources R.minimal R.supportMinimal R.k R.size
      (root_common_mem.mp hq).2.1 (hc q hq).1 (hc q hq).2
  have hbudget : ∀ q∈J, freq (properUnselected A J Q) q≤t := by
    intro q hq
    have h := actual_common_trace_budget R.minimal.1 R.supportMinimal R.zActive R.k R.size J hc Q hQ hq
    change R.h+R.j+R.g+freq (properUnselected A J Q) q≤R.k+1 at h
    unfold ActualSlack at ht
    omega
  have ha : ∀ p∈J, ∀ q∈J, Q p⊆Q q → p=q := by
    intro p hp q hq hs
    by_contra hne
    have hC : ∀ r∈({q}:Finset α), r∈J ∧ r≠p ∧ Q p⊆Q r ∧ Q r⊆Q q := by
      intro r hr
      have he := Finset.mem_singleton.mp hr
      subst r
      exact ⟨hq,Ne.symm hne,hs,fun _ h=>h⟩
    have hchain : ∀ r∈({q}:Finset α), ∀ s∈({q}:Finset α), Q r⊆Q s ∨ Q s⊆Q r := by
      intro r hr s hs'
      have er := Finset.mem_singleton.mp hr
      have es := Finset.mem_singleton.mp hs'
      subst r; subst s
      exact Or.inl (fun _ h=>h)
    have h := common_chain_budget hQ hp hq hs ({q}:Finset α) hC hchain
      (fun r hr=>hpairs r (hC r hr).1)
    have hcap := hbudget p hp
    simp only [Finset.card_singleton,mul_one] at h
    dsimp only [A] at hcap; omega
  obtain ⟨I,hIJ,hIc⟩ := select_card_subset_v6 J 4 hj
  have hdown : ∀ i∈I, ∀ q∈J, Q q⊆Q i → q∈I := by
    intro i hi q hq hs
    have he := ha q hq i (hIJ hi) hs
    exact he.symm ▸ hi
  have hcard : Fintype.card ↥I=4 := by simpa using hIc
  let e : Fin 4 ≃ ↥I := (Fintype.equivFinOfCardEq hcard).symm
  let l : Fin 4→α := fun i => (e i).val
  have hl : Function.Injective l := by
    intro i j he
    exact e.injective (Subtype.ext he)
  have hI : Finset.univ.image l=I := by
    ext q
    constructor
    · intro hq
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
      exact (e i).property
    · intro hq
      obtain ⟨i,hi⟩ := e.surjective ⟨q,hq⟩
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg Subtype.val hi⟩
  apply four_trace_actual_obstruction_v16 hI (fun i hi=>hQ i (hIJ hi))
    (fun i hi q hq=>ha i (hIJ hi) q (hIJ hq)) hl (lower_UC R.minimal.1.1 R.z)
  · intro i hi
    have h := freq_mono (ideal_proper_sub hQ hIJ hdown) i
    have hb := hbudget i (hIJ hi)
    dsimp only [A] at hb; omega
  · exact fun i hi=>hpairs i (hIJ hi)

/-- The candidate master wrapper no longer assumes slackFour. The other
obligations are still explicit and must be proved. -/
theorem target78_from_v16_obligations
    (small : SmallGround12 α) (support : ThreeHitSupportV14 α)
    (geom : PoolExistenceV15 α)
    (slack5 : ∀ (F : Family α) (R : Root F) (t : ℕ),
      7≤R.j → ActualSlack R t → 5≤t)
    (terminals : MasterTerminalObligations α) : Target78 α := by
  exact target78_from_v15_obligations small support geom
    (fun F R t hj ht=>root_slack_four_v16 R t hj ht) slack5 terminals

#print axioms root_slack_four_v16
#print axioms target78_from_v16_obligations
end Frankl78
