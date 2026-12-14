import Frankl78.TenBudget77V54
import Frankl78.TenExterior77V54
import Frankl78.TenTangents77V54
import Frankl78.TenScalar77V54
import Frankl78.TenTwoFibresV54

/-! On the ten varying labels the empty trace is large. Count its triples
and four-sets separately. Their unions inside this trace cannot hit the
trimmed crown, so only the remaining rows pay the exterior charges. -/
namespace Frankl78
open D10V53
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 7000000

theorem root_ten_two_v54 (R : Root F) (hk : R.k=38) (hd : R.d=10)
    (hj : R.j=2) (hh : 28≤R.h ∧ R.h≤29)
    (hp2 : ∀ p,Active F p→(impSuccV23 F p).card≤2) : False := by
  let J := rootCommon F R.z
  let A := lower F R.z
  let V := rootVarying F R.z
  let Y := A.filter (fun T=>(T∩J).Nonempty)
  let Z := A \ Y
  let B := tenTrimCrownV53 F
  let G := F \ B
  let L := (tenShortRowsV53 F).card
  let r := (tenElevenRowsV53 F).card
  let c := 325-(29-R.h)-crownRankSum (actualResidualV25 F)
  let y := Z.card+29-R.h
  let e := ∑ T∈G \ Z,(T.card-5)
  let a := (crownTriplesV22 Z).card
  let b := (Z.filter (fun T=>T.card=4)).card
  have hV : V.card=10 := hd
  have hn : (activeGround F).card=13 := by have := root_n_identity R; omega
  obtain ⟨h34,hs,hcap,hsmall,h35⟩ := ten_two_sizes_v54 R hk hj hd hh (Y:=Y) (Z:=Z) rfl rfl
  have hg := root_g_ge_five R
  have hA : A.card+R.h=77 := by have h := root_lower_card R; unfold A; omega
  have hYA : Y⊆A := Finset.filter_subset _ _
  have hYA' : Z.card+Y.card=A.card := Finset.card_sdiff_add_card_eq_card hYA
  have h39 : Z.card≤39 := by omega
  have hyy : 35≤y ∧ y≤40 ∧ Z.card≤y ∧ Z.card≤39 ∧ (y≤39 → Z.card≤38) := by unfold y;omega
  have hZA : Z⊆A := Finset.sdiff_subset
  have hsub : Z⊆F := fun _ ha=>(Finset.mem_filter.mp (hZA ha)).1
  have h0 : ∅∈Z := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨R.emptyMember, by simp⟩,
    fun h=>by have := (Finset.mem_filter.mp h).2; simp at this⟩
  have hZV : ∀ T∈Z,T⊆V := by
    intro T ht x hx
    have h := (Finset.mem_filter.mp (hZA ht)).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
      ⟨fun he=>h (he ▸ hx),crown_member_ground (hsub ht) hx⟩,
      fun hj=>(Finset.mem_sdiff.mp ht).2 (Finset.mem_filter.mpr
        ⟨hZA ht,x,Finset.mem_inter.mpr ⟨hx,hj⟩⟩)⟩
  have hu : UC Z := by
    intro T ht X hx
    have ha := lower_UC R.minimal.1.1 R.z T (hZA ht) X (hZA hx)
    refine Finset.mem_sdiff.mpr ⟨ha,fun h=>?_⟩
    obtain ⟨i,hi⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨hi,hj⟩ := Finset.mem_inter.mp hi
    exact (Finset.mem_sdiff.mp (Finset.union_subset (hZV _ ht) (hZV _ hx) hi)).2 hj
  have hmin : ∀ T∈Z,T≠∅→3≤T.card := fun _ ht=>root_nonempty_rank_three R (hsub ht)
  obtain ⟨M,hm,_,hmax⟩ := exists_join_bound hu ∅ h0 Z (fun _ h=>h)
  have h6 := Rank50.tail_min_top R hsub hmin hmax (by omega)
  have hMV := hZV M hm
  have h10 : M.card≤10 := (Finset.card_le_card hMV).trans hV.le
  have hy := ten_two_fibres_v54 R hk hj hd hh (Y:=Y) (Z:=Z) rfl rfl hm hmax h6 h34 hs hcap hsmall
  have hz : (∑ T∈Y,(T∩M).card)+crownRankSum Z = ∑ T∈A,(T∩M).card := by
    have h : (∑ T∈Z,(T∩M).card)=crownRankSum Z := Finset.sum_congr rfl
      (fun T ht=>congrArg Finset.card (Finset.inter_eq_left.mpr (hmax _ ht)))
    rw [←h,Nat.add_comm]
    exact Finset.sum_sdiff hYA
  have hlow := ten_rank_cap_v53 R (by omega) hd (by omega) hZA hMV hZV hmin (by omega)
  change (∑ T∈A,(T∩M).card)+3*(R.h-11)≤
    M.card*(R.k-10)+(10-M.card)*(R.h-11)+8+(R.h+5-Z.card) at hlow
  have hcases : R.h=28 ∨ R.h=29 := by omega
  rw [hk] at hlow
  let p := 5*Z.card-(crownRankSum Z+5)
  have hp : crownRankSum Z+p+5=5*Z.card := by
    unfold p
    rcases hcases with h|h <;> rw [h] at hlow <;> omega
  have hp1 : 45+y≤p+7*M.card := by
    unfold y
    rcases hcases with h|h <;> rw [h] at hlow <;> omega
  obtain ⟨ha,ht,hb⟩ := finish_zero77 R hsub hu h0 hm hmax h6 h10 h39 hp (by omega)
  obtain ⟨C⟩ := root_upper_data R
  have hK := upper_unused77 R (by omega) hd hh C hZA hZV hmin h34
  have hU := actual_rank77 R hd hj hh C
  change crownRankSum A+(∑ x∈rootVarying F R.z,freq C.K x)+(3*R.h-67) ≤ crownRankSum (actualResidualV25 F) at hU
  have hL : crownRankSum Z+(∑ T∈Y,(T∩M).card)+Y.card+R.g≤crownRankSum A :=
    lower_rank R hj (Y:=Y) (Z:=Z) rfl rfl hMV
  have hd' : crownRankSum (actualResidualV25 F)+crownRankSum (actualCrownV23 F)=crownRankSum F :=
    Finset.sum_sdiff (root_actual_crown_subset_v23 R)
  obtain ⟨h1,h2,h3,h4⟩ := lost77 R hn hk hj hh hp2
  have hc : c+crownRankSum (actualResidualV25 F)+(29-R.h)=325 := by unfold c;omega
  have hc7 : 7≤c := by omega
  have hp3 : 3*M.card+c≤p+27 := by omega
  have hshort : 2*L+r+crownRankSum (actualCrownV23 F)≤169 := tenTrim_shortfall_v53 R hn
  have hcL : 14*L+7*r≤2*c := by omega
  have hL11 : 1≤L → 11≤c := by
    intro hl
    have := short_sources77 R hn hj hl
    omega
  have htraces := ten_two_traces_v54 R hk hj hd hh (Y:=Y) (Z:=Z) rfl rfl
  obtain ⟨hx,hx'⟩ := exterior77 R hk hj hh (Y:=Y) (Z:=Z) rfl rfl h34 hZV hcap hsmall
    hm hmax h0 hmin (by omega) htraces
  obtain ⟨hG,htr,he'⟩ := trim_excess77 R hk hn hsub
    (fun T ht=>(Finset.card_le_card (hmax T ht)).trans h10) hp hx hx'
  change e+crownRankSum (actualCrownV23 F)+325≤15+p+5*L+(36-Z.card)+crownRankSum F at he'
  have he : e+c≤15+p+5*L+(36-y) := by unfold y;omega
  have hf : ∀ x∈activeGround F,freq G x≤25+L := by
    intro x hx
    have h : freq G x+13≤R.k+L := tenTrim_freq_v53 R hn hx
    omega
  have hB : ∀ T∈B,11≤T.card := fun _ h=>(Finset.mem_filter.mp h).2
  have hr' : (B.filter (fun T=>T.card=11)).card≤r := by
    apply Finset.card_le_card
    intro T ht
    obtain ⟨hb,h11⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1,h11⟩
  obtain ⟨htri,hsharp,hquad⟩ := tangents77 R hn h10 hsub hmax hB hr'
    (fun _ ha _ hd hs=>tenTrim_upward_v53 R hn ha hd hs) hf hG htr
  have hpair := pair77 R hn h10 hsub hmax hB hr'
    (fun _ ha _ hd hs=>tenTrim_upward_v53 R hn ha hd hs) hf hG
  exact scalar77 M.card a b p L r e c y Z.card ⟨h6,h10⟩ ha hyy hp1 hp3 hc7 hcL he
    hL11 ht hb htri hsharp hpair hquad

#print axioms root_ten_two_v54
end Frankl78
