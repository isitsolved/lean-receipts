import Frankl78.TwelveBothNumericV53
import Frankl78.TwelveBothTangentV53
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2200000

theorem root_twelve_trim_v53 (R : Root F) (hn : (activeGround F).card=12)
    (hk : R.k=37 ∨ R.k=38) (hh : R.h+9≤R.k) (hj : R.j=1)
    (hsucc : ∀ p, Active F p → (impSuccV23 F p).card≤1) : False := by
  let B := twelveTrimCrownV53 F
  let G := (F.erase ∅) \ B
  let L := twelveShortRowsV53 F
  have h9 : ∀ A∈B,10≤A.card := fun _ h=>(Finset.mem_filter.mp h).2
  have hsub : B⊆actualCrownV23 F := Finset.filter_subset _ _
  have hb : B⊆F.erase ∅ := by
    intro A hA
    refine Finset.mem_erase.mpr ⟨?_,root_actual_crown_subset_v23 R (hsub hA)⟩
    exact Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by have := h9 A hA; omega))
  have hcard : L.card+B.card=13 :=
    (Finset.card_sdiff_add_card_eq_card hsub).trans ((root_actual_crown_card_v23 R).trans (by omega))
  have hr : crownRankSum (actualCrownV23 F)≤9*L.card+crownRankSum B := by
    have he : (∑ A∈L,A.card)+crownRankSum B=crownRankSum (actualCrownV23 F) :=
      Finset.sum_sdiff (f:=Finset.card) hsub
    have h : (∑ A∈L,A.card) ≤ ∑ _A∈L,(9:ℕ) := by
      apply Finset.sum_le_sum
      intro A ha
      obtain ⟨hm,hb'⟩ := Finset.mem_sdiff.mp ha
      by_contra! h
      exact hb' (Finset.mem_filter.mpr ⟨hm,h⟩)
    rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
    omega
  obtain ⟨hs,he,hle,ht⟩ := cut_triple_v49 R B hb
  have hz : (∑ A∈B,highFeeV49 A)=0 := by
    apply Finset.sum_eq_zero
    intro A ha
    have := h9 A ha
    unfold highFeeV49
    split <;> omega
  rw [hz,add_zero] at ht
  obtain ⟨h1,h2⟩ := twelve_sink_loss_v53 R hn (by omega) hh hj hsucc
  have h3 := twelveTrim_shortfall_v53 R hn
  let C := crownTriplesV22 G
  have hC : C⊆crownTriplesV22 F := by
    intro T ht'
    obtain ⟨hm,hc⟩ := Finset.mem_filter.mp ht'
    exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1).2,hc⟩
  change 2*L.card+(twelveTenRowsV53 F).card+crownRankSum (actualCrownV23 F)≤144 at h3

  let W := G.filter (fun A=>A.card=4)
  have hw : ∀ T∈W,T∈F ∧ T.card=4 := by
    intro T ht'
    obtain ⟨hm,hc⟩ := Finset.mem_filter.mp ht'
    exact ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1).2,hc⟩
  have hsum : (∑ A∈G,(A.card-5))=(∑ A∈G,(A.card-4))-(G.filter (fun A=>5≤A.card)).card := by
    have h : (∑ A∈G,((A.card-5)+(if 5≤A.card then 1 else 0)))=(∑ A∈G,(A.card-4)) := by
      apply Finset.sum_congr rfl
      intro A _
      split_ifs <;> omega
    rw [Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id] at h
    omega
  let D := ∑ A∈G,(A.card-5)
  let N := (G.filter (fun A=>5≤A.card)).card
  let E := ∑ A∈G,(A.card-4)
  let P := (twelveTenRowsV53 F).card
  have hs' : C.card+W.card+N+13=2*R.k+L.card := by
    dsimp only [C,W,N,G]
    omega
  have he' : E+4*P+3*L.card+max 4 (7*L.card)+92≤C.card+4*R.k := by
    change 5*144+max 4 (7*L.card)+crownRankSum F≤12*R.k+5*crownRankSum (actualCrownV23 F) at h1
    dsimp only [E,P,C,G]
    omega
  have hN : N≤E := hle
  have hd : D=E-N := hsum
  have hP : P+2*L.card≤12 := by
    have hsrc : crownSourcesV25 F ⊆ activeGround F := fun _ h=>(mem_crown_source_v25.mp h).1
    have ht' := (Finset.card_le_card hsrc).trans hn.le
    have := trim12_source_count_v53 R hn hj hsucc
    unfold P L; omega
  have ha : C.card≤24 := by
    have ht' : C.card^2≤C.card+2*W.card+10*N := ht
    have := integer_tangent_v49 C.card 20
    omega
  exact trim12_both_numeric_v53 C.card W.card P L.card D
    (by omega) (by omega) (by omega) ha (by omega) (by omega) (by omega)
    (fun i=>trim12_both_three_v53 R hn hk hC i)
    (fun i=>trim12_both_quad_v53 R hn hk hj hsucc hw i)
#print axioms root_twelve_trim_v53
end Frankl78
