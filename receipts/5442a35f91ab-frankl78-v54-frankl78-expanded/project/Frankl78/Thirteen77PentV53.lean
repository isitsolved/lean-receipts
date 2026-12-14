import Frankl78.Thirteen77CostsV53
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2600000

theorem thirteen_pent_count_v53 (a b d S m Q P : ℕ) (hm : 3*m+62≤d+P+a+b)
    (hd : d+4*S≤15+2*a+b) (h1 : 1≤a → 7≤m+S)
    (hp : (S=0 ∧ a≤1 ∧ b≤12) ∨ (S=1 ∧ a=0 ∧ b≤14) ∨ (S=2 ∧ a=0 ∧ b≤15) ∨
      (a=0 ∧ ((S=3 ∧ b≤11) ∨ (S=4 ∧ b≤7))))
    (hq : ∀ i : ℕ, 2*(2*i+1)*4*b+(20*i-40)*S ≤ 5*a*b+2*13*(i*(i+1))+Q)
    (h6 : ∀ M : ℕ, 20≤M → 3*b+5≤3*M → 40+24*S≤2*M → Q+62*M≤M*(d+P+a+b)) :
    (a+b≤12 ∧ d≤27 ∧ 40≤P ∧ S=0) ∨ (a+b≤13 ∧ d≤29 ∧ 41≤P ∧ S=0) ∨
    (a+b≤14 ∧ d≤25 ∧ 39≤P ∧ S=1) ∨ (a+b≤15 ∧ d≤22 ∧ 39≤P ∧ S=2) ∨
    (a+b≤11 ∧ d≤14 ∧ 39≤P ∧ 3≤S) := by
  have q2 := hq 2
  have q3 := hq 3
  have q4 := hq 4
  have q5 := hq 5
  by_cases ha : a=0
  · subst a
    norm_num at q2 q3 q4 q5
    rcases hp with h|h|h|h
    · have := h6 20 (by omega) (by omega) (by omega)
      omega
    · have := h6 32 (by omega) (by omega) (by omega)
      omega
    · have := h6 44 (by omega) (by omega) (by omega)
      omega
    · have := h6 68 (by omega) (by omega) (by omega)
      omega
  omega

theorem thirteen_pent_close_v53 (R : Root F) (hn : (activeGround F).card=13)
    (hspan : R.k≤R.h+8) (hk : R.k=38) :
    let G := (F.erase ∅) \ actualCrownV23 F
    let L := (crownTriplesV22 G).card+(G.filter (fun A=>A.card=4)).card
    let d := ∑ A∈actualResidualV25 F,(A.card-5)
    let P := (G.filter (fun A=>A.card=5)).card
    let S := (crownPairsActualV24 F).card
    (L≤12 ∧ d≤27 ∧ 40≤P ∧ S=0) ∨ (L≤13 ∧ d≤29 ∧ 41≤P ∧ S=0) ∨
    (L≤14 ∧ d≤25 ∧ 39≤P ∧ S=1) ∨ (L≤15 ∧ d≤22 ∧ 39≤P ∧ S=2) ∨
    (L≤11 ∧ d≤14 ∧ 39≤P ∧ 3≤S) → False := by
  intro G L d P S hh
  let C := G.filter (fun A=>A.card=5)
  let H := actualResidualV25 F
  have hsub : pentSmallV51 H⊆crownTriplesV22 G ∪ G.filter (fun A=>A.card=4) := by
    intro A ha
    obtain ⟨hf,h3⟩ := Finset.mem_filter.mp ha
    obtain ⟨hm,hb⟩ := Finset.mem_sdiff.mp hf
    have hg : A∈G := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
      ⟨by intro he;rw [he,Finset.card_empty] at h3;omega,hm⟩,hb⟩
    rcases h3 with h|h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hg,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hg,h⟩)
  have hsmall : (pentSmallV51 H).card≤L :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hs : ∀ T∈C,T∈F ∧ T.card=5 := by
    intro T ht
    obtain ⟨hm,h5⟩ := Finset.mem_filter.mp ht
    exact ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1).2,h5⟩
  have hcard : H.card=63 := by
    have := actual_residual_card_v25 R
    have := R.size
    unfold H
    omega
  let W := ∑ A∈H,∑ T∈C,pentCutV51 (actualCrownV23 F) T A
  have hw : 9*H.card*P+2*(2*15+1)*5*P+(20*15-40)*S ≤
      (5*(5*(R.k-(activeGround F).card))+(4*(pentSmallV51 H).card+3))*P+
      2*(activeGround F).card*(15*(15+1))+W := source_pent_v53 R hspan (by omega) hs 15
  rw [hcard,hk,hn] at hw
  have hP : 39≤P := by omega
  by_cases h2 : S≤2
  · have hq : 3*W ≤ (4*P+10)*d := by
      unfold W d
      rw [Finset.mul_sum,Finset.mul_sum]
      have hS : 81+42*(crownPairsActualV24 F).card≤4*P+10 := by unfold S at h2;omega
      exact Finset.sum_le_sum fun A ha=>thirteen_pent_column_v53 R hn hspan hs
        (by omega) (show 4*C.card+5≤4*P+10 by change 4*P+5≤_;omega) hS A (Finset.mem_sdiff.mp ha).1
    rcases hh with h|h|h|h|h
    · have := Nat.mul_le_mul_right P (show 5*(5*(38-13))+(4*(pentSmallV51 H).card+3) ≤ 676 by omega)
      have := Nat.mul_le_mul_left (4*P+10) (show d≤27 by omega)
      omega
    · have := Nat.mul_le_mul_right P (show 5*(5*(38-13))+(4*(pentSmallV51 H).card+3) ≤ 680 by omega)
      have := Nat.mul_le_mul_left (4*P+10) (show d≤29 by omega)
      omega
    · have := Nat.mul_le_mul_right P (show 5*(5*(38-13))+(4*(pentSmallV51 H).card+3) ≤ 684 by omega)
      have := Nat.mul_le_mul_left (4*P+10) (show d≤25 by omega)
      omega
    · have := Nat.mul_le_mul_right P (show 5*(5*(38-13))+(4*(pentSmallV51 H).card+3) ≤ 688 by omega)
      have := Nat.mul_le_mul_left (4*P+10) (show d≤22 by omega)
      omega
    · omega
  have hq : 2*W ≤ (4*P+30)*d := by
    unfold W d
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun A ha=>sparse_pent_column_v51 R hn hspan hs
      (by change 33≤P;omega) A (Finset.mem_sdiff.mp ha).1
  have := Nat.mul_le_mul_right P (show 5*(5*(38-13))+(4*(pentSmallV51 H).card+3) ≤ 672 by omega)
  have := Nat.mul_le_mul_left (4*P+30) (show d≤14 by omega)
  omega

#print axioms thirteen_pent_close_v53
end Frankl78
