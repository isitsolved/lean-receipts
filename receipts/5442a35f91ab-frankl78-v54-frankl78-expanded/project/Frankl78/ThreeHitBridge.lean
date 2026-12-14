import Frankl78.LargeDimension

/-! V19: close the crownish-anchor part of the three-hit support
argument on physical rows. The noncrown subcase is proved in ThreeHitMain. No computed verdict is imported. -/
namespace Frankl78
open scoped Classical
set_option maxHeartbeats 1800000
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

def traceRankV48 (J B : Finset α) : ℕ := (J.filter (fun i => i ∈ B)).card

theorem incidence_sum_v48 (U : Family α) (J : Finset α) :
    (∑ B ∈ U, traceRankV48 J B) = ∑ i ∈ J, freq U i := by
  classical
  calc
    _ = ∑ B ∈ U, ∑ i ∈ J, (if i∈B then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro B hB
      rw [Finset.sum_boole, Nat.cast_id]
      rfl
    _ = ∑ i ∈ J, ∑ B ∈ U, (if i∈B then 1 else 0 : ℕ) := by rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_boole, Nat.cast_id]
      rfl

theorem rank_complement_v48 (J B : Finset α) :
    (J\B).card+traceRankV48 J B=J.card := by
  have h := Finset.card_filter_add_card_filter_not (s:=J) (fun i=>i∈B)
  have he : J.filter (fun i=>i∉B)=J\B := by ext i; simp
  rw [he] at h
  unfold traceRankV48
  omega

/-- Erase a physical crownish row and restrict to its present columns.
A join previously represented only by that row is now full. -/
theorem crown_join_erase_anchor_v19 {K : Family α} {W C : Finset α}
    (hj : CrownJoinV13 K W) : CrownJoinV13 (K.erase C) (W∩C) := by
  classical
  have h := crown_join_restrict_v14 (show W∩C⊆W from Finset.inter_subset_left) hj
  intro T hT U hU
  rcases h T (Finset.mem_erase.mp hT).2 U (Finset.mem_erase.mp hU).2 with hm|⟨B,hB,he⟩
  · exact Or.inl hm
  · by_cases hb : B=C
    · left
      have hs : W∩C⊆T∪U := by
        intro b hb'
        have ht : b∈B∩(W∩C) := Finset.mem_inter.mpr ⟨by simpa [hb] using (Finset.mem_inter.mp hb').2,hb'⟩
        rw [he] at ht
        exact (Finset.mem_inter.mp ht).1
      have h0 : (W∩C)\(T∪U)=∅ := Finset.sdiff_eq_empty_iff_subset.mpr hs
      simp [h0]
    · exact Or.inr ⟨B,Finset.mem_erase.mpr ⟨hb,hB⟩,he⟩

/-- The three-hit support bound when some physical row omits at most one
retained coordinate. Does not assume distinct projected rows or columns. -/
theorem three_hit_crownish_v19 {K : Family α} {W C : Finset α}
    (hC : C∈K) (hcap : ∀ b∈W, freq K b≤3) (hj : CrownJoinV13 K W)
    (hc : (W\C).card≤1) : (coveredRows K W).card≤9 := by
  classical
  by_contra hn
  have hbad : 10≤(coveredRows K W).card := by omega
  have hinc := covered_le_incidence_v14 K W
  have hsum : (∑ b∈W, freq K b)≤3*W.card := by
    calc
      _ ≤ ∑ _b∈W, (3:ℕ) := Finset.sum_le_sum hcap
      _ = _ := by simp [Nat.mul_comm]
  have hw : 4≤W.card := by omega
  let I := W∩C
  let G := K.erase C
  let A := coveredRows G I
  have hIcap : ∀ b∈I, freq G b≤2 := by
    intro b hb
    have ht := Finset.mem_inter.mp hb
    have he := freq_erase_of_hit hC ht.2
    have h := hcap b ht.1
    change freq G b+1=freq K b at he
    omega
  have hA : A.card≤6 := two_hit_crown_support_v13 hIcap (crown_join_erase_anchor_v19 hj)
  by_cases hm : (W\C).Nonempty
  · obtain ⟨b,hb⟩ := hm
    have hbW := (Finset.mem_sdiff.mp hb).1
    have hbC := (Finset.mem_sdiff.mp hb).2
    have hs : ({b}:Finset α)⊆W\C := by simpa using hb
    have he : ({b}:Finset α)=W\C := Finset.eq_of_subset_of_card_le hs (by simpa using hc)
    let B := column G b
    have hB : B.card≤3 := by
      exact le_trans (freq_mono (Finset.erase_subset C K) b) (hcap b hbW)
    have hcov : coveredRows K W⊆insert C (A∪B) := by
      intro T hT
      obtain ⟨hTK,v,hv,hvT⟩ : T∈K ∧ ∃ v∈W, v∈T := by simpa [coveredRows] using hT
      by_cases hTC : T=C
      · exact Finset.mem_insert.mpr (Or.inl hTC)
      · have hTG : T∈G := Finset.mem_erase.mpr ⟨hTC,hTK⟩
        apply Finset.mem_insert.mpr; right
        by_cases hvC : v∈C
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hTG,v,Finset.mem_inter.mpr ⟨hv,hvC⟩,hvT⟩))
        · have hvb : v∈({b}:Finset α) := by rw [he]; exact Finset.mem_sdiff.mpr ⟨hv,hvC⟩
          have eq := Finset.mem_singleton.mp hvb
          exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hTG,eq ▸ hvT⟩))
    have hcount := Finset.card_le_card hcov
    have hinsert := Finset.card_insert_le C (A∪B)
    have hunion := Finset.card_union_add_card_inter A B
    have hAc : A.card=6 := by omega
    have hBc : B.card=3 := by omega
    have hAB : A∩B=∅ := Finset.card_eq_zero.mp (by omega)
    have hdis : ∀ T∈A, T∉B := by
      intro T hT hTB
      have ht : T∈A∩B := Finset.mem_inter.mpr ⟨hT,hTB⟩
      rw [hAB] at ht; simp at ht
    obtain ⟨U,hU⟩ := Finset.card_pos.mp (show 0<B.card by omega)
    have hUG := (Finset.mem_filter.mp hU).1
    have hbU := (Finset.mem_filter.mp hU).2
    have hUzero : ∀ v∈I, v∉U := by
      intro v hv hvt
      exact hdis U (Finset.mem_filter.mpr ⟨hUG,v,hv,hvt⟩) hU
    have hlow : ∀ T∈A, I.card≤traceRankV48 I T+1 := by
      intro T hT
      obtain ⟨hTG,v,hv,hvT⟩ : T∈G ∧ ∃ v∈I, v∈T := by simpa [A,coveredRows] using hT
      have hmissing : (W\(T∪U)).card≤1 := by
        rcases hj T (Finset.mem_erase.mp hTG).2 U (Finset.mem_erase.mp hUG).2 with h|⟨D,hD,hproj⟩
        · exact h
        · have hbD : b∈D := by
            have h : b∈(T∪U)∩W := Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hbU),hbW⟩
            rw [←hproj] at h; exact (Finset.mem_inter.mp h).1
          have hvD : v∈D := by
            have h : v∈(T∪U)∩W := Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl hvT),(Finset.mem_inter.mp hv).1⟩
            rw [←hproj] at h; exact (Finset.mem_inter.mp h).1
          have hDG : D∈G := Finset.mem_erase.mpr ⟨fun eq=>hbC (eq ▸ hbD),hD⟩
          exact False.elim (hdis D (Finset.mem_filter.mpr ⟨hDG,v,hv,hvD⟩) (Finset.mem_filter.mpr ⟨hDG,hbD⟩))
      have hsub : I\T⊆W\(T∪U) := by
        intro v hv
        have ht := Finset.mem_sdiff.mp hv
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp ht.1).1,by
          intro hu; exact (Finset.mem_union.mp hu).elim ht.2 (hUzero v ht.1)⟩
      have hmiss := Finset.card_le_card hsub
      have hp := Finset.card_filter_add_card_filter_not (s:=I) (fun v=>v∈T)
      have hf : I.filter (fun v=>v∉T)=I\T := by ext v; simp
      rw [hf] at hp
      change traceRankV48 I T+(I\T).card=I.card at hp
      omega
    have hIcount : W.card=I.card+1 := by
      have hh := Finset.card_sdiff_add_card_eq_card (show I⊆W from Finset.inter_subset_left)
      have he' : W\I=W\C := by ext v; simp [I]
      rw [he',←he,Finset.card_singleton] at hh
      omega
    have hsumlo : 6*(I.card-1)≤∑ T∈A, traceRankV48 I T := by
      calc
        _ = ∑ _T∈A, (I.card-1) := by simp [hAc,Nat.mul_comm]
        _ ≤ _ := Finset.sum_le_sum (fun T hT=>by have h:=hlow T hT; omega)
    have hsumhi : (∑ T∈A, traceRankV48 I T)≤2*I.card := by
      rw [incidence_sum_v48]
      calc
        _ ≤ ∑ _v∈I, (2:ℕ) := Finset.sum_le_sum (fun v hv=>le_trans (freq_mono (fun T hT=>(Finset.mem_filter.mp hT).1 : A⊆G) v) (hIcap v hv))
        _ = _ := by simp [Nat.mul_comm]
    omega
  · have hzero : W\C=∅ := Finset.not_nonempty_iff_eq_empty.mp hm
    have hIW : I=W := by
      ext b
      constructor
      · exact fun h=>(Finset.mem_inter.mp h).1
      · intro hb
        apply Classical.byContradiction
        intro hni
        have hnC : b∉C := fun h=>hni (Finset.mem_inter.mpr ⟨hb,h⟩)
        have h : b∈W\C := Finset.mem_sdiff.mpr ⟨hb,hnC⟩
        rw [hzero] at h; simp at h
    have hcov : coveredRows K W⊆insert C A := by
      intro T hT
      obtain ⟨hTK,b,hb,hbT⟩ : T∈K ∧ ∃ b∈W, b∈T := by simpa [coveredRows] using hT
      by_cases he : T=C
      · exact Finset.mem_insert.mpr (Or.inl he)
      · apply Finset.mem_insert.mpr; right
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨he,hTK⟩,b,by simpa [hIW] using hb,hbT⟩
    have hcount := Finset.card_le_card hcov
    have hinsert := Finset.card_insert_le C A
    omega

/-- Only the no-crownish case with distinct physical columns and 4..10
coordinates remains to be connected to ThreeHitFinite. -/
def ThreeHitNoncrownV19 (α : Type*) [DecidableEq α] : Prop :=
  ∀ (K : Family α) (W : Finset α), 4≤W.card → W.card≤10 →
    (∀ b∈W, freq K b≤3) → CrownJoinV13 K W →
    (∀ b∈W, ∀ c∈W, column K b=column K c → b=c) →
    (∀ T∈K, 2≤(W\T).card) → (coveredRows K W).card≤9

/-- Reduce the general support theorem to the exact remaining finite
encoding obligation; the arbitrary-dimensional and crownish cases are
proved independently of the computed result. -/
theorem three_hit_support_from_noncrown_v19 (finite : ThreeHitNoncrownV19 α) : ThreeHitSupportV14 α := by
  classical
  intro K W hcap hj
  by_contra hn
  obtain ⟨I,hIW,hIc,hbad⟩ := witness_projection_v14 (show 10≤(coveredRows K W).card by omega)
  obtain ⟨J,hJI,hcols,hcover⟩ := dedup_columns_v14 K I
  have hJW : J⊆W := fun b hb=>hIW (hJI hb)
  have hJc := Finset.card_le_card hJI
  have hj' := crown_join_restrict_v14 hJW hj
  have hcap' : ∀ b∈J, freq K b≤3 := fun b hb=>hcap b (hJW hb)
  have hbad' : 10≤(coveredRows K J).card := by rw [hcover]; exact hbad
  have hinc := covered_le_incidence_v14 K J
  have hsum : (∑ b∈J, freq K b)≤3*J.card := by
    calc
      _ ≤ ∑ _b∈J, (3:ℕ) := Finset.sum_le_sum hcap'
      _ = _ := by simp [Nat.mul_comm]
  by_cases h : ∃ C∈K, (J\C).card≤1
  · obtain ⟨C,hC,hc⟩ := h
    have ht := three_hit_crownish_v19 hC hcap' hj' hc
    omega
  · have hnot : ∀ T∈K, 2≤(J\T).card := by
      intro T hT
      by_contra hn'; exact h ⟨T,hT,by omega⟩
    have ht := finite K J (by omega) (by omega) hcap' hj' hcols hnot
    omega

#print axioms three_hit_crownish_v19
#print axioms three_hit_support_from_noncrown_v19

end Frankl78
