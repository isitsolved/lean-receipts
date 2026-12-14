import CubeEdges
import CubeMod

noncomputable section
open Polynomial Finset
namespace Trinomial.Cubic

set_option maxHeartbeats 1600000

lemma tri_middle (d i : ℕ) (hi : 1 < i) (hi' : i < 3*d+1) :
    (tri d 3).coeff i = 0 ∨ (tri d 3).coeff i = 3 := by
  rw [tri_coeff,if_neg hi'.ne,if_neg (by omega : i ≠ 1),if_neg (by omega : i ≠ 0)]
  split_ifs <;> omega

namespace Data
variable {d : ℕ} {A B : ℤ[X]} (h : Data d 3 A B)
include h

lemma tiny {j : ℕ} (hj : 0 < j) (hj' : j ≤ 3*d+1) :
    -4 ≤ (flip A B).coeff j ∧ (flip A B).coeff j ≤ 4 := by
  have hjm : j ∈ (range (3*d+2)).erase 0 := mem_erase.mpr ⟨hj.ne',mem_range.mpr (by omega)⟩
  have e := single_le_sum (f:= fun i => (flip A B).coeff i ^ 2)
    (fun i _ => sq_nonneg _) hjm
  rw [h.energy_pos] at e
  constructor <;> by_contra! hn
  · have : (flip A B).coeff j ≤ -5 := by omega
    nlinarith
  · have : 5 ≤ (flip A B).coeff j := by omega
    nlinarith

lemma mark (hn : diff A ≠ 0) :
    (flip A B).coeff 1 = 1 ∧ ∃ r, 1 < r ∧ r < 3*d+1 ∧ r%3 = 1 ∧ (flip A B).coeff r ≠ 0 ∧
    ∃ t, 0 < t ∧ t ≤ 3*d+1 ∧ t%3 ≠ 1 ∧ (flip A B).coeff t ≠ 0 := by
  obtain ⟨j,hj,hj',hc,hl⟩ := h.first hn
  have hd := h.hd
  have e := h.edges (i:=j) (by omega) hl
  have u := h.tiny hj (by omega)
  have v := tri_middle d (3*d+1-j) (by omega) (by omega)
  have f : 0 ≤ (tri d 3).coeff j ∧ (tri d 3).coeff j ≤ 3 := by
    rw [tri_coeff,if_neg (by omega : j ≠ 3*d+1),if_neg (by omega : j ≠ 2*d+1),if_neg hj.ne']
    split_ifs <;> omega
  have c : ¬ (3 : ℤ) ∣ (diff A).coeff j := by omega
  have hm : (3*d+1-j)%3 = 1 := by
    by_contra hh
    have := h.sparseFlip _ hh
    omega
  have h1 := (h.edges (i:=1) (by omega) (fun k hk => hl k (by omega))).1
  rw [hl 1 (by omega),mul_zero,sub_zero,tri_coeff,if_neg (by omega : 1 ≠ 3*d+1),
    if_neg (by omega : 1 ≠ 2*d+1),if_neg (by omega : 1 ≠ d+1)] at h1
  norm_num at h1
  refine ⟨h1,3*d+1-j,by omega,by omega,hm,by omega,?_⟩
  by_cases hg : (flip A B).coeff j = 0
  · have he : j = d+1 := by
      have fe := e.1
      rw [tri_coeff,if_neg (by omega : j ≠ 3*d+1),if_neg (by omega : j ≠ 2*d+1),if_neg hj.ne'] at fe
      split_ifs at fe <;> omega
    have eg := (h.edges (i:=d) (by omega) (fun k hk => hl k (by omega))).2
    rw [hl d (by omega),sub_zero,show 3*d+1-d=2*d+1 by omega] at eg
    refine ⟨2*d+1,by omega,by omega,by omega,?_⟩
    rw [eg,tri_coeff,if_neg (by omega : 2*d+1 ≠ 3*d+1),if_pos rfl,
      if_neg (by omega : 2*d+1 ≠ d+1),if_neg (by omega : 2*d+1 ≠ 1)]
    norm_num
  · exact ⟨j,hj,by omega,by omega,hg⟩
lemma stray_size {i : ℕ} (hi : 0 < i) (hi' : i ≤ 3*d+1)
    (hm : i%3 ≠ 1) (hg : (flip A B).coeff i ≠ 0) :
    (flip A B).coeff i = 3 ∨ (flip A B).coeff i = -3 := by
  have := h.tiny hi hi'
  have := h.sparseFlip i hm
  omega

omit h in
lemma sq_pos_int {z : ℤ} (hz : z ≠ 0) : 1 ≤ z^2 := by
  rcases lt_or_gt_of_ne hz with u|u
  · have : z ≤ -1 := by omega
    nlinarith
  · have : 1 ≤ z := by omega
    nlinarith

lemma unique_stray (hn : diff A ≠ 0) :
    ∃ t, 0 < t ∧ t ≤ 3*d+1 ∧ t%3 ≠ 1 ∧
      ((flip A B).coeff t = 3 ∨ (flip A B).coeff t = -3) ∧
      ∀ i, 0 < i → i ≤ 3*d+1 → i%3 ≠ 1 → i ≠ t → (flip A B).coeff i = 0 := by
  obtain ⟨h1,r,hr,hr',hrm,hrv,t,ht,ht',htm,htv⟩ := h.mark hn
  have hs := h.stray_size ht ht' htm htv
  refine ⟨t,ht,ht',htm,hs,?_⟩
  intro i hi hi' him hit
  by_contra hv
  have hu := h.stray_size hi hi' him hv
  let S : Finset ℕ := {1,r,3*d+1,t,i}
  have hsub : S ⊆ (range (3*d+2)).erase 0 := by
    intro k hk
    simp only [S,mem_insert,mem_singleton] at hk
    rw [mem_erase,mem_range]
    omega
  have le := sum_le_sum_of_subset_of_nonneg (f:=fun j => (flip A B).coeff j ^ 2) hsub
    (fun k _ _ => sq_nonneg _)
  rw [h.energy_pos] at le
  unfold S at le
  rw [sum_insert (by simp only [mem_insert,mem_singleton]; omega),
    sum_insert (by simp only [mem_insert,mem_singleton]; omega),
    sum_insert (by simp only [mem_insert,mem_singleton]; omega),
    sum_insert (by simp only [mem_singleton]; omega),sum_singleton,h1,h.coeff_top (by decide)] at le
  have e := sq_pos_int hrv
  rcases hs with a|a <;> rcases hu with b|b <;> rw [a,b] at le <;> linarith
#print axioms unique_stray


end Data
end Trinomial.Cubic
