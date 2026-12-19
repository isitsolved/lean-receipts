import Frankl78.SixtyTwoV50

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3000000

/-- (j,d,h,g,t) for the first unexcluded odd size. -/
def keys63V50 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1,9,26,5,0), (2,8,22,5,3), (2,8,22,6,2),
   (3,7,20,5,4), (3,7,20,6,3), (3,7,20,7,2),
   (3,7,21,5,3), (3,7,21,6,2), (3,7,22,5,2),
   (3,8,22,5,2), (4,6,18,5,5), (4,6,18,6,4)]

theorem keys63_count_v50 : keys63V50.length=12 ∧ keys63V50.Nodup := by decide +kernel

theorem key63_scalar_v50 (j d h g t : ℕ)
    (hd : 6≤d) (hn : 10≤d+j) (hj : 1≤j)
    (hh : 2*d+6≤h) (hh9 : 9≤d → 2*d+8≤h) (hg : 5≤g)
    (hs : h+j+g+t=32) (ht : 2≤j → 2≤t) (ht4 : 4≤j → 4≤t)
    (hm : 2≤j → h≤22)
    (hx : d=6 → 4≤j → j≤6 → g=5 → t≠4) :
    (j,d,h,g,t)∈keys63V50 := by
  by_cases h0_1 : j=1
  · have he : (j,d,h,g,t)=(1, 9, 26, 5, 0) := by simp only [Prod.mk.injEq]; omega
    rw [he]; decide
  by_cases h0_2 : j=2
  · by_cases h3_5 : g=5
    · have he : (j,d,h,g,t)=(2, 8, 22, 5, 3) := by simp only [Prod.mk.injEq]; omega
      rw [he]; decide
    have he : (j,d,h,g,t)=(2, 8, 22, 6, 2) := by simp only [Prod.mk.injEq]; omega
    rw [he]; decide
  by_cases h0_3 : j=3
  · by_cases h1_7 : d=7
    · by_cases h2_20 : h=20
      · by_cases h3_5 : g=5
        · have he : (j,d,h,g,t)=(3, 7, 20, 5, 4) := by simp only [Prod.mk.injEq]; omega
          rw [he]; decide
        by_cases h3_6 : g=6
        · have he : (j,d,h,g,t)=(3, 7, 20, 6, 3) := by simp only [Prod.mk.injEq]; omega
          rw [he]; decide
        have he : (j,d,h,g,t)=(3, 7, 20, 7, 2) := by simp only [Prod.mk.injEq]; omega
        rw [he]; decide
      by_cases h2_21 : h=21
      · by_cases h3_5 : g=5
        · have he : (j,d,h,g,t)=(3, 7, 21, 5, 3) := by simp only [Prod.mk.injEq]; omega
          rw [he]; decide
        have he : (j,d,h,g,t)=(3, 7, 21, 6, 2) := by simp only [Prod.mk.injEq]; omega
        rw [he]; decide
      have he : (j,d,h,g,t)=(3, 7, 22, 5, 2) := by simp only [Prod.mk.injEq]; omega
      rw [he]; decide
    have he : (j,d,h,g,t)=(3, 8, 22, 5, 2) := by simp only [Prod.mk.injEq]; omega
    rw [he]; decide
  by_cases h3_5 : g=5
  · have he : (j,d,h,g,t)=(4, 6, 18, 5, 5) := by simp only [Prod.mk.injEq]; omega
    rw [he]; decide
  have he : (j,d,h,g,t)=(4, 6, 18, 6, 4) := by simp only [Prod.mk.injEq]; omega
  rw [he]; decide
/-- The ordinary crown on 11 or 12 points is excluded for k=31.
All other solutions in dimension at least six map into the displayed list. -/
theorem frontier_of_dimension_v50 (R : Root F) (hk : R.k=31) (hd : 6≤R.d) :
    ((activeGround F).card=11 ∨ (activeGround F).card=12) ∧
    ∃ t, R.h+R.j+R.g+t=32 ∧ (R.j,R.d,R.h,R.g,t)∈keys63V50 := by
  have hn := root_n_identity R
  have hge := root_ge_ten_v49 R
  have ht10 := root_ten_32_v50 R
  have hn11 : 11≤(activeGround F).card := by omega
  have hh := root_near_saturation_v13 R (by omega)
  have h9 := root_nine_v49 R
  have hh' := root_h_bounds R
  by_cases hz : R.j=0
  · have := h9 (by omega)
    have hm := (ordinary_tight_v50 R (by omega)).2
    exact False.elim (root_twelve_joint_v50 R (by omega) (by omega) (by omega))
  obtain ⟨t,hs⟩ := root_common_slack R (by omega)
  have hg := root_g_ge_five R
  have ht (h : 2≤R.j) := root_slack_two R t h hs
  have ht4 (h : 4≤R.j) := root_slack_four_v16 R t h hs
  have hm (h : 2≤R.j) : R.h≤22 := by
    by_contra! h'
    have h1 := (root_matching_v24 R (by omega)).2.1 R.z R.zActive
    rw [source_common_eq_v23 R.zActive] at h1
    change R.j≤1 at h1
    omega
  have hx : R.d=6 → 4≤R.j → R.j≤6 → R.g=5 → t≠4 := by
    intro he hj hj' hg' ht'
    exact root_six_tight_v50 R he hj hj' hg' (by omega)
  have hhx : (R.j,R.d,R.h,R.g,t) ∈ keys63V50 :=
    key63_scalar_v50 _ _ _ _ _ hd (by omega) (by omega) hh h9 hg (by omega) ht ht4 hm hx
  refine ⟨?_,t,by omega,hhx⟩
  have hb : R.j+R.d ≤ 11 := by
    have hv : ∀ x∈keys63V50, x.1+x.2.1≤11 := by decide +kernel
    exact hv _ hhx
  omega
#print axioms keys63_count_v50
#print axioms frontier_of_dimension_v50
end Frankl78
