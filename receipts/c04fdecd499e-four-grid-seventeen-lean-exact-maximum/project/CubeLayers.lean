import CubeGeometry

namespace CubeGrid

/-- Certified lower bounds for the number of vertices covered by up to 17 unit cubes. -/
def profile (d n : ℕ) : ℕ :=
  let row : List ℕ := match d with
  | 0 => [0,1]
  | 1 => [0,2,3,4]
  | 2 => [0,4,6,8,9,11,12,14,15,16]
  | 3 => [0,8,12,16,18,22,24,26,27,31,33,35,36,40,42,44,45,47]
  | _ => [0,16,24,32,36,44,48,52,54,62,66,70,72,76,78,80,81,89]
  row[n]?.getD 100

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_ok : ∀ d : Fin 4, ∀ i j k : Fin 18,
    (i:ℕ)+j+k ≤ 17 →
    profile (d+1 : ℕ) (i+j+k : ℕ) ≤
      profile d i + profile d j + profile d k +
      max (profile d i) (max (profile d j) (profile d k)) := by
  decide +kernel

theorem profile_step {d i j k : ℕ} (hd : d < 4) (hn : i+j+k ≤ 17) :
    profile (d+1) (i+j+k) ≤ profile d i + profile d j + profile d k +
      max (profile d i) (max (profile d j) (profile d k)) :=
  table_ok ⟨d,hd⟩ ⟨i, by omega⟩ ⟨j,by omega⟩ ⟨k,by omega⟩ hn

theorem slice_inside {d : ℕ} {A : Finset (Point (d+1))} (hg : A ⊆ box (d+1) 3) (i : ℕ) :
    slice A i ⊆ box d 3 := by
  intro p hp
  exact (Finset.mem_product.mp (hg (mem_slice.mp hp))).2

theorem lower_slice {d : ℕ} (A : Finset (Point (d+1))) (i : ℕ) :
    expansion d (slice A i) ⊆ slice (expansion (d+1) A) i ∧
    expansion d (slice A i) ⊆ slice (expansion (d+1) A) (i+1) := by
  constructor <;> intro x hx <;> obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx <;>
    apply mem_slice.mpr <;> apply Finset.mem_biUnion.mpr <;>
    refine ⟨(i,p), mem_slice.mp hp, Finset.mem_product.mpr ⟨?_,hx⟩⟩ <;> simp

theorem profile_bound (d : ℕ) (hd : d ≤ 4) (A : Finset (Point d)) (hg : A ⊆ box d 3)
    (hn : A.card ≤ 17) : profile d A.card ≤ (expansion d A).card := by
  induction d with
  | zero =>
    have hc : A.card ≤ 1 := by simpa [box] using Finset.card_le_card hg
    by_cases ha : A = ∅
    · simp [ha, profile, expansion]
    · obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr ha
      have hpos := Finset.card_pos.mpr ⟨x,hx⟩
      have h1 : A.card = 1 := by omega
      rw [h1]
      change 1 ≤ _
      apply Finset.card_pos.mpr
      exact ⟨(), Finset.mem_biUnion.mpr ⟨x,hx,by simp [vertices]⟩⟩
  | succ d ih =>
    have de : d < 4 := by omega
    have countA := card_by_slices A 3 (fun p hp => Finset.mem_range.mp (Finset.mem_product.mp (hg hp)).1)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at countA
    let U := expansion (d+1) A
    have ub : ∀ p ∈ U, p.1 < 4 := by
      intro p hp
      obtain ⟨a,ha,hp⟩ := Finset.mem_biUnion.mp hp
      have ha' := Finset.mem_range.mp (Finset.mem_product.mp (hg ha)).1
      have loc := (Finset.mem_product.mp hp).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at loc
      omega
    have countU := card_by_slices U 4 ub
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at countU
    have slice_card_le (i : ℕ) : (slice A i).card ≤ A.card := by
      rw [slice_card]; exact Finset.card_le_card (Finset.filter_subset _ _)
    have bds (i : ℕ) : profile d (slice A i).card ≤ (slice U i).card ∧
        profile d (slice A i).card ≤ (slice U (i+1)).card := by
      have h := ih (by omega) (slice A i) (slice_inside hg i) ((slice_card_le i).trans hn)
      exact ⟨h.trans (Finset.card_le_card (lower_slice A i).1),
             h.trans (Finset.card_le_card (lower_slice A i).2)⟩
    have h0 := bds 0
    have h1 := bds 1
    have h2 := bds 2
    have step := profile_step (d := d) (i := (slice A 0).card) (j := (slice A 1).card)
       (k := (slice A 2).card) de (by omega)
    simp only [Nat.reduceAdd] at h0 h1 h2
    simp only [Nat.max_def] at step
    rw [← countA]
    change _ ≤ U.card
    split_ifs at step <;> omega

end CubeGrid
