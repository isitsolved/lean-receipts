import StarProcess
import StarDyadic

namespace RotatingStars

private def Invariant (k : ℕ) : Prop :=
  (∀ x∈older k, size x ≤ (2:ℚ)^(k-1)) ∧
  (∀ j, j ≤ k → size (vertex (origin k) k j)=(2:ℚ)^k)

private theorem vertices_of_origin (k : ℕ) (hk : 2 ≤ k) (h : size (origin k)=(2:ℚ)^k)
    (j : ℕ) : size (vertex (origin k) k j)=(2:ℚ)^k := by
  apply (size_add_eq ?_).trans h
  rw [h]
  simpa only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel] using
    size_fraction_lt (k+1) j (by omega)

private theorem base : Invariant 2 := by
  constructor
  · intro x hx
    rw [show 2=(1:ℕ)+1 by rfl,older_step,initial_older] at hx
    rcases Finset.mem_union.mp hx with hx|hx
    · simp only [Finset.mem_singleton] at hx
      subst x
      norm_num
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    obtain h := Finset.mem_range.mp hj
    interval_cases j
    · simpa [vertex,first_stars.1] using size_half.le
    · have s := size_int (1:ℤ)
      norm_num [vertex,first_stars.1] at *
      linarith
  · have h := size_int (1:ℤ)
    have s : size (1:ℚ) < size (1/4) := by rw [size_quarter]; norm_num at h; linarith
    have orig : size (origin 2)=2^2 := by
      rw [first_stars.2,show (5:ℚ)/4=1/4+1 by norm_num,size_add_eq s,size_quarter]
      norm_num
    exact fun j _ => vertices_of_origin 2 (by decide) orig j

private theorem invariant_all (k : ℕ) (hk : 2 ≤ k) : Invariant k := by
  induction k, hk using Nat.le_induction with
  | base => exact base
  | succ k hk ih =>
    obtain ⟨low,high⟩ := ih
    have pow : (2:ℚ)^(k-1) < 2^k := by
      exact pow_lt_pow_right₀ (by norm_num) (by omega)
    have last : size (lastAngle k)=(2:ℚ)^k := high k le_rfl
    obtain ⟨u,hu,hp⟩ : ∃ u, 0 < u ∧ k=u+1 := ⟨k-1,by omega,by omega⟩
    have wit := next_from_older u hu
    rw [←hp] at wit
    obtain ⟨y,hy,z,hz⟩ := wit
    have lt : size (nextAngle k) < size (lastAngle k) := by
      rw [hz,last]
      exact lt_of_le_of_lt (size_shift (low y hy) z) pow
    have orig : size (origin (k+1))=(2:ℚ)^(k+1) := by
      rw [origin_step,size_half_sum lt,last,pow_succ]; ring
    constructor
    · intro x hx
      simp only [older_step,Finset.mem_union] at hx
      simp only [Nat.add_sub_cancel]
      rcases hx with hx|hx
      · exact le_trans (low x hx) pow.le
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
        exact (high j (by have := Finset.mem_range.mp hj; omega)).le
    · exact fun j _ => vertices_of_origin (k+1) (by omega) orig j

private theorem earlier_mem (m k j : ℕ) (hm : m < k) (hj : j ≤ m) :
    vertex (origin m) m j ∈ older k := by
  induction k, hm using Nat.le_induction with
  | base =>
    rw [older_step]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩)
  | succ k hk ih =>
    rw [older_step]
    exact Finset.mem_union_left _ ih

theorem denominator_size (n : ℕ) (hn : 3 ≤ n) (j : ℕ) (hj : j < n) :
    size (vertex (origin (n-1)) (n-1) j)=(2:ℚ)^(n-1) :=
  (invariant_all _ (by omega)).2 j (by omega)

/-- The point j (zero-based) of the n-th star, in unwrapped turns. -/
def angle (n j : ℕ) : ℚ := vertex (origin (n-1)) (n-1) j

/-- A full turn shifts an angle by one. -/
def samePoint (x y : ℚ) : Prop := ∃ z : ℤ, x=y+z

/-- OEIS A385330. Two labeled vertices of different stars coincide exactly for
the sole vertex of the 1-star and the second vertex of the 2-star. -/
theorem only_overwrite {m n i j : ℕ} (hm : 0 < m) (hmn : m < n) (hi : i < m) (hj : j < n) :
    samePoint (angle n j) (angle m i) ↔ m=1 ∧ n=2 ∧ i=0 ∧ j=1 := by
  constructor
  · rintro ⟨z,h⟩
    by_cases hn : 3 ≤ n
    · have seen := earlier_mem (m-1) (n-1) i (by omega) (by omega)
      have low := size_shift ((invariant_all (n-1) (by omega)).1 _ seen) z
      have high := denominator_size n hn j hj
      change vertex (origin (n-1)) (n-1) j=vertex (origin (m-1)) (m-1) i+z at h
      rw [←h,high] at low
      have bad : (2:ℚ)^(n-1-1) < 2^(n-1) := pow_lt_pow_right₀ (by norm_num) (by omega)
      exact (not_lt_of_ge low bad).elim
    · obtain rfl : m=1 := by omega
      obtain rfl : n=2 := by omega
      obtain rfl : i=0 := by omega
      refine ⟨rfl,rfl,rfl,?_⟩
      by_contra! hz
      obtain rfl : j=0 := by omega
      norm_num [angle,vertex,origin_zero,first_stars.1] at h
      have hh : ((2*z:ℤ):ℚ)=1 := by push_cast; linarith
      have zz : (2*z:ℤ)=1 := by exact_mod_cast hh
      omega
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    refine ⟨1,?_⟩
    norm_num [angle,vertex,origin_zero,first_stars.1]

#print axioms only_overwrite
end RotatingStars
