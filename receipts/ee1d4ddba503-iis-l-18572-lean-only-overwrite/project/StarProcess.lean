import Mathlib

namespace RotatingStars

/-- The first translate of y by a whole turn which lies strictly beyond x. -/
def nextCopy (x y : ℚ) : ℚ := y + (⌊x-y⌋:ℤ) + 1

theorem copy_gt (x y : ℚ) : x < nextCopy x y := by
  have := Int.lt_floor_add_one (x-y)
  dsimp [nextCopy]
  linarith

theorem copy_le {x y : ℚ} {z : ℤ} (h : x < y+z) : nextCopy x y ≤ y+z := by
  have := (Int.floor_lt.mpr (show x-y < (z:ℚ) by linarith))
  have he : ⌊x-y⌋+1≤z := by omega
  have hh : ((⌊x-y⌋:ℤ):ℚ)+1≤z := by exact_mod_cast he
  unfold nextCopy
  linarith

theorem copy_lift (x y : ℚ) : ∃ z : ℤ, nextCopy x y = y+z :=
  ⟨⌊x-y⌋+1,by simp [nextCopy,add_assoc]⟩

/-- The k-indexed state lays down the regular (k+1)-star. Each vertex has an unwrapped
clockwise coordinate in turns. Integer translates are the same point on the circle. -/
def vertex (o : ℚ) (k j : ℕ) : ℚ := o + (j:ℚ)/((k:ℚ)+1)
def vertices (o : ℚ) (k : ℕ) : Finset ℚ := (Finset.range (k+1)).image (vertex o k)
def finalVertex (o : ℚ) (k : ℕ) : ℚ := vertex o k k

private theorem origin_mem (o : ℚ) (k : ℕ) : o ∈ vertices o k :=
  Finset.mem_image.mpr ⟨0,by simp,by simp [vertex]⟩

private theorem final_mem (o : ℚ) (k : ℕ) : finalVertex o k ∈ vertices o k :=
  Finset.mem_image.mpr ⟨k,by simp,rfl⟩

private def history (o : ℚ) (p : Finset ℚ) (k : ℕ) := p ∪ vertices o k

private theorem history_nonempty (o : ℚ) (p : Finset ℚ) (k : ℕ) : (history o p k).Nonempty :=
  ⟨o,Finset.mem_union_right _ (origin_mem ..)⟩

private def nextOld (o : ℚ) (p : Finset ℚ) (k : ℕ) : ℚ :=
  ((history o p k).image (nextCopy (finalVertex o k))).min' ((history_nonempty ..).image _)

/-- The initial marked angle is zero. At each step the new first angle bisects
the clockwise arc from the last vertex to the next previously marked point. -/
def state : ℕ → ℚ × Finset ℚ
  | 0 => (0,∅)
  | k+1 => let (o,p) := state k
           ((finalVertex o k+nextOld o p k)/2, history o p k)

def origin (k : ℕ) := (state k).1
def older (k : ℕ) := (state k).2
def lastAngle (k : ℕ) := finalVertex (origin k) k
def nextAngle (k : ℕ) := nextOld (origin k) (older k) k

@[simp] theorem origin_zero : origin 0=0 := rfl
@[simp] theorem older_zero : older 0=∅ := rfl
theorem origin_step (k : ℕ) : origin (k+1)=(lastAngle k+nextAngle k)/2 := rfl
theorem older_step (k : ℕ) : older (k+1)=older k ∪ vertices (origin k) k := rfl

theorem next_witness (k : ℕ) : ∃ y ∈ older k ∪ vertices (origin k) k,
    nextAngle k=nextCopy (lastAngle k) y := by
  obtain ⟨y,hy,hz⟩ := Finset.mem_image.mp (Finset.min'_mem
    ((history (origin k) (older k) k).image (nextCopy (lastAngle k))) ((history_nonempty ..).image _))
  exact ⟨y,hy,hz.symm⟩

theorem next_min {k : ℕ} {y : ℚ} (h : y ∈ older k ∪ vertices (origin k) k) :
    nextAngle k ≤ nextCopy (lastAngle k) y :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨y,h,rfl⟩)

theorem next_gt (k : ℕ) : lastAngle k < nextAngle k := by
  obtain ⟨y,_,h⟩ := next_witness k
  exact h ▸ copy_gt _ _

theorem next_bounded (k : ℕ) : nextAngle k ≤ origin k + 1 := by
  have h := next_min (k:=k) (Finset.mem_union_right (older k) (origin_mem ..))
  apply h.trans
  change _ ≤ origin k+(1:ℤ)
  apply copy_le
  simp only [lastAngle,finalVertex,vertex,Int.cast_one,add_lt_add_iff_left]
  apply (div_lt_one (by positivity)).mpr
  linarith

theorem last_earlier (k : ℕ) : lastAngle k ∈ older (k+1) := by
  rw [older_step]
  exact Finset.mem_union_right _ (final_mem ..)

/-- The preceding star's last point, one turn later, lies strictly inside the
clockwise gap from the present last point to the present first point. -/
theorem old_in_gap (k : ℕ) (hk : 0<k) :
    lastAngle (k+1)<lastAngle k+1 ∧ lastAngle k+1<origin (k+1)+1 := by
  have nd := next_bounded k
  have gt := next_gt k
  have gap : origin (k+1)-lastAngle k ≤ 1/(2*((k:ℚ)+1)) := by
    rw [origin_step]
    unfold lastAngle finalVertex vertex at *
    have den : (0:ℚ)<k+1 := by positivity
    field_simp [ne_of_gt den] at nd ⊢
    nlinarith
  have small : (1:ℚ)/(2*((k:ℚ)+1)) < 1/(((k+1:ℕ):ℚ)+1) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    push_cast
    exact_mod_cast (show k+1+1 < 2*(k+1) by omega)
  constructor
  · unfold lastAngle finalVertex vertex
    have gs := lt_of_le_of_lt gap small
    change origin (k+1) - (origin k + (k:ℚ)/(k+1)) < 1/(((k+1:ℕ):ℚ)+1) at gs
    have G : ((k+1:ℕ):ℚ)/(((k+1:ℕ):ℚ)+1) = 1-1/(((k+1:ℕ):ℚ)+1) := by
      field_simp; ring
    linarith
  · rw [origin_step]; linarith

theorem next_from_older (k : ℕ) (hk : 0<k) : ∃ y∈older (k+1), ∃ z : ℤ, nextAngle (k+1)=y+z := by
  obtain ⟨right,left⟩ := old_in_gap k hk
  have bound := next_min (k:=k+1) (Finset.mem_union_left _ (last_earlier k))
  have cb : nextCopy (lastAngle (k+1)) (lastAngle k) ≤ lastAngle k+1 := by
    simpa only [Int.cast_one] using (copy_le (z:=1) (by simpa using right))
  have before := lt_of_le_of_lt (bound.trans cb) left
  obtain ⟨y,hy,e⟩ := next_witness (k+1)
  obtain ⟨z,hz⟩ := copy_lift (lastAngle (k+1)) y
  refine ⟨y,?_,z,e.trans hz⟩
  by_contra h
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ((Finset.mem_union.mp hy).resolve_left h)
  have jn := Finset.mem_range.mp hj
  have positive : (0:ℚ)<((k+1:ℕ):ℚ)+1 := by positivity
  have vlow : origin (k+1) ≤ vertex (origin (k+1)) (k+1) j := by dsimp [vertex]; apply le_add_of_nonneg_right; positivity
  have vhigh : vertex (origin (k+1)) (k+1) j ≤ lastAngle (k+1) := by
    simp only [vertex,lastAngle,finalVertex,add_le_add_iff_left]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show j≤k+1 by omega)) positive.le
  have greater := next_gt (k+1)
  rw [e,hz] at greater before
  have zpos : (0:ℚ)<z := by linarith
  have iz : (1:ℤ)≤z := by exact_mod_cast (show (0:ℤ)<z by exact_mod_cast zpos)
  have rz : (1:ℚ)≤z := by exact_mod_cast iz
  linarith

theorem initial_older : older 1 = {0} := by
  rw [older_step,older_zero,origin_zero]
  simp [vertices,vertex]

theorem first_stars : origin 1=1/2 ∧ origin 2=5/4 := by
  have ze : nextAngle 0=1 := by
    obtain ⟨y,hy,h⟩ := next_witness 0
    simp [older_zero,origin_zero,vertices,vertex] at hy
    subst y
    norm_num [h,nextCopy,lastAngle,finalVertex,vertex]
  have one : origin 1=1/2 := by
    rw [show 1=(0:ℕ)+1 by rfl,origin_step,ze]
    norm_num [lastAngle,finalVertex,vertex]
  have vv : vertices (origin 1) 1 = {1/2,1} := by
    rw [one,vertices]
    ext y
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨j,hj,rfl⟩
      interval_cases j <;> norm_num [vertex]
    · rintro (rfl|rfl)
      · exact ⟨0,by decide,by norm_num [vertex]⟩
      · exact ⟨1,by decide,by norm_num [vertex]⟩
  have last : lastAngle 1=1 := by norm_num [lastAngle,finalVertex,one,vertex]
  have pr : nextAngle 1 ≤ 3/2 := by
    have h := next_bounded 1
    rw [one] at h
    linarith
  have nxt : nextAngle 1=3/2 := by
    obtain ⟨y,hy,h⟩ := next_witness 1
    rw [initial_older,vv] at hy
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hy
    rw [last] at h
    rcases hy with rfl|rfl|rfl <;> norm_num [nextCopy] at h <;> linarith
  exact ⟨one,by rw [show 2=(1:ℕ)+1 by rfl,origin_step,last,nxt]; norm_num⟩

end RotatingStars
