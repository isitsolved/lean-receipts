import HeZhangSphere.Exact

namespace HeZhang.FacialMap.Sphere

/-- An integer profile with nonincreasing increments, positive between
its initial value two and its terminal zero, can be one only in the
last positive layer. Its preceding layer is then two. -/
theorem concave_level_one (D : ℕ → ℤ) {peak : ℕ}
    (start : D 2 = 2) (finish : D peak = 0)
    (positive : ∀ h, 2 ≤ h → h < peak → 0 < D h)
    (concave : ∀ i j, 2 ≤ i → i ≤ j → j < peak →
      D (j+1) - D j ≤ D (i+1) - D i)
    {h : ℕ} (h2 : 2 ≤ h) (hp : h < peak) (one : D h = 1) :
    h + 1 = peak ∧ 4 ≤ peak ∧ D (peak-2) = 2 := by
  have earlier_drop (u : ℕ) (u2 : 2 ≤ u) (uOne : D u = 1) :
      ∃ i, 2 ≤ i ∧ i < u ∧ D (i+1) < D i := by
    by_contra! no
    have lower (j : ℕ) (hj : j+2 ≤ u) : D 2 ≤ D (j+2) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        have step := no (j+2) (by omega) (by omega)
        exact (ih (by omega)).trans step
    have endLower := lower (u-2) (by omega)
    rw [show u-2+2 = u by omega,start,uOne] at endLower
    omega
  obtain ⟨i,i2,ih,drop⟩ := earlier_drop h h2 one
  have terminal : h+1 = peak := by
    by_contra ne
    have nextPos := positive (h+1) (by omega) (by omega)
    have nextSlope := concave i h i2 (by omega) hp
    omega
  have fourth : 4 ≤ peak := by
    by_contra! no
    have e : h = 2 := by omega
    rw [e,start] at one
    omega
  have prevPos := positive (peak-2) (by omega) (by omega)
  have prevSlope := concave (peak-2) h (by omega) (by omega) hp
  have prev : peak-2+1 = h := by omega
  rw [terminal,finish,one,prev,one] at prevSlope
  have prevNotOne : D (peak-2) ≠ 1 := by
    intro eq
    obtain ⟨j,j2,jh,jdrop⟩ := earlier_drop (peak-2) (by omega) eq
    have beforeSlope := concave j (peak-2) j2 (by omega) (by omega)
    rw [prev,one,eq] at beforeSlope
    omega
  exact ⟨terminal,fourth,by omega⟩

/-- Two consecutive equal increments force equality of both summands
when one count is nonincreasing and the other nondecreasing. -/
theorem equal_level_counts {a b c d : ℕ} (left : b ≤ a) (right : c ≤ d)
    (same : (a : ℤ) - c = (b : ℤ) - d) : a = b ∧ c = d := by
  omega

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.concave_level_one
#print axioms HeZhang.FacialMap.Sphere.equal_level_counts
