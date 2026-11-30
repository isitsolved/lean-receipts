import RealCubeNeighbors

namespace RealCube
noncomputable section

def integralStep (h k : ℝ) : Prop := ∃ n : ℤ, k / h = n
def residue (d : ℕ) (h : ℝ) (x : Point d) (i : Fin d) : ℝ :=
  Int.fract (coords d x i / h)

private theorem fract_step (x h k : ℝ) : Int.fract ((x+k)/h) = Int.fract (x/h) ↔ integralStep h k := by
  rw [Int.fract_eq_fract, add_div]
  unfold integralStep
  constructor <;> rintro ⟨n,eq⟩ <;> exact ⟨n,by linarith⟩

/-- All vertices lie in one lattice coset for a side that is an integral multiple. -/
theorem residue_constant (d : ℕ) {k h : ℝ} (step : integralStep h k) {x a : Point d}
    (mem : x ∈ vertices d k a) : residue d h x = residue d h a := by
  funext i
  rcases member_coord mem i with eq|eq
  · simp [residue,eq]
  · simpa only [residue,eq] using (fract_step (coords d a i) h k).mpr step

/-- At a nonintegral multiple, all the vertex residues are distinct. -/
theorem residue_injective (d : ℕ) {h k : ℝ} (step : ¬integralStep h k) (a : Point d) :
    Set.InjOn (residue d h) (vertices d k a : Finset (Point d)) := by
  intro x hx y hy same
  apply coords_inj
  funext i
  have eq : Int.fract (coords d x i/h) = Int.fract (coords d y i/h) := congrFun same i
  rcases member_coord hx i with l|l <;> rcases member_coord hy i with r|r
  · exact l.trans r.symm
  · rw [l,r] at eq; exact False.elim (step ((fract_step ..).mp eq.symm))
  · rw [l,r] at eq; exact False.elim (step ((fract_step ..).mp eq))
  · exact l.trans r.symm

theorem residue_vertex_count (d : ℕ) {h k : ℝ} (hk : 0<k) (step : ¬integralStep h k) (a : Point d) :
    ((vertices d k a).image (residue d h)).card = 2^d :=
  (Finset.card_image_of_injOn (residue_injective d step a)).trans (vertices_card d hk a)

/-- A nonzero difference in a single lattice coset has a coordinate at least
one lattice spacing apart. -/
theorem residue_separated {d : ℕ} {k : ℝ} (hk : 0<k) {x y : Point d} (ne : x≠y)
    (same : residue d k x = residue d k y) :
    ∃ i, k ≤ |coords d x i-coords d y i| := by
  classical
  have hit : ∃ i, coords d x i ≠ coords d y i := by
    by_contra! no
    exact ne (coords_inj d (funext no))
  obtain ⟨i,hi⟩ := hit
  obtain ⟨n,hn⟩ := Int.fract_eq_fract.mp (congrFun same i)
  change coords d x i/k - coords d y i/k = n at hn
  rw [← sub_div,div_eq_iff hk.ne'] at hn
  have nz : n ≠ 0 := by
    intro h0; rw [h0] at hn; simp at hn; exact hi (sub_eq_zero.mp hn)
  have absn : 1 ≤ |(n:ℝ)| := by
    rcases lt_or_gt_of_ne nz with neg|pos
    · rw [abs_of_neg (by exact_mod_cast neg)]
      have : n ≤ -1 := by omega
      exact_mod_cast (show (1:ℤ) ≤ -n by omega)
    · rw [abs_of_pos (by exact_mod_cast pos)]
      exact_mod_cast (show (1:ℤ) ≤ n by omega)
  refine ⟨i,?_⟩
  rw [hn,abs_mul,abs_of_pos hk]
  nlinarith

theorem vertex_distance {d : ℕ} {h : ℝ} (hh : 0<h) {p q a : Point d}
    (hp : p ∈ vertices d h a) (hq : q ∈ vertices d h a) (i : Fin d) :
    |coords d p i - coords d q i| ≤ h := by
  apply abs_le.mpr
  rcases member_coord hp i with p1|p1 <;> rcases member_coord hq i with q1|q1 <;>
    constructor <;> linarith

theorem separated_cover_disjoint {d : ℕ} {h k : ℝ} (hh : 0<h) (hk : 2*h<k)
    {x y a b : Point d} (ne : x≠y) (same : residue d k x = residue d k y)
    (hx : x ∈ vertices d h a) (hy : y ∈ vertices d h b) :
    Disjoint (vertices d h a) (vertices d h b) := by
  apply Finset.disjoint_left.mpr
  intro p pa pb
  obtain ⟨i,sep⟩ := residue_separated (by linarith : 0<k) ne same
  have da := vertex_distance hh hx pa i
  have db := vertex_distance hh pb hy i
  have tri := abs_sub_le (coords d x i) (coords d p i) (coords d y i)
  linarith

end
end RealCube
