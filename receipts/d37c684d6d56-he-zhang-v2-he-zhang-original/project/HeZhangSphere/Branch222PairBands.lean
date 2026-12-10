import HeZhangSphere.Branch222Pair
import HeZhangSphere.Branch330Inward

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch330
open Branch600 (initial Strand occupancyQ)
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The two inward transfers record their actual pair of centroids in
each active band. No centroid can belong to both traces. -/
structure PairBands (i j : Face G) (F : Fin n → ℚ) : Prop where
  components : ∃ f g : Fin n → ℚ, F = combine (initial P r) f g ∧
    InwardBands P r f ∧ InwardBands P r g ∧ InwardUses P r i f ∧ InwardUses P r j g

theorem PairBands.disjoint (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {i j : Face G} (ij : c i ≠ c j) {f g : Fin n → ℚ}
    (fi : InwardUses P r i f) (gj : InwardUses P r j g) (x : Fin n) :
    f x = initial P r x ∨ g x = initial P r x := by
  by_cases eq : f x = initial P r x
  · exact Or.inl eq
  exact Or.inr (Classical.byContradiction (fun no =>
    ij (color_exclusive P r c proper (fi c proper x eq) (gj c proper x no))))

theorem PairBands.binary_combine (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {i j : Face G} (ij : c i ≠ c j) {f g : Fin n → ℚ}
    (bf : Binary P f) (bg : Binary P g) (fi : InwardBands P r f) (gj : InwardBands P r g)
    (fc : InwardUses P r i f) (gc : InwardUses P r j g) : Binary P (combine (initial P r) f g) := by
  let q := initial P r
  have point (x) : (f x = q x ∧ g x = q x) ∨ (f x = q x - 1 ∧ g x = q x) ∨
      (f x = q x ∧ g x = q x - 1) := by
    have sep := PairBands.disjoint P r c proper ij fc gc x
    rcases fi.range P r x with f|f <;> rcases gj.range P r x with g|g
    · exact .inl ⟨f,g⟩
    · exact .inr (.inr ⟨f,g⟩)
    · exact .inr (.inl ⟨f,g⟩)
    · exfalso; rcases sep with eq|eq <;> linarith
  have gap (x y) : combine q f g x - combine q f g y = f x - f y ∨
      combine q f g x - combine q f g y = g x - g y ∨
      combine q f g x - combine q f g y = q x - q y := by
    unfold combine
    rcases point x with ⟨fx,gx⟩|⟨fx,gx⟩|⟨fx,gx⟩ <;>
      rcases point y with ⟨fy,gy⟩|⟨fy,gy⟩|⟨fy,gy⟩ <;>
      simp only [fx,gx,fy,gy] <;> first | left; ring1 | right; left; ring1 | right; right; ring1
  intro e
  have old : Binary P q := by intro e; unfold q initial; rw [height_load]; split <;> simp
  have F := bf e; have B := bg e; have Q := old e
  change load P (combine q f g) e = 0 ∨ load P (combine q f g) e = 1
  cases col : P.part (src G e) <;> simp only [load,col,Bool.false_eq_true,if_false,if_true] at *
  · rcases gap (src G e) (dst G e) with h|h|h <;> rwa [h]
  · rcases gap (dst G e) (src G e) with h|h|h <;> rwa [h]

/-- Produce both inward transfers with exact per-band histories. -/
theorem pair_strands_with_bands (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {i j p t : Face G} (a : Strand P r i (corner p)) (b : Strand P r j (corner t)) (ij : c i ≠ c j) :
    ∃ F : Fin n → ℚ, Binary P F ∧ (support P F).card = (support P (initial P r)).card ∧
      (∀ x, level P r x < min (height P r (corner i)/6) (height P r (corner j)/6) → F x = initial P r x) ∧
      (∀ g, occupancyQ P F g = arity P r g + (if g = p then 1 else 0) + (if g = t then 1 else 0) -
        (if g = i then 1 else 0) - (if g = j then 1 else 0)) ∧ PairBands P r i j F := by
  obtain ⟨f,bf,cf,lf,of',fi,fc⟩ := strand_band_repair P r a
  obtain ⟨g,bg,cg,lg,og,gj,gc⟩ := strand_band_repair P r b
  have bin := PairBands.binary_combine P r c proper ij bf bg fi gj fc gc
  have old : Binary P (initial P r) := by intro e; unfold initial; rw [height_load]; split <;> simp
  refine ⟨_,bin,combine_card P old bf bg bin cf cg,?_,?_,⟨f,g,rfl,fi,gj,fc,gc⟩⟩
  · intro x hx
    obtain ⟨hi,hj⟩ := lt_min_iff.mp hx
    simp [combine,lf x hi,lg x hj]
  · intro k
    rw [combine_occupancy,of',og,show occupancyQ P (initial P r) k = _ from Branch600.initial_occ P r k]
    ring

#print axioms pair_strands_with_bands
end HeZhang.FacialMap.Sphere.Branch222
