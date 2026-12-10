import HeZhangSphere.Takeover330MixedAnchorRegions
import HeZhangSphere.Takeover330CompleteAnchorEar

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam

open private plateauBlacks from HeZhangSphere.Branch330FractionalBondsUpper

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- An ordinary ear at the integer rim seals the recorded saddle
pair. Its black end remains strict on the far shore. -/
theorem mixed_rim_saddle_black_plateau
    {h z : Fin n → ℚ} (ah : InwardBands P r h) (az : InwardBands P r z)
    (disj : ∀ v, h v = initial P r v ∨ z v = initial P r v)
    {s t : Face G} {b y v w : Fin n} (mv : Inward P r s t b y)
    (sq : r.val.length = 4) (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w))
    {k : ℕ} (rim : k+1 = height P r (corner s)/6) (bk : level P r b = k+1)
    (vals : ∀ v, level P r v = k+1 →
      h v = initial P r v - (if v = b then 1 else 0) - (if v = y then 1 else 0))
    {S : Face G → Bool} (ear : v ∈ Branch411.ordinaryEars P r S k)
    (after : level P r w ≤ k)
    (cut : MixedLevelCut (Branch222.combine (initial P r) h z) S (k : ℚ))
    {p : Fin n → ℕ} (cast : ∀ v, (p v : ℚ) = Branch222.combine (initial P r) h z v) :
    b ∈ inwardPlateauBlacks P r p S k := by
  classical
  obtain ⟨black,atK,pure⟩ := mixed_ordinary_ear_strict_integer_port ah az disj
    mv sq saddle frac rim bk vals ear after cut
  have pk : p b = k := by exact_mod_cast (cast b).trans atK
  simp [inwardPlateauBlacks,plateauBlacks,black,pk,pure]

/-- A black vertex changed in a recorded band determines that
band's actual black tip. -/
theorem inward_bands_at_moved_black {h : Fin n → ℚ}
    (arm : InwardBands P r h) {b : Fin n} {k : ℕ} (bk : level P r b = k)
    (black : P.part b = false) (moved : h b ≠ initial P r b) :
    ∃ (a t : Face G) (y : Fin n), Inward P r a t b y ∧
      ∀ v, level P r v = k → h v = initial P r v -
        (if v = b then 1 else 0) - (if v = y then 1 else 0) := by
  classical
  rcases arm k with fixed|⟨a,t,b',y,step,lb,ly,vals⟩
  · exact False.elim (moved (fixed b bk))
  have byNe : b ≠ y := fun eq => by simp [eq,step.white] at black
  have bb : b = b' := by
    apply Classical.byContradiction
    intro ne
    exact moved (by simp [vals b bk,ne,byNe])
  subst b'
  exact ⟨a,t,y,step,vals⟩

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_rim_saddle_black_plateau
#print axioms HeZhang.FacialMap.Sphere.Branch330.inward_bands_at_moved_black
