import HeZhangSphere.Takeover330CompleteLastFanPorts

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open scoped Classical
open private follows_has_arrival from HeZhangSphere.Branch330MainPathRayPorts
open private full_ear_of_low_wedge from HeZhangSphere.Takeover330IntegerSaddleTerminal

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

/-- Each non-root fan at an integral level has a full ear in its own rim. -/
theorem cutoff_fan_has_full_ear {h : ℕ} (positive : 0 < h)
    {a : Face G} {u : Fin n} (fan : Fan P r a u) (ah : height P r (corner a) = 6*h) :
    ∃ w ∈ a.val, FullEar P r h w ∧
      ∃ z ∉ a.val, w ∈ G.neighbors z ∧ P.part z = false ∧
        height P r (center z) < height P r (corner a) := by
  have ar : a ≠ r := by
    intro same
    rw [same,root_height] at ah
    omega
  obtain ⟨b,z,old,prior⟩ := fan_predecessor P r fan ar
  obtain ⟨w,arr⟩ := follows_has_arrival fan prior
  have radius := height_of_radius P r old.2.1
  simp [phase,old.1] at radius
  exact ⟨w,arr.wedge.1,full_ear_of_low_wedge ah arr.wedge,z,arr.leftNew,arr.across,old.1,
    by have := arr.unitRise; omega⟩

/-- The cut immediately below the saddle has precisely the two fan
faces available for any regular corner with two high whites. -/
theorem last_lower_only_fans_have_two_high_whites
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {h : ℕ} (positive : 0 < h)
    {a b : Face G} {u v : Fin n} (aFan : Fan P r a u) (bFan : Fan P r b v)
    (ah : height P r (corner a) = 6*h) (bh : height P r (corner b) = 6*h) (ab : a ≠ b)
    {g : Face G} (gh : height P r (corner g) = 6*h) (reg : arity P r g = 1)
    (ga : g ≠ a) (gb : g ≠ b) :
    ∀ u v, u ∈ highs P r g true → v ∈ highs P r g true → u = v := by
  classical
  have aA : a.val ∈ A := main_class_A_iff.mp
    ((fan_root_color P r (classColor A B) (classColor_proper part ac bc cc) aFan).trans
      (main_class_A_iff.mpr ra))
  have bA : b.val ∈ A := main_class_A_iff.mp
    ((fan_root_color P r (classColor A B) (classColor_proper part ac bc cc) bFan).trans
      (main_class_A_iff.mpr ra))
  obtain ⟨x,xa,xEar,xLow,xOutside,xxLow,xBlack,xLowH⟩ := cutoff_fan_has_full_ear positive aFan ah
  obtain ⟨y,yb,yEar,yLow,yOutside,yyLow,yBlack,yLowH⟩ := cutoff_fan_has_full_ear positive bFan bh
  have xy : x ≠ y := fun eq =>
    ab (Subtype.ext (common_vertex_unique (cover_separates ac) aA bA xa (eq.symm ▸ yb)))
  intro z w zHigh wHigh
  by_contra ne
  obtain ⟨k,kg,kEar⟩ := last_lower_two_high_whites_have_ear positive gh reg ne zHigh wHigh
  have all : ({k,x,y} : Finset (Fin n)) ⊆ fullEars P r h := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact (mem_fullEars P r).mpr kEar
    · exact (mem_fullEars P r).mpr xEar
    · exact (mem_fullEars P r).mpr yEar
  have same : k = x ∨ k = y := by
    by_contra! no
    have count := Finset.card_le_card all
    simp [no.1,no.2,xy] at count
    have max := fullEars_card_le_two P r sq positive
    omega
  have highBlack {z : Fin n} (za : z ∈ g.val) (zb : P.part z = false) :
      height P r (corner g) < height P r (center z) := by
    obtain ⟨zg,zw,zh⟩ := (high_mem P r).mp zHigh
    obtain ⟨wg,ww,wh⟩ := (high_mem P r).mp wHigh
    exact all_black_high P r zg wg ne zw ww zh wh za zb
  have incompatible {q : Face G} {j : Fin n}
      (qh : height P r (corner q) = 6*h) (qg : g ≠ q)
      (kq : k ∈ q.val) (jq : j ∉ q.val) (jk : k ∈ G.neighbors j)
      (black : P.part j = false) (low : height P r (center j) < height P r (corner q)) : False := by
    have jg := other_corners_shared (G.symmetric _ _ jk) kq jq kg qg
    have hi := highBlack jg black
    omega
  rcases same with eq|eq
  · exact incompatible ah ga (eq.symm ▸ xa) xOutside (eq.symm ▸ xxLow) xBlack xLowH
  · exact incompatible bh gb (eq.symm ▸ yb) yOutside (eq.symm ▸ yyLow) yBlack yLowH

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.cutoff_fan_has_full_ear
#print axioms HeZhang.FacialMap.Sphere.Branch330.last_lower_only_fans_have_two_high_whites
