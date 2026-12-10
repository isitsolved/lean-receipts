import HeZhangSphere.Branch330Regions
import HeZhangSphere.Branch600Repair
import HeZhangSphere.Branch330Entrances

namespace HeZhang.FacialMap.Sphere.Branch330
open Fold Site Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem via_step {D : Site G → Prop} {x y : Site G} (edge : Spoke x y) (a : D x) (b : D y) :
    Via D x y := ⟨a,Relation.ReflTransGen.single ⟨edge,a,b⟩⟩

private theorem via_trans {D : Site G → Prop} {x y z : Site G} (a : Via D x y) (b : Via D y z) :
    Via D x z := ⟨a.1,a.2.trans b.2⟩

/-- Rising strands stay in the strict upper region even after removing
all dual-ridge shortcuts. -/
theorem strand_above {g t} (path : Strand P r g t) {H : ℕ} (hi : H < height P r (corner g)) :
    Via (fun v => H < height P r v) (corner g) t := by
  induction path with
  | peak => exact ⟨hi,.refl⟩
  | blackEnd h peak => exact via_step (.out h.onFace) hi (hi.trans h.high)
  | whiteEnd h adj peak =>
    exact via_trans (via_step (.out h.onFace) hi (hi.trans h.high))
      (via_step (.across adj) (hi.trans h.high) ((hi.trans h.high).trans (peak.2 _ (G.symmetric _ _ adj))))
  | @extend q p b w t a path ih =>
    have band := a.band P r
    have wmod := height_mod P r (center w)
    have qmod := height_mod P r (corner q)
    simp only [phase,a.white,if_true] at wmod qmod
    have rise := a.rise
    have low := a.whiteLow
    have hw : H < height P r (center w) := by unfold level at band; omega
    exact via_trans (via_step (.out a.start.onFace) hi (hi.trans a.start.high))
      (via_trans (via_step (.across a.across) (hi.trans a.start.high) hw)
      (via_trans (via_step (.back a.target) hw (hw.trans low)) (ih (hw.trans low))))

/-- A common peak would connect the two first high corners by a path
that never crosses a ridge. -/
theorem shared_end_connects {g q : Face G} {z H} (a : Strand P r g z) (b : Strand P r q z)
    (hg : H < height P r (corner g)) (hq : H < height P r (corner q)) :
    Via (fun v => H < height P r v) (corner g) (corner q) := by
  exact via_trans (strand_above P r a hg) (via_symm (strand_above P r b hq))

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.strand_above
#print axioms HeZhang.FacialMap.Sphere.Branch330.shared_end_connects
