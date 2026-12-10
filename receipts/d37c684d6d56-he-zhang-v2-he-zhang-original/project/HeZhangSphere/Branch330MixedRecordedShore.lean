import HeZhangSphere.Branch330MixedRecordedEars
import HeZhangSphere.Branch222IntegerSplit

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The other upper arm of the integer saddle keeps its landing on the
saddle's shore. Its strict path avoids both centers of the lowered
rhombus, since either contact would join the two upper components. -/
theorem mixed_integer_previous_band_other_landing
    {s t : Face G} {b y b' : Fin n} (mv : Inward P r s t b y)
    (high : HighWedge P r s b') (other : b' ≠ b) {e : EndPort G}
    (land : Lands P r s b' e)
    {m : ℕ} {u : Face G} {f h : Fin n → ℚ}
    (ray : Branch411.Repaired P r m u f) (arm : InwardBands P r h)
    {k : ℕ} (bk : level P r b = k+1)
    (values : ∀ v, level P r v = k+1 →
      h v = initial P r v - (if v = b then 1 else 0) - (if v = y then 1 else 0))
    {d : Face G → Bool}
    (cut : MixedLevelCut (Branch222.combine (initial P r) f h) d (k : ℚ)) :
    match Branch222.peakSite e with
    | corner p => d p = d s
    | center v => Strict d (d s) v := by
  classical
  let H := Branch222.combine (initial P r) f h
  let U (z : Site G) := height P r (corner s) < height P r z
  let step (a z : Site G) := Spoke a z ∧ U a ∧ U z
  let qa (z : Site G) := Relation.ReflTransGen step (center b') z
  have qH : height P r (corner s) = 6*(k+1) := by
    have bH := (mv.band P r).1
    have hm := height_mod P r (corner s)
    simp only [phase] at hm
    omega
  have yUpper : U (center y) := by
    have yk := mv.flat.symm.trans bk
    have mod := height_mod P r (center y)
    simp [phase,mv.white] at mod
    unfold U level at *
    omega
  have noB : ¬qa (center b) := fun hit =>
    Branch222.integer_split P r high mv.start other ⟨high.high,hit⟩
  have noY : ¬qa (center y) := fun hit =>
    noB (hit.tail ⟨.across (G.symmetric _ _ mv.across),yUpper,mv.start.high⟩)
  let mark (v : Fin n) : ℕ := if H v = (k : ℚ) then 1 else 0
  have bd : BoundaryAt d mark 1 := fun e diff => by simp [mark,H,(cut e diff).1,(cut e diff).2]
  have above {v : Fin n} (reach : qa (center v)) (hi : U (center v)) :
      H v ≠ (k : ℚ) := by
    have vb : v ≠ b := fun eq => noB (eq ▸ reach)
    have vy : v ≠ y := fun eq => noY (eq ▸ reach)
    have old : k+1 ≤ level P r v := by change height P r (corner s) < height P r (center v) at hi; unfold level; omega
    have cutLess : (k : ℚ) < H v := by
      by_cases vk : level P r v = k+1
      · have hv : h v = initial P r v := by simpa [vb,vy] using values v vk
        have ord : (k : ℚ) < (level P r v : ℚ) := by exact_mod_cast (show k < level P r v by omega)
        rcases ray.range P r v with a|a <;> unfold Branch411.initial at a <;>
          simp only [H,Branch222.combine,hv,add_sub_cancel_right,a] <;> linarith
      · have ord : (k : ℚ)+1 < (level P r v : ℚ) := by
          have less : k+1 < level P r v := by omega
          exact_mod_cast less
        rcases ray.range P r v with a|a <;> rcases arm.range P r v with b|b <;>
          unfold Branch411.initial at a <;> unfold initial at b <;>
          simp only [H,Branch222.combine,a,b,initial] <;> linarith
    exact cutLess.ne'
  have pure {v : Fin n} (reach : qa (center v)) (hi : U (center v))
      {g : Face G} (vg : v ∈ g.val) : Strict d (d g) v :=
    strict_off_level bd (show mark v ≠ 1 by simp [mark,above reach hi]) vg
  let shore (z : Site G) : Prop :=
    match z with
    | corner q => d q = d s
    | center v => Strict d (d s) v
  have propagate {z : Site G} (path : qa z) : shore z := by
    induction path with
    | refl => exact pure .refl high.high high.onFace
    | @tail a v prior link ih =>
      have reached : qa v := prior.tail link
      obtain ⟨walk,ha,hv⟩ := link
      cases walk with
      | @out g v m =>
        change Strict d (d s) v
        have eq : d g = d s := ih
        exact eq ▸ pure reached hv m
      | back m => exact ih _ m
      | @across a v adj =>
        change Strict d (d s) v
        obtain ⟨g,_,_,ag,vg,_,_⟩ := edge_faces adj
        exact (ih g ag) ▸ pure reached hv vg
  exact propagate (Branch222.landing_above P r land).2

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_integer_previous_band_other_landing
