import HeZhangSphere.TriangleFan
import HeZhangSphere.ShortBoundary

namespace HeZhang.FacialMap.Sphere.TriangleRoot
open Site
variable {n : Nat} {G : Map n} (P : Bipartition G) (o : Fin n)

noncomputable def band (x : Fin n) := dist P o (center x)/6

/-- Removing the offset at the white source preserves all crossing-edge
levels: a positive boundary level cannot contain the source. -/
theorem band_boundary {s : Face G → Bool} {k} (h : BoundaryAt s (triangleLevel P o) (k+1)) :
    BoundaryAt s (band P o) k := by
  intro e he
  obtain ⟨a,b⟩ := h e he
  have get {x} (hx : triangleLevel P o x = k+1) : band P o x = k := by
    by_cases eq : x = o
    · simp [triangleLevel,eq] at hx
    · simpa [triangleLevel,eq,band] using hx
  exact ⟨get a,get b⟩

theorem low_center {s : Face G → Bool} {k c} (cut : BoundaryAt s (band P o) k)
    (root : Strict s c o) {x} (hx : band P o x < k) : Strict s c x := by
  obtain ⟨a,oa,att⟩ := attains P o (center x)
  have strict (z : Fin n) (low : level P a z < k) (f : Face G) (zf : z ∈ f.val) : Strict s (s f) z := by
    apply strict_off_level cut _ zf
    have le := dist_le P o (center z) oa
    unfold band level at *; omega
  have len : height P a (center x) < 6*k := by unfold band at hx; omega
  have h : Strict s (s a) x := short_path_root_side_of_low P a strict (height_path P a _) len
  rwa [root a oa] at h

theorem low_corner {s : Face G → Bool} {k c} (cut : BoundaryAt s (band P o) k) (root : Strict s c o) {g : Face G}
    (hg : dist P o (corner g) ≤ 6*k) : s g = c := by
  obtain ⟨a,oa,att⟩ := attains P o (corner g)
  by_cases eq : g = a
  · exact eq ▸ root a oa
  obtain ⟨x,xg,lt⟩ := Fold.lower_incident_center P a eq
  have ub := dist_le P o (center x) oa
  exact low_center P o cut root (x := x) (by unfold band; omega) g xg

theorem fan_of_ear {s : Face G → Bool} {k c} (cut : BoundaryAt s (band P o) k) (root : Strict s c o)
    {w} (white : P.part w = true) (wk : band P o w = k) (pure : Strict s (!c) w) :
    ∃ p b, Fan P o p b ∧ dist P o (corner p) = 6*k ∧ w ∈ G.neighbors b ∧ w ∉ p.val := by
  obtain ⟨a,oa,att⟩ := attains P o (center w)
  have wh : dist P o (center w) = 6*k+4 := by
    have rem := residue P o (center w); simp [phase,white] at rem
    unfold band at wk; omega
  have high {f : Face G} (wf : w ∈ f.val) : dist P o (corner f) = 6*k+6 := by
    have gt : ¬dist P o (corner f) ≤ 6*k := by
      intro h
      have ne := (low_corner P o cut root h).symm.trans (pure f wf)
      cases c <;> contradiction
    have up := triangle_inequality P o (MeshStep.radiusRev (P := P) wf)
    have mod0 := residue P o (corner f)
    simp [phase,white] at up mod0; omega
  have oldHigh (f : Face G) (wf : w ∈ f.val) : height P a (corner f) = 6*k+6 := by
    have lo := dist_le P o (corner f) oa
    have hi := height_le_step a (MeshStep.radiusRev (P := P) wf)
    simp [phase,white] at hi
    rw [high wf] at lo; omega
  obtain ⟨p,b,fan,old,wAdj,wp⟩ := fan_of_low_white P a white (att.trans wh) oldHigh
  have le := dist_le P o (corner p) oa
  have pto := triangle_inequality P o (MeshStep.radius (P := P) fan.2.1)
  have btw := triangle_inequality P o (MeshStep.across (P := P) wAdj)
  simp [phase,fan.1] at pto btw
  have pk : dist P o (corner p) = 6*k := by omega
  refine ⟨p,b,⟨fan.1,fan.2.1,fun g bg gp => ?_⟩,pk,wAdj,wp⟩
  rw [pk]
  exact high (other_corners_shared wAdj fan.2.1 wp bg gp)

theorem at_most_one_ear (white : P.part o = true) {i j : Face G}
    (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j) (si : i.val.length = 4) (sj : j.val.length = 4)
    {s : Face G → Bool} {k c} (cut : BoundaryAt s (band P o) k) (root : Strict s c o) :
    (plateauWhites P (band P o) s (!c) k).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨wx,kx,px⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨wy,ky,py⟩ := (Finset.mem_filter.mp hy).2
  obtain ⟨p,b,f,fk,bx,xp⟩ := fan_of_ear P o cut root wx kx px
  obtain ⟨q,d,g,gk,dy,yq⟩ := fan_of_ear P o cut root wy ky py
  obtain ⟨rfl,rfl⟩ := one_fan_at_height P o white oi oj ij si sj f g (fk.trans gk.symm)
  exact Fold.next_white_unique f.2.1 bx dy xp yq

private theorem bound {s : Face G → Bool} {k c} (cut : BoundaryAt s (band P o) k) (root : Strict s c o)
    (zero : charge P s (!c) = 0) :
    boundaryLength (G := G) (highPart (band P o) s (!c) k) ≤ 3*(plateauWhites P (band P o) s (!c) k).card := by
  have h := plateau_charge_bound P (band P o) (s := s) (b := !c) (k := k) (fun x y xy bx => by
    rcases level_pair P o xy bx with d|d <;> unfold band <;> omega) cut (fun x pure => by
    by_contra! low
    obtain ⟨a,oa⟩ := incident (G := G) x
    have v := (low_center P o cut root low a oa).symm.trans (pure a oa)
    cases c <;> contradiction)
  rw [zero] at h; omega

theorem balanced_boundary_three (white : P.part o = true) {i j : Face G}
    (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j) (si : i.val.length = 4) (sj : j.val.length = 4)
    {s : Face G → Bool} {k c} (cut : BoundaryAt s (band P o) k) (root : Strict s c o) (zero : charge P s (!c) = 0) :
    boundaryLength (G := G) (highPart (band P o) s (!c) k) ≤ 3 := by
  have t := bound P o cut root zero
  have u := at_most_one_ear P o white oi oj ij si sj cut root
  omega

theorem balanced_boundary_zero (white : P.part o = true)
    (squares : ∀ f : Face G, o ∈ f.val → f.val.length = 4)
    {s : Face G → Bool} {k c} (cut : BoundaryAt s (band P o) k) (root : Strict s c o) (zero : charge P s (!c) = 0) :
    boundaryLength (G := G) (highPart (band P o) s (!c) k) = 0 := by
  classical
  have no : plateauWhites P (band P o) s (!c) k = ∅ := by
    apply Finset.eq_empty_of_forall_not_mem
    intro w h
    obtain ⟨bw,wk,pure⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨p,b,fan,_⟩ := fan_of_ear P o cut root bw wk pure
    exact no_fans_three_squares P o white squares p b fan
  have h := bound P o cut root zero
  simpa [no] using h

end HeZhang.FacialMap.Sphere.TriangleRoot
#print axioms HeZhang.FacialMap.Sphere.TriangleRoot.balanced_boundary_three
#print axioms HeZhang.FacialMap.Sphere.TriangleRoot.balanced_boundary_zero
