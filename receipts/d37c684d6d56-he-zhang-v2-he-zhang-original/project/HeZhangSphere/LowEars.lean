import HeZhangSphere.LowShore
import HeZhangSphere.FoldTrace

namespace HeZhang.FacialMap.Sphere
open Site
variable {n : Nat} {G : Map n}

/-- Corners at the boundary height itself still belong to the root shore:
the last step can be taken from a strictly lower incident centroid. -/
theorem low_corner_root (P : Bipartition G) (r : Face G) {s k}
    (cut : BoundaryAt s (level P r) k) {f : Face G} (hf : height P r (corner f) ≤ 6*k) :
    s f = s r := by
  by_cases e : f = r
  · rw [e]
  obtain ⟨x,xf,hx⟩ := Fold.lower_incident_center P r e
  exact low_strict_root P r cut (x := x) (by unfold level; omega) f xf

/-- If two successive centroids share an edge, every corner of the first
except a specified corner outside the second is on the second triangle. -/
theorem other_corners_shared {u v : Fin n} (adj : v ∈ G.neighbors u) {p g : Face G}
    (up : u ∈ p.val) (vp : v ∉ p.val) (ug : u ∈ g.val) (gp : g ≠ p) : v ∈ g.val := by
  obtain ⟨a,c,ac,ua,va,uc,vc⟩ := Fold.edge_faces adj
  have pa : p ≠ a := fun e => vp (e ▸ va)
  have pc : p ≠ c := fun e => vp (e ▸ vc)
  rcases Fold.triangle_faces up ua uc pa pc ac ug with e|e|e
  · exact False.elim (gp e)
  · exact e ▸ va
  · exact e ▸ vc

/-- A low white centroid surrounded by three higher corners requires an
actual incoming fan. This depends only on distances in its star. -/
theorem fan_of_low_white (P : Bipartition G) (r : Face G) {k : Nat} {w : Fin n}
    (white : P.part w = true) (wh : height P r (center w) = 6*k+4)
    (high : ∀ f : Face G, w ∈ f.val → height P r (corner f) = 6*k+6) :
    ∃ (p : Face G) (b : Fin n), Fold.Fan P r p b ∧ height P r (corner p) = 6*k ∧
        w ∈ G.neighbors b ∧ w ∉ p.val := by
  have prev : ∃ b, w ∈ G.neighbors b ∧ height P r (center b)+2 = height P r (center w) := by
    classical
    have last {t m} (path : MeshPath P (corner r) t m) (eq : t = center w) :
        ∃ a j l, MeshPath P (corner r) a j ∧ MeshStep P a (center w) l ∧ j+l=m := by
      cases path with
      | nil => cases eq
      | step pp st => cases eq; exact ⟨_,_,_,pp,st,rfl⟩
    obtain ⟨a,j,l,path,st,eq⟩ := last (height_path P r _) rfl
    have lo : height P r a ≤ j := Nat.find_min' (mesh_reaches P r _) path
    have hi := height_le_step r st
    cases st with
    | @radius f x wf =>
      have := high f wf
      simp [phase,white] at eq
      omega
    | @across b _ bw =>
      have black : P.part b = false := by have := P.cross b w bw; cases c : P.part b <;> simp_all
      exact ⟨b,bw,by simp [black] at hi eq; omega⟩
  obtain ⟨b,bw,bh⟩ := prev
  have black : P.part b = false := by have := P.cross b w bw; cases c : P.part b <;> simp_all
  obtain ⟨p,bp,ph⟩ := Fold.black_has_low_corner P r black
  have pk : height P r (corner p) = 6*k := by omega
  have wp : w ∉ p.val := fun h => by have := high p h; omega
  refine ⟨p,b,⟨black,bp,fun f bf fp => ?_⟩,pk,bw,wp⟩
  rw [pk]
  exact high f (other_corners_shared bw bp wp bf fp)

/-- A negative low ear on a missed shore has a tight incoming black
centroid, which is the center of an outgoing fan on the missed level. -/
theorem strict_white_has_fan (P : Bipartition G) (r : Face G) {s k}
    (cut : BoundaryAt s (level P r) k) {w : Fin n} (white : P.part w = true)
    (atK : level P r w = k) (pure : Strict s (!s r) w) :
    ∃ (p : Face G) (b : Fin n), Fold.Fan P r p b ∧ height P r (corner p) = 6*k ∧
        w ∈ G.neighbors b ∧ w ∉ p.val := by
  have wh : height P r (center w) = 6*k+4 := by
    have hm := height_mod P r (center w)
    simp [phase,white] at hm
    unfold level at atK; omega
  have high (f : Face G) (wf : w ∈ f.val) : height P r (corner f) = 6*k+6 := by
    have lo : ¬ height P r (corner f) ≤ 6*k := by
      intro le
      have j := (low_corner_root P r cut le).symm.trans (pure f wf)
      cases sr : s r <;> simp [sr] at j
    have a := Fold.height_of_radius P r wf
    simp [phase,white] at a
    omega
  exact fan_of_low_white P r white wh high

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.strict_white_has_fan
