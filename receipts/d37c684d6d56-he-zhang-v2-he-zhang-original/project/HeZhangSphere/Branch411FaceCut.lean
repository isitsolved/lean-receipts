import HeZhangSphere.Branch411TriangleAscent
import HeZhangSphere.Branch600Six
import HeZhangSphere.ClassPatch

namespace HeZhang.FacialMap.Sphere.Branch411
open Site TriangleRoot Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)

/-- Data of a single inward strand from the integer saddle. The two
centroids of a moved rhombus have the same old band. At the starting
height the rhombus belongs to the saddle itself. -/
structure FaceCutRepair (q : Face G) (f : Fin n → ℚ) : Prop where
  binary : Branch600.Binary P f
  history : ∀ v, f v = (triangleLevel P o v : ℚ) ∨
    ∃ (g t : Face G) (b w : Fin n), FaceInward P o g t b w ∧
      dist P o (corner q) ≤ dist P o (corner g) ∧
      (dist P o (corner q) = dist P o (corner g) → g = q) ∧
      (v = b ∨ v = w) ∧
      f b = (triangleLevel P o b : ℚ)-1 ∧ f w = (triangleLevel P o w : ℚ)-1
  one_white : ∀ v w, P.part v = true → P.part w = true → band P o v = band P o w →
    f v ≠ (triangleLevel P o v : ℚ) → f w ≠ (triangleLevel P o w : ℚ) → v = w

noncomputable def faceCutLevel (f : Fin n → ℚ) (v : Fin n) :=
  if f v = (triangleLevel P o v : ℚ) then triangleLevel P o v else triangleLevel P o v - 1

private theorem rootBand : band P o o = 0 := by
  obtain ⟨a,oa⟩ := incident (G := G) o
  rw [band,at_incident_center P o oa oa]
  cases col : P.part o <;> simp [phase,col]

theorem FaceInward.source_band_height {g t b w} (mv : FaceInward P o g t b w) :
    dist P o (corner g) = 6 * band P o b := by
  have hi := mv.start.high
  have rad := triangle_radius P o mv.start.onFace
  have mod := residue P o (corner g)
  simp only [phase,mv.start.black,if_false,Bool.false_eq_true] at rad mod
  unfold band; omega

private theorem moved_positive {q g t : Face G} {b w v : Fin n} (positive : 0 < dist P o (corner q))
    (mv : FaceInward P o g t b w) (bound : dist P o (corner q) ≤ dist P o (corner g))
    (which : v = b ∨ v = w) : 0 < band P o v := by
  have ht := mv.source_band_height P o
  have eq := mv.flat
  rcases which with rfl|rfl <;> omega

variable {q : Face G} {f : Fin n → ℚ}

theorem FaceCutRepair.value (rep : FaceCutRepair P o q f) (v : Fin n) :
    f v = (triangleLevel P o v : ℚ) ∨ f v = (triangleLevel P o v : ℚ)-1 := by
  rcases rep.history v with e|⟨g,t,b,w,mv,ge,source,vw,fb,fw⟩
  · exact Or.inl e
  · exact Or.inr (vw.elim (fun h => h ▸ fb) (fun h => h ▸ fw))

theorem faceCutLevel_le (v : Fin n) : faceCutLevel P o f v ≤ triangleLevel P o v := by
  unfold faceCutLevel
  split <;> omega

theorem FaceCutRepair.cast_level (rep : FaceCutRepair P o q f)
    (positive : 0 < dist P o (corner q)) (v : Fin n) : (faceCutLevel P o f v : ℚ) = f v := by
  unfold faceCutLevel
  split
  · rename_i h; exact h.symm
  · rename_i diff
    rcases (rep.history v).resolve_left diff with ⟨g,t,b,w,mv,ge,source,vw,fb,fw⟩
    have old := moved_positive P o positive mv ge vw
    have vo : v ≠ o := fun h => (by rw [h,rootBand P o] at old; omega)
    have val : f v = (triangleLevel P o v : ℚ)-1 := vw.elim (fun h => h ▸ fb) (fun h => h ▸ fw)
    have nonzero : 1 ≤ triangleLevel P o v := by simp [triangleLevel,vo]
    rw [Nat.cast_sub nonzero,val]
    norm_num

theorem faceCutLevel_root : faceCutLevel P o f o = 0 := by
  have le := faceCutLevel_le (P := P) (o := o) (f := f) o
  simp [triangleLevel] at le
  omega

theorem FaceCutRepair.level_nonroot (rep : FaceCutRepair P o q f)
    (positive : 0 < dist P o (corner q)) {v : Fin n} (vo : v ≠ o) :
    0 < faceCutLevel P o f v := by
  unfold faceCutLevel
  split
  · simp [triangleLevel,vo]
  · rename_i diff
    rcases (rep.history v).resolve_left diff with ⟨g,t,b,w,mv,ge,source,vw,fb,fw⟩
    have old := moved_positive P o positive mv ge vw
    simpa [triangleLevel,vo,band] using old

theorem FaceCutRepair.monotone (rep : FaceCutRepair P o q f)
    (positive : 0 < dist P o (corner q)) {x y} (adj : y ∈ G.neighbors x)
    (black : P.part x = false) : faceCutLevel P o f y ≤ faceCutLevel P o f x := by
  let e := undirected (dartOf G adj)
  have l : load P f e = f x - f y := by
    have wb := P.cross _ _ adj
    unfold load src dst
    rw [show e.val.val = edge x y from edge_pair _]
    unfold edge
    split <;> simp [black,wb]
  have le : f y ≤ f x := by rcases rep.binary e with z|z <;> linarith
  rw [←rep.cast_level P o positive x,←rep.cast_level P o positive y] at le
  exact_mod_cast le

/-- Old low vertices still have short paths with all the centroids
strictly below the repaired boundary level. -/
theorem faceCut_old_low {s : Face G → Bool} {k c}
    (cut : BoundaryAt s (faceCutLevel P o f) (k+1)) (root : Strict s c o)
    {x} (hx : band P o x < k) : Strict s c x := by
  obtain ⟨a,oa,att⟩ := attains P o (center x)
  have strict (z : Fin n) (low : level P a z < k) (g : Face G) (zg : z ∈ g.val) : Strict s (s g) z := by
    apply strict_off_level cut _ zg
    have le := dist_le P o (center z) oa
    have bd : band P o z < k := by unfold band level at *; omega
    have lev := faceCutLevel_le (P := P) (o := o) (f := f) z
    by_cases zo : z = o
    · subst z
      rw [faceCutLevel_root P o]
      omega
    · rw [triangleLevel,if_neg zo] at lev
      change faceCutLevel P o f z ≤ band P o z + 1 at lev
      omega
  have len : height P a (center x) < 6*k := by unfold band at hx; omega
  have h : Strict s (s a) x := short_path_root_side_of_low P a strict (height_path P a _) len
  rwa [root a oa] at h

theorem faceCut_small_corner {s : Face G → Bool} {k c}
    (cut : BoundaryAt s (faceCutLevel P o f) (k+1)) (root : Strict s c o)
    {g : Face G} (hg : dist P o (corner g) ≤ 6*k) : s g = c := by
  obtain ⟨a,oa,att⟩ := attains P o (corner g)
  by_cases eq : g = a
  · exact eq ▸ root a oa
  obtain ⟨x,xg,lt⟩ := Fold.lower_incident_center P a eq
  have ub := dist_le P o (center x) oa
  exact faceCut_old_low P o cut root (x := x) (by unfold band; omega) g xg

/-- The only newly low vertices are an actual rhombus pair. The
two common faces of the pair have the height of its old source. -/
theorem FaceCutRepair.low_shore (rep : FaceCutRepair P o q f) {s : Face G → Bool} {k c}
    (cut : BoundaryAt s (faceCutLevel P o f) (k+1)) (root : Strict s c o)
    {x : Fin n} (low : faceCutLevel P o f x < k+1) : Strict s c x := by
  by_cases xo : x = o
  · exact xo ▸ root
  by_cases old : band P o x < k
  · exact faceCut_old_low P o cut root old
  have diff : f x ≠ (triangleLevel P o x : ℚ) := by
    intro e
    simp [faceCutLevel,e,triangleLevel,xo] at low
    unfold band at old
    omega
  have atK : band P o x = k := by
    rw [faceCutLevel,if_neg diff,triangleLevel,if_neg xo,Nat.add_sub_cancel] at low
    change band P o x < k+1 at low
    omega
  obtain ⟨g,t,b,w,mv,_,_,bw,_,_⟩ := (rep.history x).resolve_left diff
  obtain ⟨a,_,_,ba,wa,_,_⟩ := Fold.edge_faces mv.across
  have eq := face_wedge_corners P o mv.start ba
  have ht := mv.source_band_height P o
  have bwK := mv.flat
  have lowCorner : dist P o (corner a) ≤ 6*k := by
    rcases bw with rfl|rfl <;> omega
  have ar := faceCut_small_corner P o cut root lowCorner
  rcases bw with rfl|rfl
  · exact ar ▸ strict_off_level cut low.ne ba
  · exact ar ▸ strict_off_level cut low.ne wa

/-- An original white centroid can remain on the high side at its old
level only if it is the low ear of a triangular fan. -/
theorem faceCut_ordinary_fan {s : Face G → Bool} {k c}
    (cut : BoundaryAt s (faceCutLevel P o f) (k+1)) (root : Strict s c o)
    {w : Fin n} (white : P.part w = true) (wk : band P o w = k) (pure : Strict s (!c) w) :
    ∃ p b, TriangleRoot.Fan P o p b ∧ dist P o (corner p) = 6*k ∧ w ∈ G.neighbors b ∧ w ∉ p.val := by
  obtain ⟨a,oa,att⟩ := attains P o (center w)
  have wh : dist P o (center w) = 6*k+4 := by
    have mod := residue P o (center w)
    simp [phase,white] at mod
    unfold band at wk
    omega
  have high {g : Face G} (wg : w ∈ g.val) : dist P o (corner g) = 6*k+6 := by
    have gt : ¬dist P o (corner g) ≤ 6*k := by
      intro h
      have ne := (faceCut_small_corner P o cut root h).symm.trans (pure g wg)
      cases c <;> contradiction
    have up := triangle_inequality P o (MeshStep.radiusRev (P := P) wg)
    have mod := residue P o (corner g)
    simp [phase,white] at up mod
    omega
  have oldHigh (g : Face G) (wg : w ∈ g.val) : height P a (corner g) = 6*k+6 := by
    have lo := dist_le P o (corner g) oa
    have hi := height_le_step a (MeshStep.radiusRev (P := P) wg)
    simp [phase,white] at hi
    rw [high wg] at lo
    omega
  obtain ⟨p,b,fan,old,wAdj,wp⟩ := fan_of_low_white P a white (att.trans wh) oldHigh
  have le := dist_le P o (corner p) oa
  have pto := triangle_inequality P o (MeshStep.radius (P := P) fan.2.1)
  have btw := triangle_inequality P o (MeshStep.across (P := P) wAdj)
  simp [phase,fan.1] at pto btw
  have pk : dist P o (corner p) = 6*k := by omega
  refine ⟨p,b,⟨fan.1,fan.2.1,fun g bg gp => ?_⟩,pk,wAdj,wp⟩
  rw [pk]
  exact high (other_corners_shared wAdj fan.2.1 wp bg gp)

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.FaceCutRepair.low_shore
#print axioms HeZhang.FacialMap.Sphere.Branch411.faceCut_ordinary_fan
