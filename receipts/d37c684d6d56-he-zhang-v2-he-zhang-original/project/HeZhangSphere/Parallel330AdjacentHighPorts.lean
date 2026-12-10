import HeZhangSphere.Branch411FaceCutCharge
import HeZhangSphere.Branch411TriangleSplice

namespace HeZhang.FacialMap.Sphere.Branch330
open Site TriangleRoot Branch411
variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)

/-- Every moved endpoint of an inward strand touches an original corner
at its original band, by either face on the moved pair's common edge. -/
theorem adjacent_changed_touches_low {q : Face G} {f : Fin n → ℚ}
    (rep : FaceCutRepair P o q f) {v : Fin n} (moved : f v ≠ (triangleLevel P o v : ℚ)) :
    ∃ g : Face G, v ∈ g.val ∧ dist P o (corner g) = 6 * band P o v := by
  obtain ⟨g,t,b,w,a,_,_,which,_,_⟩ := (rep.history v).resolve_left moved
  obtain ⟨d,_,_,bd,wd,_,_⟩ := Fold.edge_faces a.across
  have h := face_wedge_corners P o a.start bd
  rw [a.source_band_height P o] at h
  rcases which with rfl|rfl
  · exact ⟨d,bd,h⟩
  · exact ⟨d,wd,h.trans (congrArg (6*·) a.flat)⟩

/-- A white vertex determines its inward rhombus's black centre.
The target is its uniquely higher incident face, and the mate is
the unique neighbour outside that target. -/
theorem adjacent_white_mate_unique {q p g t : Face G} {b d w : Fin n}
    (a : FaceInward P o q p b w) (other : FaceInward P o g t d w) : b = d := by
  classical
  obtain ⟨F,H,FH,bF,wF,bH,wH⟩ := Fold.edge_faces a.across
  have hF := face_wedge_corners P o a.start bF
  have hH := face_wedge_corners P o a.start bH
  have rp := a.rise
  have rt := other.rise
  have gq : dist P o (corner g) = dist P o (corner q) := by
    rw [a.source_band_height P o,other.source_band_height P o,a.flat,other.flat]
  have pF : p ≠ F := fun h => by rw [h,hF] at rp; omega
  have pH : p ≠ H := fun h => by rw [h,hH] at rp; omega
  have tp : t = p := by
    rcases Fold.triangle_faces a.target wF wH pF pH FH other.target with eq|eq|eq
    · exact eq
    · rw [eq,hF,←gq] at rt
      omega
    · rw [eq,hH,←gq] at rt
      omega
  subst t
  have bNot : b ∉ p.val := ((a.tips P o p).2.mpr rfl).2
  have dNot : d ∉ p.val := ((other.tips P o p).2.mpr rfl).2
  obtain ⟨L⟩ := Branch600.link_exists (G := G) w
  obtain ⟨i,pi⟩ := L.corners p a.target
  obtain ⟨j,bj⟩ := L.neighbors b (G.symmetric _ _ a.across)
  obtain ⟨l,dl⟩ := L.neighbors d (G.symmetric _ _ other.across)
  have eq {m} (no : L.nbr m ∉ p.val) : m = i := by
    by_contra diff
    exact no (pi ▸ (Fold.touch_ends ((L.touches i m).mpr (fun e => diff e.symm))).2)
  have ji := eq (bj ▸ bNot)
  have li := eq (dl ▸ dNot)
  rw [←bj,←dl,ji,li]

/-- Apart from its mate, no black neighbour of a moved white vertex
can be lowered by the same inward strand. -/
theorem adjacent_high_own_legs_fixed {r q p : Face G} {b w : Fin n} {f : Fin n → ℚ}
    (repair : FaceCutRepair P o r f) (a : FaceInward P o q p b w)
    (moved : f w ≠ (triangleLevel P o w : ℚ)) :
    ∀ x ∈ G.neighbors w, x ≠ b → f x = (triangleLevel P o x : ℚ) := by
  classical
  intro x wx xb
  by_contra changed
  have black : P.part x = false := by simpa [a.white] using P.cross _ _ wx
  obtain ⟨g,t,d,y,mv,_,_,which,_,fy⟩ := (repair.history x).resolve_left changed
  have xd : x = d := which.resolve_right (fun e => by rw [e,mv.white] at black; contradiction)
  subst d
  have dy : band P o x = band P o y := mv.flat
  have dw : band P o x = band P o w := a.whiteLegs x wx xb
  have ym : f y ≠ (triangleLevel P o y : ℚ) := by
    change f y ≠ (triangleLevel P o y : ℚ)
    rw [fy]
    intro bad
    linarith
  have yw := repair.one_white y w mv.white a.white (dy.symm.trans dw) ym moved
  subst y
  exact xb (adjacent_white_mate_unique P o mv a)

/-- The unmoved non-mate legs at a white inward port contribute two
different vertices to the strict high shore. -/
theorem adjacent_high_port_legs {q p : Face G} {b w : Fin n}
    (a : FaceInward P o q p b w) {f : Fin n → ℚ} {s : Face G → Bool}
    {k : ℕ} {c : Bool} (cut : BoundaryAt s (faceCutLevel P o f) (k+1))
    (white : P.part o = true) (pure : Strict s c w) (bandEq : band P o w = k+1)
    (fixed : ∀ x ∈ G.neighbors w, x ≠ b → f x = (triangleLevel P o x : ℚ)) :
    ∃ u v : Fin n, u ≠ v ∧ u ∈ G.neighbors w ∧ v ∈ G.neighbors w ∧
      highPart (faceCutLevel P o f) s c (k+1) u = true ∧
      highPart (faceCutLevel P o f) s c (k+1) v = true := by
  classical
  have pMem := List.mem_toFinset.mp p.property
  obtain ⟨u,v,ne,tu,tv⟩ := two_neighbors pMem a.target
  have ub : u ≠ b := by
    intro e
    subst u
    exact ((a.tips P o p).2.mpr rfl).2 (Fold.touch_ends tu).2
  have vb : v ≠ b := by
    intro e
    subst v
    exact ((a.tips P o p).2.mpr rfl).2 (Fold.touch_ends tv).2
  have wu := touch_adj pMem tu
  have wv := touch_adj pMem tv
  have hit {x : Fin n} (wx : x ∈ G.neighbors w) (nx : x ≠ b) (xp : x ∈ p.val) :
      highPart (faceCutLevel P o f) s c (k+1) x = true := by
    have black : P.part x = false := by simpa [a.white] using P.cross _ _ wx
    have xo : x ≠ o := fun eq => by rw [eq,white] at black; contradiction
    have eq : band P o x = k+1 := (a.whiteLegs x wx nx).trans bandEq
    have h : f x = (triangleLevel P o x : ℚ) := fixed x wx nx
    have high : k+1 < faceCutLevel P o f x := by
      rw [faceCutLevel,if_pos h,triangleLevel,if_neg xo]
      change k+1 < band P o x+1
      omega
    exact decide_eq_true ⟨high,pure p a.target ▸ strict_off_level cut high.ne' xp⟩
  exact ⟨u,v,ne,wu,wv,hit wu ub (Fold.touch_ends tu).2,hit wv vb (Fold.touch_ends tv).2⟩

#print axioms adjacent_changed_touches_low
#print axioms adjacent_white_mate_unique
#print axioms adjacent_high_own_legs_fixed
#print axioms adjacent_high_port_legs
end HeZhang.FacialMap.Sphere.Branch330
