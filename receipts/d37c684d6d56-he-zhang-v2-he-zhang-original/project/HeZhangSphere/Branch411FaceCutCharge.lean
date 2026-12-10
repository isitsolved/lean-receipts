import HeZhangSphere.Branch411FaceCut

namespace HeZhang.FacialMap.Sphere.Branch411
open Site TriangleRoot Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)
variable {q : Face G} {f : Fin n → ℚ}

noncomputable def faceCutPlateau (f : Fin n → ℚ) (s : Face G → Bool) (c : Bool) (k : Nat) (col : Bool) :
    Finset (Fin n) := by
  classical exact Finset.univ.filter (fun v => P.part v = col ∧ faceCutLevel P o f v = k ∧ Strict s c v)

/-- Exact mass identity for a repaired high shore of a balanced cut. -/
theorem FaceCutRepair.plateau_mass (rep : FaceCutRepair P o q f)
    (positive : 0 < dist P o (corner q)) {s : Face G → Bool} {k c}
    (cut : BoundaryAt s (faceCutLevel P o f) (k+1)) (root : Strict s c o) (zero : charge P s (!c) = 0) :
    (boundaryLength (G := G) (highPart (faceCutLevel P o f) s (!c) (k+1)) : ℤ) =
      3*((faceCutPlateau P o f s (!c) (k+1) true).card -
        ((faceCutPlateau P o f s (!c) (k+1) false).card : ℤ)) := by
  classical
  let D := faceCutLevel P o f
  let R := highPart D s (!c) (k+1)
  have closed (x y) (hx : R x = true) (adj : y ∈ G.neighbors x) (hy : k+2 ≤ D y) : R y = true := by
    obtain ⟨g,_,_,xg,yg,_,_⟩ := Fold.edge_faces adj
    have sx := (of_decide_eq_true hx).2 g xg
    exact decide_eq_true ⟨hy,fun j yj => (strict_off_level cut (by omega : D y ≠ k+1)
      (f := g) yg j yj).trans sx⟩
  have mass := corrected_charge_of_order P D (fun _ _ adj black => rep.monotone P o positive adj black)
    (k+2) R s (!c) (fun _ h => (of_decide_eq_true h).1) closed
  have count (v : Bool) : ((faceCutPlateau P o f s (!c) (k+1) v).card : ℤ) =
      ∑ x : Fin n, if P.part x = v ∧ D x = k+1 ∧ Strict s (!c) x then 1 else 0 := by
    simp [faceCutPlateau,D]
  have corr : correction P s (!c) R = ((faceCutPlateau P o f s (!c) (k+1) false).card : ℤ) -
      (faceCutPlateau P o f s (!c) (k+1) true).card := by
    rw [count,count,←Finset.sum_sub_distrib]
    unfold correction
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : Strict s (!c) x
    · have ge : k+1 ≤ D x := by
        apply le_of_not_gt
        intro low
        obtain ⟨a,ax⟩ := incident (G := G) x
        have z := (rep.low_shore P o cut root low a ax).symm.trans (h a ax)
        cases c <;> simp at z
      rcases eq_or_lt_of_le ge with eq|gt
      · cases col : P.part x <;> simp [R,highPart,spin,col,h,←eq]
      · cases col : P.part x <;> simp [R,highPart,spin,col,h,gt,gt.ne']
    · simp [R,highPart,h]
  rw [zero,corr] at mass
  change (boundaryLength (G := G) R : ℤ) = _
  linarith

private theorem plateau_nonroot {s : Face G → Bool} {k c col} {v : Fin n}
    (mem : v ∈ faceCutPlateau P o f s c (k+1) col) : v ≠ o := by
  classical
  intro h
  subst v
  have atK := (Finset.mem_filter.mp mem).2.2.1
  rw [faceCutLevel_root P o] at atK
  omega

private theorem unchanged_band {s : Face G → Bool} {k c col} {v : Fin n}
    (mem : v ∈ faceCutPlateau P o f s c (k+1) col) (old : f v = (triangleLevel P o v : ℚ)) :
    band P o v = k := by
  classical
  have atK := (Finset.mem_filter.mp mem).2.2.1
  rw [faceCutLevel,if_pos old,triangleLevel,if_neg (plateau_nonroot P o mem)] at atK
  exact Nat.add_right_cancel atK

private theorem moved_band {s : Face G → Bool} {k c col} {v : Fin n}
    (mem : v ∈ faceCutPlateau P o f s c (k+1) col) (moved : f v ≠ (triangleLevel P o v : ℚ)) :
    band P o v = k+1 := by
  classical
  have atK := (Finset.mem_filter.mp mem).2.2.1
  rw [faceCutLevel,if_neg moved,triangleLevel,if_neg (plateau_nonroot P o mem),Nat.add_sub_cancel] at atK
  exact atK

/-- If the old fan ear and a new moved white are both in the plateau, the
band is exactly the saddle's first inward band. The moved black mate is
then pure because the saddle fills the one remaining face in its star. -/
theorem FaceCutRepair.plateau_companion (rep : FaceCutRepair P o q f)
    (white : P.part o = true) {i j : Face G} (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j)
    (si : i.val.length = 4) (sj : j.val.length = 4) (saddle : 2 < faceDegree P o q)
    {s : Face G → Bool} {k c} (cut : BoundaryAt s (faceCutLevel P o f) (k+1)) (root : Strict s c o)
    {v w : Fin n} (oldWhite : v ∈ faceCutPlateau P o f s (!c) (k+1) true)
    (fixed : f v = (triangleLevel P o v : ℚ)) (newWhite : w ∈ faceCutPlateau P o f s (!c) (k+1) true)
    (moved : f w ≠ (triangleLevel P o w : ℚ)) :
    (faceCutPlateau P o f s (!c) (k+1) false).Nonempty := by
  classical
  obtain ⟨vc,_,vp⟩ := (Finset.mem_filter.mp oldWhite).2
  obtain ⟨wc,wk,wp⟩ := (Finset.mem_filter.mp newWhite).2
  obtain ⟨a,u,af,ah,va,av⟩ := faceCut_ordinary_fan P o cut root vc (unchanged_band P o oldWhite fixed) vp
  obtain ⟨_,_,⟨z,wedge⟩,dead⟩ := face_saddle_geometry P o white oi oj ij si sj saddle
  obtain ⟨p,x,arrival⟩ := face_wedge_predecessor P o wedge
  have bound := last_face_band_height P o white oi oj ij si sj (arrival.lastBand P o dead) af
  obtain ⟨g,t,b,y,mv,ge,start,which,fb,fw⟩ := (rep.history w).resolve_left moved
  have wy : w = y := which.resolve_left (fun h => by rw [h,mv.start.black] at wc; contradiction)
  subst y
  have oldBand := moved_band P o newWhite moved
  have hG := mv.source_band_height P o
  have bw := mv.flat
  have rise := arrival.rise
  have first : dist P o (corner q) = dist P o (corner g) := by omega
  have gq := start first
  subst g
  have ap : dist P o (corner a) = dist P o (corner p) := by omega
  obtain ⟨rfl,rfl⟩ := one_fan_at_height P o white oi oj ij si sj af arrival.fan ap
  have vz : v = z := Fold.next_white_unique af.2.1 va arrival.across av arrival.leftOld
  have sq : s q = !c := vp q (vz.symm ▸ wedge.1)
  have side : w ∉ q.val := by
    intro wq
    have touch := Disk.facial_induced mv.across mv.start.onFace wq
    have low := mv.start.low _ touch
    have wr := triangle_radius P o mv.target
    have wrise := mv.rise
    have wl := mv.whiteLow
    simp [phase,mv.white] at wr
    omega
  have pure : Strict s (!c) b := by
    intro g bg
    by_cases gq : g = q
    · exact gq ▸ sq
    · exact wp g (other_corners_shared mv.across mv.start.onFace side bg gq)
  have bne : b ≠ o := fun eq => by
    have bc := mv.start.black
    rw [eq,white] at bc
    contradiction
  have wne := plateau_nonroot P o newWhite
  have same : f b = f w := by
    rw [fb,fw,triangleLevel,if_neg bne,triangleLevel,if_neg wne]
    change (((band P o b+1 : ℕ) : ℚ)-1) = (((band P o w+1 : ℕ) : ℚ)-1)
    rw [bw]
  have pos : 0 < dist P o (corner q) := by omega
  have bk : faceCutLevel P o f b = k+1 := by
    have d := (rep.cast_level P o pos b).trans (same.trans (rep.cast_level P o pos w).symm)
    exact (Nat.cast_injective (R := ℚ) d).trans wk
  exact ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,mv.start.black,bk,pure⟩⟩

/-- A surviving inward cut has at most three edges on the repaired
high boundary. In the only band where both white ends may occur, the
black mate compensates for the extra white contribution. -/
theorem FaceCutRepair.width_three (rep : FaceCutRepair P o q f)
    (white : P.part o = true) {i j : Face G} (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j)
    (si : i.val.length = 4) (sj : j.val.length = 4) (saddle : 2 < faceDegree P o q)
    {s : Face G → Bool} {k c} (cut : BoundaryAt s (faceCutLevel P o f) (k+1)) (root : Strict s c o)
    (zero : charge P s (!c) = 0) :
    boundaryLength (G := G) (highPart (faceCutLevel P o f) s (!c) (k+1)) ≤ 3 := by
  classical
  let W := faceCutPlateau P o f s (!c) (k+1) true
  let B := faceCutPlateau P o f s (!c) (k+1) false
  let old := W.filter (fun x => f x = (triangleLevel P o x : ℚ))
  let new := W \ old
  have inW (v) (h : v ∈ old) : v ∈ W := (Finset.mem_filter.mp h).1
  have fixed (v) (h : v ∈ old) : f v = (triangleLevel P o v : ℚ) := (Finset.mem_filter.mp h).2
  have inW' (v) (h : v ∈ new) : v ∈ W := (Finset.mem_sdiff.mp h).1
  have moved (v) (h : v ∈ new) : f v ≠ (triangleLevel P o v : ℚ) :=
    fun e => (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mpr ⟨inW' v h,e⟩)
  have oldSmall : old.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro v vm w wm
    obtain ⟨vc,_,vp⟩ := (Finset.mem_filter.mp (inW v vm)).2
    obtain ⟨wc,_,wp⟩ := (Finset.mem_filter.mp (inW w wm)).2
    obtain ⟨a,b,af,ah,bv,va⟩ := faceCut_ordinary_fan P o cut root vc (unchanged_band P o (inW v vm) (fixed v vm)) vp
    obtain ⟨t,u,tf,th,uw,wt⟩ := faceCut_ordinary_fan P o cut root wc (unchanged_band P o (inW w wm) (fixed w wm)) wp
    obtain ⟨rfl,rfl⟩ := one_fan_at_height P o white oi oj ij si sj af tf (ah.trans th.symm)
    exact Fold.next_white_unique af.2.1 bv uw va wt
  have newSmall : new.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro v vm w wm
    have vc := (Finset.mem_filter.mp (inW' v vm)).2.1
    have wc := (Finset.mem_filter.mp (inW' w wm)).2.1
    exact rep.one_white v w vc wc ((moved_band P o (inW' v vm) (moved v vm)).trans
      (moved_band P o (inW' w wm) (moved w wm)).symm) (moved v vm) (moved w wm)
  have total := Finset.card_sdiff_add_card_eq_card (show old ⊆ W from Finset.filter_subset _ _)
  change new.card+old.card = W.card at total
  have counts : W.card ≤ B.card+1 := by
    by_cases two : 1 < W.card
    · obtain ⟨v,vm⟩ := Finset.card_pos.mp (show 0 < old.card by omega)
      obtain ⟨w,wm⟩ := Finset.card_pos.mp (show 0 < new.card by omega)
      have mate : B.Nonempty := rep.plateau_companion P o white oi oj ij si sj saddle cut root
        (inW v vm) (fixed v vm) (inW' w wm) (moved w wm)
      have := Finset.card_pos.mpr mate
      omega
    · omega
  have pos : 0 < dist P o (corner q) := by
    by_contra! no
    have oq := (triangle_corner_zero P o q).mp (by omega)
    have small := root_corner_degree P o white oq
    omega
  have eq := rep.plateau_mass P o pos cut root zero
  change (boundaryLength (G := G) (highPart (faceCutLevel P o f) s (!c) (k+1)) : ℤ) =
    3*((W.card : ℤ)-(B.card : ℤ)) at eq
  omega

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.FaceCutRepair.plateau_mass
#print axioms HeZhang.FacialMap.Sphere.Branch411.FaceCutRepair.plateau_companion
#print axioms HeZhang.FacialMap.Sphere.Branch411.FaceCutRepair.width_three
