import HeZhangSphere.Takeover330CompleteFan
import HeZhangSphere.Branch411Nine

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open scoped Classical
open private Branch411.same_fan_port from HeZhangSphere.Branch411Nine

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r : Face G}
variable {A B C : List (List (Fin n))}

/-- Between two flat fan corners at a positive distance from the root,
a single intervening B face cannot have a high white corner. Such a
corner would force the two fans to have the same nonroot predecessor. -/
theorem lower_short_arc_no_high_white {c c' : Face G}
    (F : CStarFrame P r c A B) (J : CStarFrame P r c' A B)
    (FH : IntegerCStarHeights F) (JH : IntegerCStarHeights J)
    (ac : CoversOnce A) (cc : CoversOnce C)
    (cC : c.val ∈ C) (c'C : c'.val ∈ C) (distinct : c ≠ c')
    {h : ℕ} (pos : 0 < h)
    (ch : height P r (corner c) = 6*(h+1))
    (c'h : height P r (corner c') = 6*(h+1))
    (fFlat : height P r (corner F.bDrop.other) = height P r (corner c))
    (jFlat : height P r (corner J.bDrop.other) = height P r (corner c'))
    (join : F.bDrop.other = J.bIn.other) :
    ∀ v ∈ F.bDrop.other.val, P.part v = true →
      ¬height P r (corner F.bDrop.other) < height P r (center v) := by
  classical
  intro w wb wWhite wHigh
  let b := F.bDrop.other
  have uz := (touch_ends F.rim.vy).1
  have vz : F.rim.v ∈ b.val := F.bDrop.yOther
  have zb := F.bDrop.xOther
  have jUb : J.rim.u ∈ b.val := by
    change J.rim.u ∈ F.bDrop.other.val
    rw [join]
    exact J.bIn.yOther
  have jUc := (touch_ends J.rim.xu).2
  have jZc := (touch_ends J.rim.uz).2
  have fZc := (touch_ends F.rim.uz).2
  have cSep {v : Fin n} (vc : v ∈ c.val) (vc' : v ∈ c'.val) : False :=
    distinct (Subtype.ext (common_vertex_unique (cover_separates cc) cC c'C vc vc'))
  have zv : F.rim.v ≠ J.rim.u := fun eq => cSep uz (eq ▸ jUc)
  have zw : F.rim.v ≠ w := fun eq => by
    have low := F.rim.vLow
    rw [eq,←fFlat] at low
    exact (not_lt_of_gt wHigh) low
  have uw : J.rim.u ≠ w := fun eq => by
    have low := J.rim.uLow
    rw [eq,←JH.bIn,←join] at low
    exact (not_lt_of_gt wHigh) low
  have lowBlack : height P r (center F.rim.z) < height P r (corner b) := fFlat.symm ▸ F.rim.zLow
  obtain ⟨x,y,xy,zx,zy⟩ := two_neighbors (List.mem_toFinset.mp b.property) zb
  obtain ⟨u,zu,uv⟩ : ∃ u, Touch b.val F.rim.z u ∧ u ≠ F.rim.v := by
    by_cases eq : x = F.rim.v
    · exact ⟨y,zy,fun e => xy (eq.trans e.symm)⟩
    · exact ⟨x,zx,eq⟩
  have ub := (touch_ends zu).2
  have adj := touch_adj (List.mem_toFinset.mp b.property) zu
  have uWhite : P.part u = true := by simp [P.cross _ _ adj,F.rim.zBlack]
  have uNotW : u ≠ w := by
    intro eq
    have bh := white_high_black_high P r adj F.rim.zBlack (eq.symm ▸ wHigh) zb ub
    exact (not_lt_of_gt bh) lowBlack
  have uEq : u = J.rim.u := by
    apply Classical.byContradiction
    intro ne
    have count := packing_length [u,F.rim.v,J.rim.u,w] (b.val.filter P.part)
      (by simp [uv,ne,uNotW,zv,zw,uw])
      (by simp [ub,vz,jUb,(show w ∈ b.val from wb),uWhite,F.rim.vWhite,J.rim.uWhite,wWhite])
    have len := face_whites P b
    have faces := (G.facial _ (List.mem_toFinset.mp b.property)).2
    simp at count
    omega
  have joinAdj : F.rim.z ∈ G.neighbors J.rim.u := by
    rw [←uEq]
    exact G.symmetric _ _ adj
  obtain ⟨q,p,qp,uq,zq,up,zp⟩ := edge_faces joinAdj
  have hB : height P r (corner b) = 6*(h+1) := fFlat.trans ch
  have small := JH.aDrop
  have jb : b ≠ J.aDrop.other := by
    intro eq
    rw [←eq] at small
    omega
  have bc' : b ≠ c' := by
    change F.bDrop.other ≠ c'
    rw [join]
    exact J.bIn.ne
  have noC (s : Face G) (zs : F.rim.z ∈ s.val) : s ≠ c' :=
    fun eq => cSep fZc (eq ▸ zs)
  have inA : F.rim.z ∈ J.aDrop.other.val := by
    have qclass := triangle_faces jUb jUc J.aDrop.xOther bc' jb J.aDrop.ne.symm uq
    have pclass := triangle_faces jUb jUc J.aDrop.xOther bc' jb J.aDrop.ne.symm up
    rcases qclass with qB|qC|qA
    · rcases pclass with pB|pC|pA
      · exact (qp (qB.trans pB.symm)).elim
      · exact (noC p zp pC).elim
      · exact pA ▸ zp
    · exact (noC q zq qC).elim
    · exact qA ▸ zq
  obtain ⟨fFan,fHeight⟩ := F.integer_flat_drop_fan FH ch fFlat
  obtain ⟨jFan,_⟩ := J.integer_flat_drop_fan JH c'h jFlat
  have same : F.aDrop.other = J.aDrop.other :=
    Subtype.ext (common_vertex_unique (cover_separates ac) F.aDropA J.aDropA fFan.2.1 inA)
  have notRoot : F.aDrop.other ≠ r := by
    intro eq
    rw [eq,root_height] at fHeight
    omega
  have sameFan : Fan P r F.aDrop.other J.rim.z := by rw [same]; exact jFan
  have zEq := Branch411.same_fan_port P r notRoot fFan sameFan
  exact cSep fZc (zEq.symm ▸ jZc)

/-- A B corner between the two cutoff fans cannot be the dropping
B side of a first-higher C star. -/
theorem lower_short_arc_no_upper_B_drop {c c' : Face G}
    (F : CStarFrame P r c A B) (J : CStarFrame P r c' A B)
    (FH : IntegerCStarHeights F) (JH : IntegerCStarHeights J)
    (ac : CoversOnce A) (cc : CoversOnce C)
    (cC : c.val ∈ C) (c'C : c'.val ∈ C) (distinct : c ≠ c')
    {h : ℕ} (pos : 0 < h)
    (ch : height P r (corner c) = 6*(h+1))
    (c'h : height P r (corner c') = 6*(h+1))
    (fFlat : height P r (corner F.bDrop.other) = height P r (corner c))
    (jFlat : height P r (corner J.bDrop.other) = height P r (corner c'))
    (join : F.bDrop.other = J.bIn.other) :
    ∀ q, height P r (corner F.bDrop.other) < height P r (corner q) →
      ∀ v ∈ q.val, v ∈ F.bDrop.other.val → P.part v = false → False := by
  intro q hi v vq vb black
  have rad := height_of_radius P r vq
  have mod := height_mod P r (corner q)
  have eq := fFlat.trans ch
  simp [phase,black] at rad mod
  have vHigh : height P r (corner F.bDrop.other) < height P r (center v) := by omega
  have noWhite := lower_short_arc_no_high_white F J FH JH ac cc cC c'C distinct
    pos ch c'h fFlat jFlat join
  have wedge : HighWedge P r F.bDrop.other v := by
    refine ⟨black,vb,vHigh,?_⟩
    intro w vw
    have wb := (touch_ends vw).2
    have wc : P.part w = true := by
      simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp F.bDrop.other.property) vw),black]
    exact lt_of_le_of_ne (Nat.le_of_not_gt (noWhite w wb wc)) (radial_ne P r wb)
  have flat := wedge_corners P r wedge vq
  omega

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.lower_short_arc_no_high_white
#print axioms HeZhang.FacialMap.Sphere.Branch330.lower_short_arc_no_upper_B_drop
