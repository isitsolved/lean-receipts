import HeZhangSphere.Branch330MainPathCStar
import HeZhangSphere.FaceRim
import HeZhangSphere.PatchContact

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n}

/-- The six real primal sectors of a C face, beginning at its unique
high white centroid. Rotating the facial list retains all old incidences. -/
structure CStarRim (P : Bipartition G) (r g : Face G) where
  w : Fin n
  x : Fin n
  u : Fin n
  z : Fin n
  v : Fin n
  y : Fin n
  face : [w,x,u,z,v,y].Perm g.val
  wx : Touch g.val w x
  xu : Touch g.val x u
  uz : Touch g.val u z
  zv : Touch g.val z v
  vy : Touch g.val v y
  yw : Touch g.val y w
  wUp : w ∈ highs P r g true
  xUp : x ∈ highs P r g false
  yUp : y ∈ highs P r g false
  uWhite : P.part u = true
  vWhite : P.part v = true
  zBlack : P.part z = false
  uLow : height P r (center u) < height P r (corner g)
  vLow : height P r (center v) < height P r (corner g)
  zLow : height P r (center z) < height P r (corner g)

def CStarRim.flip {P : Bipartition G} {r g : Face G} (R : CStarRim P r g) : CStarRim P r g where
  w := R.w
  x := R.y
  u := R.v
  z := R.z
  v := R.u
  y := R.x
  face := (List.Perm.cons _ (by
    have perm := List.reverse_perm [R.x,R.u,R.z,R.v,R.y]
    exact perm)).trans R.face
  wx := R.yw.symm
  xu := R.vy.symm
  uz := R.zv.symm
  zv := R.uz.symm
  vy := R.xu.symm
  yw := R.wx.symm
  wUp := R.wUp
  xUp := R.yUp
  yUp := R.xUp
  uWhite := R.vWhite
  vWhite := R.uWhite
  zBlack := R.zBlack
  uLow := R.vLow
  vLow := R.uLow
  zLow := R.zLow

private theorem length_four {α : Type} {l : List α} (sz : l.length = 4) :
    ∃ a b c d : α, l = [a,b,c,d] := by
  cases l with
  | nil => simp at sz
  | cons a tail =>
    obtain ⟨b,c,d,rfl⟩ := List.length_eq_three.mp (by simp at sz; omega : tail.length = 3)
    exact ⟨a,b,c,d,rfl⟩

theorem saddle_free_C_rim (P : Bipartition G) (r : Face G)
    {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (free : ∀ z : Site G, ¬Critical P r z)
    {g : Face G} (gC : g.val ∈ C) :
    Nonempty (CStarRim P r g) := by
  classical
  obtain ⟨six,w,i,j,ij,wh,ti,tj,onlyW,onlyB⟩ :=
    saddle_free_C_high_centers P r part ac bc cc qa qb qc ra sq free gC
  obtain ⟨wg,white,_⟩ := (high_mem P r).mp wh
  have fst : (darts g.val).map Prod.fst = g.val := by
    unfold darts
    apply List.map_fst_zip
    dsimp only [List.rotateLeft]
    split <;> simp <;> omega
  obtain ⟨⟨w',x⟩,wx,ew⟩ := List.mem_map.mp (fst.symm ▸ wg)
  change w' = w at ew
  subst w'
  obtain ⟨tail,face,dartsPerm⟩ := start_at_dart (by omega : 2 ≤ g.val.length) wx
  have size := face.length_eq
  simp [six] at size
  obtain ⟨u,z,v,y,rfl⟩ := length_four (by omega : tail.length = 4)
  let rim := [w,x,u,z,v,y]
  have td {a b : Fin n} (t : (a,b) ∈ darts rim) : Touch g.val a b :=
    Or.inl (dartsPerm.mem_iff.mp t)
  have wx' : Touch g.val w x := td (by simp [rim,darts,List.rotateLeft,List.zip])
  have xu : Touch g.val x u := td (by simp [rim,darts,List.rotateLeft,List.zip])
  have uz : Touch g.val u z := td (by simp [rim,darts,List.rotateLeft,List.zip])
  have zv : Touch g.val z v := td (by simp [rim,darts,List.rotateLeft,List.zip])
  have vy : Touch g.val v y := td (by simp [rim,darts,List.rotateLeft,List.zip])
  have yw : Touch g.val y w := td (by simp [rim,darts,List.rotateLeft,List.zip])
  have member {a : Fin n} (h : a ∈ rim) : a ∈ g.val := face.mem_iff.mp h
  have nodup := face.nodup_iff.mpr (G.facial _ (List.mem_toFinset.mp g.property)).1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at nodup
  have mg := List.mem_toFinset.mp g.property
  have xBlack : P.part x = false := by simp [P.cross _ _ (touch_adj mg wx'),white]
  have yBlack : P.part y = false := by simp [P.cross _ _ (touch_adj mg yw.symm),white]
  have uWhite : P.part u = true := by simp [P.cross _ _ (touch_adj mg xu),xBlack]
  have vWhite : P.part v = true := by simp [P.cross _ _ (touch_adj mg vy.symm),yBlack]
  have zBlack : P.part z = false := by simp [P.cross _ _ (touch_adj mg uz),uWhite]
  have xUp := (onlyB x).mpr (Disk.two_rim_options ti tj ij wx')
  have yUp := (onlyB y).mpr (Disk.two_rim_options ti tj ij yw.symm)
  have uLow : height P r (center u) < height P r (corner g) := by
    have ug := member (by simp [rim] : u ∈ rim)
    exact lt_of_le_of_ne (le_of_not_gt (fun hi => nodup.1.2.1
      (((onlyW u).mp ((high_mem P r).mpr ⟨ug,uWhite,hi⟩)).symm))) (radial_ne P r ug)
  have vLow : height P r (center v) < height P r (corner g) := by
    have vg := member (by simp [rim] : v ∈ rim)
    exact lt_of_le_of_ne (le_of_not_gt (fun hi => nodup.1.2.2.2.1
      (((onlyW v).mp ((high_mem P r).mpr ⟨vg,vWhite,hi⟩)).symm))) (radial_ne P r vg)
  have zLow : height P r (center z) < height P r (corner g) := by
    have zg := member (by simp [rim] : z ∈ rim)
    refine lt_of_le_of_ne (le_of_not_gt (fun hi => ?_)) (radial_ne P r zg)
    have zm := (onlyB z).mp ((high_mem P r).mpr ⟨zg,zBlack,hi⟩)
    have xm := (onlyB x).mp xUp
    have ym := (onlyB y).mp yUp
    have xy : x ≠ y := by tauto
    have zx : z ≠ x := by
      intro e
      have ex : x ≠ z := by tauto
      exact ex e.symm
    have zy : z ≠ y := by tauto
    rcases xm with xi|xj <;> rcases ym with yi|yj <;> rcases zm with zi|zj <;> aesop
  exact ⟨⟨w,x,u,z,v,y,face,wx',xu,uz,zv,vy,yw,wh,xUp,yUp,uWhite,vWhite,zBlack,uLow,vLow,zLow⟩⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.saddle_free_C_rim
