import HeZhangSphere.Branch330MainPathCaps

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}

/-- Two distinct corners of equal height, one in the source class A,
cannot share a lower black centroid. The actual lower third corner would
have two upper white centroids and would also have to be A. -/
theorem main_A_no_equal_low
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A)
    {a b : Face G} (aA : a.val ∈ A) (ab : a ≠ b) {x : Fin n}
    (xa : x ∈ a.val) (xb : x ∈ b.val) (black : P.part x = false)
    (low : height P r (center x) < height P r (corner a)) :
    height P r (corner a) ≠ height P r (corner b) := by
  intro eq
  obtain ⟨q,xq,qe⟩ := black_has_low_corner P r black
  have rad := height_of_radius P r xa
  simp [phase,black] at rad
  have qa : q ≠ a := by intro h; rw [h] at qe; omega
  have qb : q ≠ b := by intro h; rw [h,←eq] at qe; omega
  obtain ⟨L⟩ := link_exists (G := G) x
  obtain ⟨i,ia⟩ := L.corners a xa
  obtain ⟨j,jb⟩ := L.corners b xb
  obtain ⟨k,kq⟩ := L.corners q xq
  have ij : i ≠ j := fun h => ab (ia.symm.trans (h ▸ jb))
  have ik : i ≠ k := fun h => qa ((ia.symm.trans (h ▸ kq)).symm)
  have jk : j ≠ k := fun h => qb ((jb.symm.trans (h ▸ kq)).symm)
  have yq : L.nbr i ∈ q.val := kq ▸ (touch_ends ((L.touches k i).mpr (Ne.symm ik))).2
  have zq : L.nbr j ∈ q.val := kq ▸ (touch_ends ((L.touches k j).mpr (Ne.symm jk))).2
  have yb : L.nbr i ∈ b.val := jb ▸ (touch_ends ((L.touches j i).mpr (Ne.symm ij))).2
  have za : L.nbr j ∈ a.val := ia ▸ (touch_ends ((L.touches i j).mpr ij)).2
  have yw : P.part (L.nbr i) = true := by simp [P.cross _ _ (L.adjacent i),black]
  have zw : P.part (L.nbr j) = true := by simp [P.cross _ _ (L.adjacent j),black]
  have hy := height_of_radius P r yb
  have hz := height_of_radius P r za
  simp [phase,yw,zw] at hy hz
  have col := two_high_color P r (classColor A B) (classColor_proper part ac bc cc)
    yq zq (fun h => ij (L.nbrs h)) yw zw (by omega) (by omega)
  have qA : q.val ∈ A := main_class_A_iff.mp (col.trans (main_class_A_iff.mpr ra))
  exact qa (Subtype.ext (common_vertex_unique (cover_separates ac) qA aA xq xa))

private theorem c_high_wedge_absent
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (free : ∀ z : Site G, ¬Critical P r z)
    {g : Face G} (gC : g.val ∈ C) (x : Fin n) : ¬HighWedge P r g x := by
  intro h
  have gr : g ≠ r := fun e => (main_C_not_AB part gC).1 (e.symm ▸ ra)
  obtain ⟨p,pB,_,dest⟩ := saddle_free_destination P r part ac bc cc qa qb qc ra sq free
  have eq := ((dest g x gr h).endpoint P r (classColor A B) (classColor_proper part ac bc cc)).1
  rw [main_class_B part pB,(main_class_C_iff part).mpr gC] at eq
  exact (by decide : (1 : ZMod 3) ≠ 2) eq

/-- A C face is a hexagon with exactly one high white and two high black
centroids. Its two high black centroids are the two rim neighbors of the
high white. -/
theorem saddle_free_C_high_centers
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (free : ∀ z : Site G, ¬Critical P r z)
    {g : Face G} (gC : g.val ∈ C) :
    g.val.length = 6 ∧ ∃ (w x y : Fin n), x ≠ y ∧
      w ∈ highs P r g true ∧ Touch g.val w x ∧ Touch g.val w y ∧
      (∀ z, z ∈ highs P r g true ↔ z = w) ∧
      ∀ z, z ∈ highs P r g false ↔ z = x ∨ z = y := by
  classical
  have len := (G.facial _ (List.mem_toFinset.mp g.property)).2
  have not4 : g.val.length ≠ 4 := by
    intro e
    have cnt : 0 < squares C := List.countP_pos_iff.mpr ⟨g.val,gC,by simp [e]⟩
    omega
  have six : g.val.length = 6 := by omega
  obtain ⟨p,pB,_,slots⟩ := two_holes_of_no_integer P r part ac bc cc qa qb qc ra sq
    (fun g => Nat.lt_of_not_ge (free (corner g)))
  obtain ⟨notA,notB⟩ := main_C_not_AB part gC
  have gr : g ≠ r := fun e => notA (e.symm ▸ ra)
  have gp : g ≠ p := fun e => notB (e.symm ▸ pB)
  have reg : arity P r g = 1 := by simp [slots,gr,gp]
  have cap := caps P r g
  have posB : 0 < (highs P r g false).length := by unfold arity at reg; omega
  obtain ⟨z,zh⟩ := List.exists_mem_of_length_pos posB
  obtain ⟨zg,zb,zup⟩ := (high_mem P r).mp zh
  have posW : ∃ w, w ∈ highs P r g true := by
    exact Classical.byContradiction (fun none => by
      apply c_high_wedge_absent P r part ac bc cc qa qb qc ra sq free gC z
      refine ⟨zb,zg,zup,?_⟩
      intro w t
      have wg := (touch_ends t).2
      have white : P.part w = true := by simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp g.property) t),zb]
      have noHi : ¬height P r (corner g) < height P r (center w) :=
        fun hi => none ⟨w,(high_mem P r).mpr ⟨wg,white,hi⟩⟩
      exact lt_of_le_of_ne (le_of_not_gt noHi) (radial_ne P r wg))
  obtain ⟨w,wh⟩ := posW
  obtain ⟨wg,ww,wu⟩ := (high_mem P r).mp wh
  have onlyW (v : Fin n) : v ∈ highs P r g true ↔ v = w := by
    refine ⟨fun vh => ?_,fun e => e ▸ wh⟩
    exact Classical.byContradiction (fun neq => by
      obtain ⟨vg,vw,vu⟩ := (high_mem P r).mp vh
      have same := two_high_color P r (classColor A B) (classColor_proper part ac bc cc)
        vg wg neq vw ww vu wu
      exact notA (main_class_A_iff.mp (same.trans (main_class_A_iff.mpr ra))))
  have whiteCount : (highs P r g true).length = 1 := by
    have uniq : (highs P r g true).Nodup := (G.facial _ (List.mem_toFinset.mp g.property)).1.filter _
    have sub := packing_length _ [w] uniq (fun v hv => by simp [(onlyW v).mp hv])
    simp at sub
    have pos := List.length_pos_of_mem wh
    omega
  have blackCount : (highs P r g false).length = 2 := by
    unfold arity at reg
    omega
  obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors (List.mem_toFinset.mp g.property) wg
  have black (v : Fin n) (t : Touch g.val w v) : v ∈ highs P r g false := by
    have vn := touch_adj (List.mem_toFinset.mp g.property) t
    have vb : P.part v = false := by simp [P.cross _ _ vn,ww]
    have vg := (touch_ends t).2
    exact (high_mem P r).mpr ⟨vg,vb,white_high_black_high P r (G.symmetric _ _ vn) vb wu vg wg⟩
  have onlyB (v : Fin n) : v ∈ highs P r g false ↔ v = x ∨ v = y := by
    refine ⟨fun vh => ?_,fun h => h.elim (fun e => e ▸ black x tx) (fun e => e ▸ black y ty)⟩
    exact Classical.byContradiction (fun no => by
      have vx : v ≠ x := fun e => no (.inl e)
      have vy : v ≠ y := fun e => no (.inr e)
      have c := packing_length [v,x,y] (highs P r g false) (by simp [vx,vy,xy])
        (by simp [vh,black x tx,black y ty])
      simp [blackCount] at c)
  exact ⟨six,w,x,y,xy,wh,tx,ty,onlyW,onlyB⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.main_A_no_equal_low
#print axioms HeZhang.FacialMap.Sphere.Branch330.saddle_free_C_high_centers
