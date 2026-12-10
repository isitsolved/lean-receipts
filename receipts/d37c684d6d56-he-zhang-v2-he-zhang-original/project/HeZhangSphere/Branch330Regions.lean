import HeZhangSphere.Branch330Fraction
import HeZhangSphere.Branch222Components
import HeZhangSphere.SquareAnchor

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Use the triangulation obtained by coning each primal face to its
center. Crossing a dual ridge now requires passage through a centroid. -/
inductive Spoke : Site G → Site G → Prop where
  | out {f x} : x ∈ f.val → Spoke (corner f) (center x)
  | back {f x} : x ∈ f.val → Spoke (center x) (corner f)
  | across {x y} : y ∈ G.neighbors x → Spoke (center x) (center y)

def Via (D : Site G → Prop) (a b : Site G) :=
  D a ∧ Relation.ReflTransGen (fun x y => Spoke x y ∧ D x ∧ D y) a b

private theorem flip {x y : Site G} (s : Spoke x y) : Spoke y x := by
  cases s with
  | out h => exact .back h
  | back h => exact .out h
  | across h => exact .across (G.symmetric _ _ h)

theorem via_symm {D : Site G → Prop} {x y} (a : Via D x y) : Via D y x := by
  obtain ⟨h,path⟩ := a
  induction path with
  | refl => exact ⟨h,.refl⟩
  | tail _ last ih =>
    exact ⟨last.2.2,(Relation.ReflTransGen.single ⟨flip last.1,last.2.2,last.2.1⟩).trans ih.2⟩

private theorem ends (e : Edge G) :
    src G e ∈ (left G e).val ∧ src G e ∈ (right G e).val ∧
    dst G e ∈ (left G e).val ∧ dst G e ∈ (right G e).val := by
  have a := dart_ends ((faceOf_eq G).mp (rfl : faceOf G e.val = left G e))
  have b := dart_ends ((faceOf_eq G).mp (rfl : faceOf G (reverseDart G e.val) = right G e))
  exact ⟨a.1,b.2,a.2,b.1⟩

/-- Removing all corner-to-corner shortcuts preserves strict sublevel
connectivity. A length-six ridge step can detour via either incident
centroid without increasing the length. -/
theorem spoke_low_connected {H : ℕ} {x y : Site G} (hx : height P r x < H) (hy : height P r y < H) :
    Via (fun t => height P r t < H) x y := by
  classical
  have route {v k} (path : MeshPath P (corner r) v k) (lt : k < H) :
      Via (fun t => height P r t < H) (corner r) v := by
    induction path with
    | nil => exact ⟨by simpa [root_height] using lt,.refl⟩
    | @step s k t l path st ih =>
      have pre := ih (by omega)
      have small := Nat.find_min' (mesh_reaches P r _) path
      change height P r s ≤ k at small
      have high := height_le_step r st
      have hs : height P r s < H := by omega
      have ht : height P r t < H := by omega
      refine ⟨pre.1,?_⟩
      have detour {a b : Face G} {z : Fin n} (za : z ∈ a.val) (zb : z ∈ b.val)
          (ka : height P r (corner a) ≤ k) (hb : height P r (corner b) < H)
          (bound : k+6 < H) :
          Relation.ReflTransGen (fun x y => Spoke x y ∧ height P r x < H ∧ height P r y < H)
            (corner a) (corner b) := by
        have rad := height_le_step r (MeshStep.radius (P := P) za)
        have ph : phase P (center z) ≤ 6 := by cases h : P.part z <;> simp [phase,h]
        have mid : height P r (center z) < H := by omega
        exact (Relation.ReflTransGen.single ⟨.out za,by omega,mid⟩).tail ⟨.back zb,mid,hb⟩
      cases st with
      | ridge e => exact pre.2.trans (detour (ends e).1 (ends e).2.1 small ht lt)
      | ridgeRev e => exact pre.2.trans (detour (ends e).2.1 (ends e).1 small ht lt)
      | radius h => exact pre.2.tail ⟨.out h,hs,ht⟩
      | radiusRev h => exact pre.2.tail ⟨.back h,hs,ht⟩
      | across h => exact pre.2.tail ⟨.across h,hs,ht⟩
  have a := via_symm (route (height_path P r x) hx)
  exact ⟨a.1,a.2.trans (route (height_path P r y) hy).2⟩

/-- At a two-thirds saddle the shared ridge joins the two upper corners
in the endpoint-only MeshStep graph. Both centroids of this diamond lie
at or below the threshold, so it is locally disconnected in the coned
triangulation. This is the actual oriented Edge G of the two triangles. -/
theorem two_thirds_ridge {p b w t} (h : TwoThirds P r p b w t) :
    ∃ e : Edge G, let L := corner (left G e); let R := corner (right G e)
      let H := height P r (center w)
      L ≠ R ∧ height P r L > H ∧ height P r R > H ∧
      Branch222.InRegion P (fun z => H < height P r z) L R ∧
      ¬Via (fun z => H < height P r z ∧ (z = L ∨ z = R ∨ z = center b ∨ z = center w)) L R := by
  let e := undirected (dartOf G h.across)
  have eq : e.val.val = edge b w := edge_pair _
  have shared (f : Face G) (a : src G e ∈ f.val) (c : dst G e ∈ f.val) : b ∈ f.val ∧ w ∈ f.val := by
    unfold src at a; unfold dst at c
    rw [eq] at a c; unfold edge at a c
    split at a <;> simp_all
  have ls := shared _ (ends e).1 (ends e).2.2.1
  have rs := shared _ (ends e).2.1 (ends e).2.2.2
  have lh := h.fan.2.2 _ ls.1 (fun eq => h.outside (eq ▸ ls.2))
  have rh := h.fan.2.2 _ rs.1 (fun eq => h.outside (eq ▸ rs.2))
  obtain ⟨_,k,_,pk,wh⟩ := two_thirds_trace P r h
  have bh := height_of_radius P r h.fan.2.1
  simp [phase,h.fan.1] at bh
  obtain ⟨col,proper⟩ := face_three_color G
  have diff : corner (left G e) ≠ corner (right G e) := fun z => proper e (congrArg col (Site.corner.inj z))
  refine ⟨e,diff,by omega,by omega,⟨by omega,Relation.ReflTransGen.single ⟨⟨6,.ridge e⟩,by omega,by omega⟩⟩,?_⟩
  rintro ⟨_,path⟩
  let D := fun z => height P r (center w) < height P r z ∧
    (z = corner (left G e) ∨ z = corner (right G e) ∨ z = center b ∨ z = center w)
  have stay {y} (walk : Relation.ReflTransGen (fun x y => Spoke x y ∧ D x ∧ D y) (corner (left G e)) y) :
      y = corner (left G e) := by
    induction walk with
    | refl => rfl
    | tail _ last ih =>
      obtain ⟨st,_,high,old|old|old|old⟩ := last
      · exact old
      · rw [ih,old] at st; cases st
      · rw [old] at high; omega
      · rw [old] at high; omega
  exact diff (stay path).symm

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.spoke_low_connected
#print axioms HeZhang.FacialMap.Sphere.Branch330.two_thirds_ridge
