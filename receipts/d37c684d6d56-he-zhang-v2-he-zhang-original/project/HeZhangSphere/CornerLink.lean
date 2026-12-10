import HeZhangSphere.SeamHexagon

namespace HeZhang.FacialMap.Sphere
variable {n : Nat} {G : Map n}

def starFaces (x : Fin n) := Finset.univ.filter (fun f : Face G => x ∈ f.val)

theorem starFaces_card (x : Fin n) : (starFaces (G := G) x).card = 3 := by
  classical
  let S := (G.neighbors x).toFinset
  let face (v : ↥S) := faceOf G (dartOf G (List.mem_toFinset.mp v.property))
  have hd (v : ↥S) : (x,v.val) ∈ darts (face v).val := (faceOf_eq G).mp (rfl : faceOf G _ = face v)
  have fst (f : Face G) : (darts f.val).map Prod.fst = f.val := by
    rw [darts]
    apply List.map_fst_zip
    dsimp only [List.rotateLeft]; split <;> simp <;> omega
  have inj : Function.Injective face := by
    intro a b eq
    have db : (x,b.val) ∈ darts (face a).val := eq ▸ hd b
    have nd := (G.facial _ (List.mem_toFinset.mp (face a).property)).1
    rw [← fst] at nd
    exact Subtype.ext (congrArg Prod.snd (List.inj_on_of_nodup_map nd (hd a) db rfl))
  have eq : Finset.univ.image face = starFaces x := by
    ext f
    simp only [starFaces,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · rintro ⟨v,_,rfl⟩; exact (dart_ends (hd v)).1
    · intro xf
      rw [← fst] at xf
      obtain ⟨⟨v,y⟩,d,rfl⟩ := List.mem_map.mp xf
      let z : ↥(G.neighbors v).toFinset := ⟨y,List.mem_toFinset.mpr (dart_iff.mpr
        ⟨_,List.mem_toFinset.mp f.property,d⟩)⟩
      exact ⟨z,(faceOf_eq G).mpr d⟩
  rw [← eq,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe,
    List.toFinset_card_of_nodup (G.simple x).1,G.cubic]

theorem touch_two_owners {x y} {a b c : Face G} (ne : a ≠ b)
    (fa : Touch a.val x y) (fb : Touch b.val x y) (fc : Touch c.val x y) : c = a ∨ c = b := by
  let d := dartOf G (touch_adj (List.mem_toFinset.mp a.property) fa)
  have owns {f : Face G} (t : Touch f.val x y) : faceOf G d = f ∨ faceOf G (reverseDart G d) = f :=
    t.imp (fun h => (faceOf_eq G).mpr h) (fun h => (faceOf_eq G).mpr h)
  rcases owns fa with e|e <;> rcases owns fb with j|j <;> rcases owns fc with k|k <;> first | exact Or.inl (k.symm.trans e) | exact Or.inr (k.symm.trans j) | exact False.elim (ne (e.symm.trans j))

/-- Two different sectors of a cubic vertex cannot share both of their
bounding edges. A third actual sector would then have only one available
edge, contradicting the simple oriented facial cycle. -/
theorem shared_angle_unique {x y z : Fin n} {f g : Face G} (yz : y ≠ z)
    (fy : Touch f.val x y) (fz : Touch f.val x z) (gy : Touch g.val x y) (gz : Touch g.val x z) :
    f = g := by
  classical
  by_contra fg
  have other : ∃ h ∈ starFaces (G := G) x, h ∉ ({f,g} : Finset (Face G)) := by
    by_contra! no
    have le := Finset.card_le_card no
    rw [starFaces_card] at le
    simp [fg] at le
  obtain ⟨h,hx,diff⟩ := other
  have noY : ¬Touch h.val x y := fun t => diff (by simpa using touch_two_owners fg fy gy t)
  have noZ : ¬Touch h.val x z := fun t => diff (by simpa using touch_two_owners fg fz gz t)
  have hm := List.mem_toFinset.mp h.property
  obtain ⟨i,j,ij,hi,hj⟩ := two_neighbors hm (Finset.mem_filter.mp hx).2
  have nd : [i,j,y,z].Nodup := by
    simp [List.nodup_cons,ij,yz,show i ≠ y from fun e => noY (e ▸ hi),
      show i ≠ z from fun e => noZ (e ▸ hi),show j ≠ y from fun e => noY (e ▸ hj),
      show j ≠ z from fun e => noZ (e ▸ hj)]
  have le := packing_length _ (G.neighbors x) nd (by
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    exact ⟨touch_adj hm hi,touch_adj hm hj,touch_adj (List.mem_toFinset.mp f.property) fy,
      touch_adj (List.mem_toFinset.mp f.property) fz⟩)
  simp [G.cubic] at le

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.shared_angle_unique
