import HeZhangSphere.Branch222Profile
import HeZhangSphere.DualTriangles

namespace HeZhang.FacialMap.Sphere.Branch222
variable {n : ℕ} {G : Map n}

abbrev ClassFace (X : List (List (Fin n))) := ↥X.toFinset

def touchesClass {X Y : List (List (Fin n))} (f : ClassFace X) (g : ClassFace Y) :=
  ∃ v : Fin n, v ∈ f.val ∧ v ∈ g.val

/-- Hall's inequalities count primal vertices. The two square faces of
the class can lose at most four of the six incidences per chosen face. -/
theorem relay_hall {X Y : List (List (Fin n))} (xm : ∀ f ∈ X, f ∈ G.faces)
    (ym : ∀ g ∈ Y, g ∈ G.faces) (xc : CoversOnce X) (yc : CoversOnce Y) (quota : squares X = 2)
    (s : Finset (ClassFace X)) (t : Finset (ClassFace Y))
    (covers : ∀ f ∈ s, ∀ g : ClassFace Y, touchesClass f g → g ∈ t) : s.card ≤ t.card := by
  classical
  let V {Z : List (List (Fin n))} (g : ClassFace Z) := g.val.toFinset
  have plen {Z : List (List (Fin n))} (zm : ∀ f ∈ Z, f ∈ G.faces) (g : ClassFace Z) :
      (V g).card = g.val.length := List.toFinset_card_of_nodup (G.facial _ (zm _ (List.mem_toFinset.mp g.property))).1
  have subset : s.biUnion V ⊆ t.biUnion V := by
    intro v hv
    obtain ⟨f,fs,vf⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨g,gy,vg⟩ := List.mem_flatten.mp (yc.mem_iff.mpr (List.mem_finRange v))
    let face : ClassFace Y := ⟨g,List.mem_toFinset.mpr gy⟩
    exact Finset.mem_biUnion.mpr ⟨face,covers _ fs _ ⟨v,List.mem_toFinset.mp vf,vg⟩,List.mem_toFinset.mpr vg⟩
  have disjoint : s.toSet.PairwiseDisjoint V := by
    intro f _ g _ ne
    apply Finset.disjoint_left.mpr
    intro v vf vg
    exact ne (Subtype.ext (common_vertex_unique (cover_separates xc) (List.mem_toFinset.mp f.property)
      (List.mem_toFinset.mp g.property) (List.mem_toFinset.mp vf) (List.mem_toFinset.mp vg)))
  have area := Finset.card_le_card subset
  rw [Finset.card_biUnion disjoint] at area
  have upper (g : ClassFace Y) : (V g).card ≤ 6 := by
    rw [plen ym]; have := (G.facial _ (ym _ (List.mem_toFinset.mp g.property))).2; omega
  have cap := Finset.sum_le_sum (s := t) (fun g _ => upper g)
  have unionBound := Finset.card_biUnion_le (s := t) (t := V)
  have balance (g : ClassFace X) : (V g).card + (if g.val.length = 4 then 2 else 0) = 6 := by
    rw [plen xm]; rcases (G.facial _ (xm _ (List.mem_toFinset.mp g.property))).2 with h|h <;> simp [h]
  have sum := Finset.sum_congr (s₁ := s) rfl (fun g _ => balance g)
  rw [Finset.sum_add_distrib] at sum
  have deficiency : (s.filter (fun g => g.val.length = 4)).card ≤ 2 := by
    let Q := X.filter (fun f => f.length == 4)
    have sub : (s.filter (fun g => g.val.length = 4)).image Subtype.val ⊆ Q.toFinset := by
      intro f hf
      obtain ⟨g,h,rfl⟩ := Finset.mem_image.mp hf
      simp [Q,List.mem_toFinset.mp g.property,(Finset.mem_filter.mp h).2]
    have le := (Finset.card_le_card sub).trans (List.toFinset_card_le Q)
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at le
    exact le.trans (show Q.length ≤ 2 by simpa [Q,←List.countP_eq_length_filter,squares] using quota.le)
  simp only [←Finset.sum_filter,Finset.sum_const,smul_eq_mul] at sum cap
  omega

/-- An alternating relay crosses from a face of X to a face of Y and
returns via the old partner in X. Both classes have a single vacant face. -/
def relayStep {X Y : List (List (Fin n))} {a : ClassFace X} {b : ClassFace Y}
    (m : {x : ClassFace X // x ≠ a} ≃ {y : ClassFace Y // y ≠ b})
    (x z : ClassFace X) : Prop := ∃ hz : z ≠ a, touchesClass x (m ⟨z,hz⟩).val

theorem relay_reaches_vacancy {X Y : List (List (Fin n))} (xm : ∀ f ∈ X, f ∈ G.faces)
    (ym : ∀ g ∈ Y, g ∈ G.faces) (xc : CoversOnce X) (yc : CoversOnce Y) (quota : squares X = 2)
    (a : ClassFace X) (b : ClassFace Y) (m : {x : ClassFace X // x ≠ a} ≃ {y : ClassFace Y // y ≠ b}) :
    ∃ z, Relation.ReflTransGen (relayStep m) a z ∧ touchesClass z b := by
  classical
  by_contra! no
  let S := Finset.univ.filter (Relation.ReflTransGen (relayStep m) a)
  let T := Finset.univ.filter (fun y : ClassFace Y => ∃ hy : y ≠ b, (m.symm ⟨y,hy⟩).val ∈ S)
  have hall := relay_hall xm ym xc yc quota S T (by
    intro f fs y fy
    have reach := (Finset.mem_filter.mp fs).2
    have hy : y ≠ b := fun eq => no f reach (eq ▸ fy)
    let z := m.symm ⟨y,hy⟩
    have step : relayStep m f z.val := ⟨z.property,by simpa [z] using fy⟩
    exact Finset.mem_filter.mpr ⟨by simp,hy,Finset.mem_filter.mpr ⟨by simp,reach.tail step⟩⟩)
  have small : T.card ≤ (S.erase a).card := by
    apply Finset.card_le_card_of_injOn (fun y => if h : y ≠ b then (m.symm ⟨y,h⟩).val else a)
    · intro y yt
      obtain ⟨hy,h⟩ := (Finset.mem_filter.mp yt).2
      simp [hy,h,(m.symm ⟨y,hy⟩).property]
    · intro x hx y hy eq
      obtain ⟨bx,_⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨by',_⟩ := (Finset.mem_filter.mp hy).2
      simp only [dif_pos bx,dif_pos by'] at eq
      exact congrArg Subtype.val (m.symm.injective (Subtype.ext eq))
  have ar : a ∈ S := Finset.mem_filter.mpr ⟨by simp,.refl⟩
  exact not_le_of_gt (Finset.card_erase_lt_of_mem ar) (hall.trans small)

#print axioms relay_hall
#print axioms relay_reaches_vacancy
end HeZhang.FacialMap.Sphere.Branch222
