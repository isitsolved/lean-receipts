import HeZhangSphere.FourRim

namespace HeZhang.FacialMap.Sphere.Disk
open Seam
variable {n : ℕ} {G : Map n} {A B C : List (List (Fin n))}

def inClass (X : List (List (Fin n))) (s : Finset (Face G)) := s.filter (fun f => f.val ∈ X)

theorem side_mixed {R : Fin n → Bool} {e : Edge G} (cross : e ∈ gateEdges G R)
    {f : Face G} (side : f ∈ sides e) : f ∈ mixedFaces G R :=
  Classical.byContradiction fun h => (gateEdges_iff _).mp cross (pure_same h
    (side_contains side).1 (side_contains side).2)

theorem mixed_partition {R : Fin n → Bool} (avoid : avoidsClass (G := G) R A)
    (part : (A ++ B ++ C).Perm G.faces) (s : Finset (Face G)) (within : s ⊆ mixedFaces G R) :
    (inClass B s).card + (inClass C s).card = s.card := by
  have cases {f : Face G} (hf : f ∈ s) : f.val ∈ B ∨ f.val ∈ C := by
    have mem := part.mem_iff.mpr (List.mem_toFinset.mp f.property)
    have ha : f.val ∉ A := fun h => avoided_pure avoid h (within hf)
    simpa [ha] using mem
  have sep : ∀ f ∈ B, f ∉ C := by
    have nd := part.nodup_iff.mpr (faces_nodup G)
    intro f b c
    exact (List.pairwise_append.mp nd).2.2 _ (List.mem_append_right A b) _ c rfl
  have union : inClass B s ∪ inClass C s = s := by
    ext f; simp only [inClass,Finset.mem_union,Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left,fun h => (cases h).elim
      (fun b => Or.inl ⟨h,b⟩) (fun c => Or.inr ⟨h,c⟩)⟩
  have dj : Disjoint (inClass B s) (inClass C s) := Finset.disjoint_left.2 (fun _ hb hc =>
    sep _ (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hc).2)
  rw [←Finset.card_union_of_disjoint dj,union]

/-- The four crossing edges of a bicolored four-cut form exactly a K₂,₂
on the mixed faces of the two colors. -/
theorem two_each_four {R : Fin n → Bool} (four : boundaryLength (G := G) R = 4)
    (avoid : avoidsClass (G := G) R A) (part : (A ++ B ++ C).Perm G.faces)
    (bc : CoversOnce B) (cc : CoversOnce C) :
    (inClass B (mixedFaces G R)).card = 2 ∧ (inClass C (mixedFaces G R)).card = 2 ∧
    ∀ b ∈ inClass B (mixedFaces G R), ∀ c ∈ inClass C (mixedFaces G R),
      ∃ e ∈ gateEdges G R, sides e = {b,c} := by
  classical
  let M := mixedFaces G R
  let X := inClass B M
  let Y := inClass C M
  have both (e : ↥(gateEdges G R)) : ∃ pair : ↥X × ↥Y, sides e.val = {pair.1.val,pair.2.val} := by
    let l := left G e.val
    let r := right G e.val
    have lm : l ∈ M := side_mixed e.property (Finset.mem_insert_self _ _)
    have rm : r ∈ M := side_mixed e.property (by simp [r,sides])
    obtain ⟨col,proper⟩ := face_three_color G
    have diff : l ≠ r := fun eq => proper e.val (congrArg col eq)
    have neq {Z} (cov : CoversOnce Z) (lz : l.val ∈ Z) (rz : r.val ∈ Z) : False :=
      diff (Subtype.ext (common_vertex_unique (cover_separates cov) lz rz
        (side_contains (Finset.mem_insert_self _ _ : l ∈ sides e.val)).1
        (side_contains (show r ∈ sides e.val by simp [r,sides])).1))
    have typeL : l.val ∈ B ∨ l.val ∈ C := by
      simpa [(avoid _ e.property).1,l] using part.mem_iff.mpr (List.mem_toFinset.mp l.property)
    have typeR : r.val ∈ B ∨ r.val ∈ C := by
      simpa [(avoid _ e.property).2,r] using part.mem_iff.mpr (List.mem_toFinset.mp r.property)
    rcases typeL with lb|lc <;> rcases typeR with rb|rc
    · exact False.elim (neq bc lb rb)
    · exact ⟨(⟨l,Finset.mem_filter.mpr ⟨lm,lb⟩⟩,⟨r,Finset.mem_filter.mpr ⟨rm,rc⟩⟩),rfl⟩
    · exact ⟨(⟨r,Finset.mem_filter.mpr ⟨rm,rb⟩⟩,⟨l,Finset.mem_filter.mpr ⟨lm,lc⟩⟩),Finset.pair_comm ..⟩
    · exact False.elim (neq cc lc rc)
  let p (e : ↥(gateEdges G R)) := (both e).choose
  have spec (e : ↥(gateEdges G R)) : sides e.val = {(p e).1.val,(p e).2.val} := (both e).choose_spec
  have inj : Function.Injective p := fun a b hab => Subtype.ext (sides_injective
    ((spec a).trans ((congrArg (fun t : ↥X × ↥Y => {t.1.val,t.2.val}) hab).trans (spec b).symm)))
  have le := Fintype.card_le_of_injective p inj
  simp only [Fintype.card_prod,Fintype.card_coe,gateEdges_card_eq,four] at le
  have sum : X.card + Y.card = 4 := (mixed_partition avoid part _ (Finset.Subset.refl _)).trans
    (curvature_of_four R four).1
  have small (a b : ℕ) (sum : a+b=4) (le : 4 ≤ a*b) : a=2 ∧ b=2 := by
    have bound : a ≤ 4 := by omega
    interval_cases a <;> omega
  obtain ⟨hx,hy⟩ := small _ _ sum le
  have sur := (Fintype.bijective_iff_injective_and_card p).2 ⟨inj,by
    simp [Fintype.card_prod,hx,hy,gateEdges_card_eq,four]⟩
  refine ⟨hx,hy,fun b hb c hc => ?_⟩
  obtain ⟨e,he⟩ := sur.2 (⟨b,hb⟩,⟨c,hc⟩)
  exact ⟨e.val,e.property,by rw [spec,he]⟩

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.two_each_four
