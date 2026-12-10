import HeZhangSphere.ClassPatch

namespace HeZhang.FacialMap.Sphere.Disk
open Seam
variable {n : ℕ} {G : Map n} {A B C : List (List (Fin n))}

def border (R : Fin n → Bool) (M : Perfect G) (q : Face G) :=
  q.val.toFinset.filter (fun v => R v = true ∧ R (M.mate v) = false)

private theorem pair_low {R : Fin n → Bool} (avoid : avoidsClass (G := G) R A)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    {f : Face G} (fb : f.val ∈ B) (two : sectors R f = 2) :
    ∃ a : Face G, a.val ∈ A ∧ ∀ v ∈ f.val, R v = true → v ∈ a.val := by
  obtain ⟨M,uses,alt⟩ := color_pair_matching part ac bc cc
  let T := f.val.toFinset.filter (fun v => R v = true)
  obtain ⟨u,v,ne,eq⟩ := Finset.card_eq_two.mp (show T.card = 2 from two)
  have uin : u ∈ T := by simp [eq]
  obtain ⟨uf,ru⟩ := Finset.mem_filter.mp uin
  obtain ⟨a,ha,t⟩ := (uses u).1
  let q : Face G := ⟨a,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [ha]))⟩
  obtain ⟨ua,ma⟩ := Fold.touch_ends t
  have rm := (pure_same (avoided_pure (f := q) avoid ha) ua ma).symm.trans ru
  obtain ⟨d,hd,p⟩ := alt f.val (List.mem_append_right A fb) u (List.mem_toFinset.mp uf)
  have mf : M.mate u ∈ f.val := p.elim (fun e => e.2 ▸ (dart_ends hd).2) (fun e => e.2 ▸ (dart_ends hd).1)
  have inside : M.mate u ∈ T := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr mf,rm⟩
  have mne : M.mate u ≠ u := fun h => (G.simple u).2 (by simpa only [h] using M.adjacent u)
  have mv : M.mate u = v := by simpa [eq,mne] using inside
  refine ⟨q,ha,fun z zf rz => ?_⟩
  have inz : z ∈ T := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr zf,rz⟩
  rcases (show z = u ∨ z = v by simpa [eq] using inz) with rfl|rfl
  · exact ua
  · exact mv ▸ ma

theorem low_owner {R : Fin n → Bool} (avoid : avoidsClass (G := G) R A)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    {f : Face G} (mix : f ∈ mixedFaces G R) (two : sectors R f = 2) :
    ∃ a : Face G, a.val ∈ A ∧ ∀ v ∈ f.val, R v = true → v ∈ a.val := by
  have fa : f.val ∉ A := fun h => avoided_pure avoid h mix
  rcases (show f.val ∈ B ∨ f.val ∈ C by simpa [fa] using part.mem_iff.mpr (List.mem_toFinset.mp f.property)) with b|c
  · exact pair_low avoid part ac bc cc b two
  · have swap : (A ++ C ++ B).Perm (A ++ B ++ C) := by
      simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := C) (l₂ := B)).append_left A
    exact pair_low avoid (swap.trans part) ac cc bc c two

theorem gate_mate {R : Fin n → Bool} (avoid : avoidsClass (G := G) R A)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) {M : Perfect G}
    (uses : ∀ x, ColorPair B C x (M.mate x)) (d : Gate G R) : y d = M.mate (x d) := by
  obtain ⟨q,qa,xq⟩ := class_owner part ac (x d)
  apply external_unique part uses qa xq (adjacent G d.val)
  intro yq
  have diff := pure_same (avoided_pure avoid qa) xq yq
  change R (x d) = R (y d) at diff
  simp [x_in,y_out] at diff

theorem low_same_patch {R : Fin n → Bool} (four : boundaryLength (G := G) R = 4)
    (avoid : avoidsClass (G := G) R A) (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    {f g : Face G} (fb : f ∈ inClass B (mixedFaces G R)) (gc : g ∈ inClass C (mixedFaces G R))
    (two : sectors R f = 2) (two' : sectors R g = 2) :
    ∃ q : Face G, q.val ∈ A ∧ ∀ v, (v ∈ f.val ∨ v ∈ g.val) → R v = true → v ∈ q.val := by
  obtain ⟨q,qa,uniform⟩ := low_owner avoid part ac bc cc (Finset.mem_filter.mp fb).1 two
  obtain ⟨p,pa,pure⟩ := low_owner avoid part ac bc cc (Finset.mem_filter.mp gc).1 two'
  obtain ⟨e,he,es⟩ := (two_each_four four avoid part bc cc).2.2 f fb g gc
  have fg := side_contains (show f ∈ sides e by simp [es])
  have gh := side_contains (show g ∈ sides e by simp [es])
  have both : ∃ u, u ∈ f.val ∧ u ∈ g.val ∧ R u = true := by
    cases a : R (src G e)
    · have diff := (gateEdges_iff _).1 he
      have b : R (dst G e) = true := by cases b : R (dst G e) <;> simp_all
      exact ⟨_,fg.2,gh.2,b⟩
    · exact ⟨_,fg.1,gh.1,a⟩
  obtain ⟨u,uf,ug,ru⟩ := both
  have qp := common_vertex_unique (cover_separates ac) qa pa (uniform _ uf ru) (pure _ ug ru)
  exact ⟨q,qa,fun v h rv => h.elim (fun hf => uniform _ hf rv) (fun hg => qp ▸ pure _ hg rv)⟩

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.low_same_patch
