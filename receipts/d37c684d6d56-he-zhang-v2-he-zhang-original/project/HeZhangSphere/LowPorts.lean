import HeZhangSphere.LowSector

namespace HeZhang.FacialMap.Sphere.Disk
open Seam
variable {n : ℕ} {G : Map n} {A B C : List (List (Fin n))}

theorem shared_vertex_ends {e : Edge G} {f g : Face G} (ne : f ≠ g) (es : sides e = {f,g})
    {v} (vf : v ∈ f.val) (vg : v ∈ g.val) : atVertex v e := by
  obtain ⟨d,vd,eq⟩ := incident_dual_edge vf vg ne
  exact (sides_injective (eq.trans es.symm)) ▸ vd

theorem inner_endpoint {R : Fin n → Bool} {e : Edge G} (he : e ∈ gateEdges G R) :
    ∃ u : Fin n, atVertex u e ∧ R u = true ∧ ∀ v, atVertex v e → R v = true → v = u := by
  have diff := (gateEdges_iff e).mp he
  cases a : R (src G e)
  · have b : R (dst G e) = true := by cases b : R (dst G e) <;> simp_all
    exact ⟨_,Or.inr rfl,b,by rintro v (h|h) rv <;> simp_all⟩
  · have b : R (dst G e) = false := by cases b : R (dst G e) <;> simp_all
    exact ⟨_,Or.inl rfl,a,by rintro v (h|h) rv <;> simp_all⟩

theorem end_on_side {u} {e : Edge G} (inc : atVertex u e) {f : Face G} (side : f ∈ sides e) :
    u ∈ f.val := by rcases inc with h|h; exact h ▸ (side_contains side).1; exact h ▸ (side_contains side).2

theorem alternating_closed {M : Perfect G} {f : Face G} (a : alternating M f.val) {v}
    (vf : v ∈ f.val) : M.mate v ∈ f.val := by
  obtain ⟨d,hd,h|h⟩ := a v vf
  · exact h.2 ▸ (dart_ends hd).2
  · exact h.2 ▸ (dart_ends hd).1

theorem three_ports_in_owner {R : Fin n → Bool} (four : boundaryLength (G := G) R = 4)
    (avoid : avoidsClass (G := G) R A) (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    {M : Perfect G} (uses : ∀ x, ColorPair B C x (M.mate x)) (alt : ∀ f ∈ B ++ C, alternating M f)
    {f g : Face G} (fb : f ∈ inClass B (mixedFaces G R)) (gc : g ∈ inClass C (mixedFaces G R))
    (two : sectors R f = 2) (two' : sectors R g = 2) :
    ∃ q : Face G, q.val ∈ A ∧ 3 ≤ (border R M q).card := by
  obtain ⟨q,qa,contains⟩ := low_same_patch four avoid part ac bc cc fb gc two two'
  obtain ⟨e,he,es⟩ := (two_each_four four avoid part bc cc).2.2 f fb g gc
  have ne : f ≠ g := by
    intro eq
    have nd := part.nodup_iff.mpr (faces_nodup G)
    exact (List.pairwise_append.mp nd).2.2 _ (List.mem_append_right A (Finset.mem_filter.mp fb).2)
      _ (Finset.mem_filter.mp gc).2 (congrArg Subtype.val eq)
  let inside (h : Face G) := h.val.toFinset.filter (fun v => R v = true)
  let X := inside f
  let Y := inside g
  have subset : X ∪ Y ⊆ border R M q := by
    intro v hv
    have sel := Finset.mem_union.mp hv
    have live := sel.elim (fun h => (Finset.mem_filter.mp h).2) (fun h => (Finset.mem_filter.mp h).2)
    have loc : v ∈ f.val ∨ v ∈ g.val := sel.imp (fun h => List.mem_toFinset.mp (Finset.mem_filter.mp h).1)
      (fun h => List.mem_toFinset.mp (Finset.mem_filter.mp h).1)
    have vq := contains _ loc live
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr vq,live,?_⟩
    cases h : R (M.mate v)
    · rfl
    · exact False.elim (bc_exits_owner part uses qa vq (contains _ (loc.imp
        (alternating_closed (alt _ (List.mem_append_left C (Finset.mem_filter.mp fb).2)))
        (alternating_closed (alt _ (List.mem_append_right B (Finset.mem_filter.mp gc).2)))) h))
  obtain ⟨u,_,_,uniq⟩ := inner_endpoint he
  have overlap : X ∩ Y ⊆ {u} := by
    intro v h
    obtain ⟨xf,rv⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp h).1
    obtain ⟨yg,_⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp h).2
    exact Finset.mem_singleton.mpr (uniq _ (shared_vertex_ends ne es (List.mem_toFinset.mp xf)
      (List.mem_toFinset.mp yg)) rv)
  have le := Finset.card_le_card subset
  have small := Finset.card_le_card overlap
  have formula := Finset.card_union_add_card_inter X Y
  change X.card = 2 at two
  change Y.card = 2 at two'
  simp only [Finset.card_singleton] at small
  exact ⟨q,qa,by omega⟩

theorem low_shared_owner {R : Fin n → Bool} (four : boundaryLength (G := G) R = 4)
    (avoid : avoidsClass (G := G) R A) (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (low : ∀ f ∈ mixedFaces G R, sectors R f = 2) :
    ∃ q : Face G, q.val ∈ A ∧ ∀ e ∈ gateEdges G R, ∀ u, atVertex u e → R u = true → u ∈ q.val := by
  obtain ⟨nb,nc,pair⟩ := two_each_four four avoid part bc cc
  obtain ⟨c,hc⟩ := Finset.card_pos.mp (show 0 < (inClass C (mixedFaces G R)).card by omega)
  obtain ⟨q,qa,pc⟩ := low_owner avoid part ac bc cc (Finset.mem_filter.mp hc).1 (low _ (Finset.mem_filter.mp hc).1)
  have allB {b : Face G} (hb : b ∈ inClass B (mixedFaces G R)) {v} (vb : v ∈ b.val) (rv : R v = true) : v ∈ q.val := by
    obtain ⟨p,pa,bcov⟩ := low_same_patch four avoid part ac bc cc hb hc (low _ (Finset.mem_filter.mp hb).1)
      (low _ (Finset.mem_filter.mp hc).1)
    obtain ⟨e,he,es⟩ := pair b hb c hc
    obtain ⟨u,hu,ru,_⟩ := inner_endpoint he
    have uc := end_on_side hu (show c ∈ sides e by simp [es])
    have eq := common_vertex_unique (cover_separates ac) pa qa (bcov _ (Or.inr uc) ru) (pc _ uc ru)
    exact eq ▸ bcov _ (Or.inl vb) rv
  refine ⟨q,qa,fun e he u hu ru => ?_⟩
  obtain ⟨col,pr⟩ := face_three_color G
  let l := left G e
  let r := right G e
  have lm := side_mixed he (show l ∈ sides e from Finset.mem_insert_self _ _)
  have rm := side_mixed he (show r ∈ sides e by simp [r,sides])
  by_cases lb : l.val ∈ B
  · exact allB (Finset.mem_filter.mpr ⟨lm,lb⟩) (end_on_side hu (Finset.mem_insert_self _ _)) ru
  by_cases rb : r.val ∈ B
  · exact allB (Finset.mem_filter.mpr ⟨rm,rb⟩) (end_on_side hu (by simp [r,sides])) ru
  have lc : l.val ∈ C := by
    simpa [l,(avoid _ he).1,show (left G e).val ∉ B from lb]
      using part.mem_iff.mpr (List.mem_toFinset.mp l.property)
  have rc : r.val ∈ C := by
    simpa [r,(avoid _ he).2,show (right G e).val ∉ B from rb]
      using part.mem_iff.mpr (List.mem_toFinset.mp r.property)
  have eq := common_vertex_unique (cover_separates cc) lc rc (end_on_side hu (Finset.mem_insert_self _ _))
    (end_on_side hu (show r ∈ sides e by simp [r,sides]))
  exact False.elim (pr e (congrArg col (Subtype.ext eq : l = r)))

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.three_ports_in_owner
#print axioms HeZhang.FacialMap.Sphere.Disk.low_shared_owner
