import HeZhangSphere.FourDescent
import HeZhangSphere.RimArcs

namespace HeZhang.FacialMap.Sphere.Disk
open Seam
variable {n : Nat} {G : Map n} {A B C : List (List (Fin n))}

theorem gate_pair {R : Fin n → Bool} (avoid : avoidsClass (G := G) R A)
    (part : (A ++ B ++ C).Perm G.faces) (bc : CoversOnce B) (cc : CoversOnce C)
    {e : Edge G} (he : e ∈ gateEdges G R) :
    ∃ b ∈ inClass B (mixedFaces G R), ∃ c ∈ inClass C (mixedFaces G R), sides e = {b,c} := by
  obtain ⟨col,pr⟩ := face_three_color G
  have leftM := side_mixed he (show left G e ∈ sides e by simp [sides])
  have rightM := side_mixed he (show right G e ∈ sides e by simp [sides])
  have colors (f : Face G) (ins : f ∈ sides e) : f.val ∈ B ∨ f.val ∈ C := by
    have non : f.val ∉ A := fun h => avoided_pure avoid h (side_mixed he ins)
    simpa [non] using part.mem_iff.mpr (List.mem_toFinset.mp f.property)
  have disj {X} (cov : CoversOnce X) (l : (left G e).val ∈ X) (r : (right G e).val ∈ X) : False := by
    have eq := common_vertex_unique (cover_separates cov) l r
      (side_contains (show left G e ∈ sides e by simp [sides])).1
      (side_contains (show right G e ∈ sides e by simp [sides])).1
    exact pr e (congrArg col (Subtype.ext eq))
  rcases colors _ (by simp [sides] : left G e ∈ sides e) with lb|lc <;>
    rcases colors _ (by simp [sides] : right G e ∈ sides e) with rb|rc
  · exact False.elim (disj bc lb rb)
  · exact ⟨_,Finset.mem_filter.mpr ⟨leftM,lb⟩,_,Finset.mem_filter.mpr ⟨rightM,rc⟩,rfl⟩
  · exact ⟨_,Finset.mem_filter.mpr ⟨rightM,rb⟩,_,Finset.mem_filter.mpr ⟨leftM,lc⟩,Finset.pair_comm ..⟩
  · exact False.elim (disj cc lc rc)

private theorem common_owner {R : Fin n → Bool} (four : boundaryLength (G := G) R = 4)
    (avoid : avoidsClass (G := G) R A) (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (few : ∀ b ∈ inClass B (mixedFaces G R), sectors R b = 2)
    (one : ∃ c ∈ inClass C (mixedFaces G R), sectors R c = 2) :
    ∃ q : Face G, q.val ∈ A ∧ ∀ e ∈ gateEdges G R, ∀ v, atVertex v e → R v = true → v ∈ q.val := by
  obtain ⟨c,hc,cl⟩ := one
  obtain ⟨q,qa,all⟩ := low_owner avoid part ac bc cc (Finset.mem_filter.mp hc).1 cl
  refine ⟨q,qa,fun e he v ve rv => ?_⟩
  obtain ⟨b,hb,_,_,eq⟩ := gate_pair avoid part bc cc he
  obtain ⟨p,pa,has⟩ := low_same_patch four avoid part ac bc cc hb hc (few _ hb) cl
  obtain ⟨d,hd,de⟩ := (two_each_four four avoid part bc cc).2.2 b hb c hc
  obtain ⟨w,wd,rw',_⟩ := inner_endpoint hd
  have wc := end_on_side wd (show c ∈ sides d by simp [de])
  have pq := common_vertex_unique (cover_separates ac) pa qa (has _ (Or.inr wc) rw') (all _ wc rw')
  exact pq ▸ has _ (Or.inl (end_on_side ve (show b ∈ sides e by simp [eq]))) rv

theorem few_thick_owner {R : Fin n → Bool} (four : boundaryLength (G := G) R = 4)
    (avoid : avoidsClass (G := G) R A) (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) (few : (broad (G := G) R).card ≤ 1) :
    ∃ q : Face G, q.val ∈ A ∧ ∀ e ∈ gateEdges G R, ∀ v, atVertex v e → R v = true → v ∈ q.val := by
  classical
  obtain ⟨bTwo,cTwo,_⟩ := two_each_four four avoid part bc cc
  have prof {f : Face G} (hf : f ∈ mixedFaces G R) := sector_two_or_four avoid part ac bc cc hf
  have exists_low {X : List (List (Fin n))} (sz : (inClass X (mixedFaces G R)).card = 2) :
      ∃ f ∈ inClass X (mixedFaces G R), sectors R f = 2 := by
    by_contra! h
    have sub : inClass X (mixedFaces G R) ⊆ broad R := fun f hf =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1,(prof (Finset.mem_filter.mp hf).1).resolve_left (h f hf)⟩
    have := Finset.card_le_card sub
    omega
  by_cases all : ∀ b ∈ inClass B (mixedFaces G R), sectors R b = 2
  · exact common_owner four avoid part ac bc cc all (exists_low cTwo)
  · push_neg at all
    obtain ⟨b,hb,hp⟩ := all
    have broadB : b ∈ broad R := Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hb).1,(prof (Finset.mem_filter.mp hb).1).resolve_left hp⟩
    have allC (c : Face G) (hc : c ∈ inClass C (mixedFaces G R)) : sectors R c = 2 := by
      apply (prof (Finset.mem_filter.mp hc).1).resolve_right
      intro h
      have broadC : c ∈ broad R := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1,h⟩
      have nd := part.nodup_iff.mpr (faces_nodup G)
      have ne : b ≠ c := fun h => (List.pairwise_append.mp nd).2.2 _
        (List.mem_append_right A (Finset.mem_filter.mp hb).2) _ (Finset.mem_filter.mp hc).2 (congrArg Subtype.val h)
      have sub : ({b,c} : Finset _) ⊆ broad R :=
        Finset.insert_subset broadB (Finset.singleton_subset_iff.mpr broadC)
      have contradiction := Finset.card_le_card sub
      simp [ne] at contradiction
      omega
    have swap : (A ++ C ++ B).Perm (A ++ B ++ C) := by
      simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := C) (l₂ := B)).append_left A
    exact common_owner four avoid (swap.trans part) ac cc bc allC (exists_low bTwo)

/-- A nontrivial shore of any bicolored four-cut must have at least two broad
rim faces. Four gates at the same omitted-color face would leave at most two
new gates after its removal. -/
theorem two_broad_of_large {R : Fin n → Bool} (four : boundaryLength (G := G) R = 4)
    (avoid : avoidsClass (G := G) R A) (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (large : 4 < (vertices R).card) : 2 ≤ (broad (G := G) R).card := by
  classical
  by_contra! low
  obtain ⟨M,uses,_⟩ := bc_matching part ac bc cc
  obtain ⟨q,qa,all⟩ := few_thick_owner four avoid part ac bc cc (by omega)
  have eq : border R M q = leaves M R := by
    ext v
    constructor
    · exact fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩
    · intro hit
      obtain ⟨rv,mv⟩ := (Finset.mem_filter.mp hit).2
      let d := dartOf G (M.adjacent v)
      let z : Gate G R := ⟨d,mem_crossings.mpr ⟨rv,mv⟩⟩
      have he : undirected d ∈ gateEdges G R := Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (all _ he v (dart_incident d).1 rv),rv,mv⟩
  have card : (border R M q).card = 4 := (congrArg Finset.card eq).trans ((leaves_count avoid part ac uses).trans four)
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (border R M q).card by omega)
  obtain ⟨qv,rv,_⟩ := Finset.mem_filter.mp hv
  have inq : v ∈ q.val := List.mem_toFinset.mp qv
  have full u (hu : u ∈ q.val) := (pure_same (avoided_pure avoid qa) hu inq).trans rv
  have per := peel_perimeter avoid part ac uses qa full
  let T := peel R q
  change boundaryLength (G := G) T + 2*(border R M q).card = _ at per
  have out : T v = false := by simp [T,peel,inq]
  have len := (G.facial _ (List.mem_toFinset.mp q.property)).2
  have p : boundaryLength (G := G) T ≤ 2 := by omega
  have empty (u : Fin n) : T u = false := by
    cases z : T u
    · rfl
    · have := at_least_three_crossings (G := G) T ⟨u,z⟩ ⟨v,out⟩
      omega
  have p0 : boundaryLength (G := G) T = 0 := by simp [boundaryLength,empty]
  have sz := partition_peel full
  have s0 : (vertices T).card = 0 := by simp [vertices,empty]
  change (vertices R).card = q.val.length + (vertices T).card at sz
  omega

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.two_broad_of_large
