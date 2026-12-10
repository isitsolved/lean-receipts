import HeZhangSphere.Branch330Shore

namespace HeZhang.FacialMap.Sphere.Branch330
open Branch600 Fold
variable {n : ℕ} {G : Map n} (P : Bipartition G)

private theorem has_face_class (X : List (List (Fin n))) (cx : CoversOnce X)
    (sub : ∀ f ∈ X, f ∈ G.faces) (v : Fin n) :
    ∃ g : Face G, g.val ∈ X ∧ v ∈ g.val := by
  obtain ⟨l,lx,vl⟩ := List.mem_flatten.mp (cx.mem_iff.mpr (List.mem_finRange v))
  exact ⟨⟨l,List.mem_toFinset.mpr (sub _ lx)⟩,lx,vl⟩

private theorem intersect_two (a d : Face G) (ad : a ≠ d) :
    (a.val.toFinset ∩ d.val.toFinset).card ≤ 2 := by
  classical
  by_cases ex : ∃ v : Fin n, v ∈ a.val ∧ v ∈ d.val
  · obtain ⟨v,va,vd⟩ := ex
    obtain ⟨e,_,edge⟩ := incident_dual_edge va vd ad
    have sub : a.val.toFinset ∩ d.val.toFinset ⊆ {src G e,dst G e} := by
      intro x hx
      obtain ⟨xa,xd⟩ := Finset.mem_inter.mp hx
      obtain ⟨q,xq,sides⟩ := incident_dual_edge (List.mem_toFinset.mp xa) (List.mem_toFinset.mp xd) ad
      have qe := sides_injective (sides.trans edge.symm)
      subst q
      rcases xq with eq|eq <;> simp [eq]
    exact (Finset.card_le_card sub).trans (by
      by_cases eq : src G e = dst G e <;> simp [eq])
  · have empty : a.val.toFinset ∩ d.val.toFinset = ∅ := Finset.eq_empty_of_forall_not_mem
      (fun v hv => ex ⟨v,by simpa using hv⟩)
    simp [empty]

private theorem missing_neighbor {X : List (List (Fin n))} (cx : CoversOnce X)
    (sub : ∀ f ∈ X, f ∈ G.faces) {c : Face G} (hex : c.val.length = 6) (outsideX : c.val ∉ X)
    (s : Face G → Bool) (b : Bool) (few : shoreCount s b X ≤ 2) :
    ∃ d : Face G, d.val ∈ X ∧ s d ≠ b ∧ ∃ e : Edge G, sides e = {c,d} := by
  classical
  by_contra! hit
  let H := Finset.univ.filter (fun g : Face G => g.val ∈ X ∧ s g = b)
  have cover (v : Fin n) (vc : v ∈ c.val) : v ∈ H.biUnion (fun d => c.val.toFinset ∩ d.val.toFinset) := by
    obtain ⟨d,dx,vd⟩ := has_face_class X cx sub v
    have ne : c ≠ d := fun e => outsideX (e.symm ▸ dx)
    obtain ⟨e,_,pair⟩ := incident_dual_edge vc vd ne
    have side : s d = b := by by_contra de; exact hit d dx de e pair
    exact Finset.mem_biUnion.mpr ⟨d,Finset.mem_filter.mpr ⟨by simp,dx,side⟩,by simp [vc,vd]⟩
  have bound := Finset.card_le_card (show c.val.toFinset ⊆ H.biUnion _ from
    fun _ hv => cover _ (List.mem_toFinset.mp hv))
  have sum := Finset.card_biUnion_le (s := H) (t := fun d => c.val.toFinset ∩ d.val.toFinset)
  have per : (∑ d ∈ H, (c.val.toFinset ∩ d.val.toFinset).card) ≤ ∑ _d ∈ H, 2 := by
    apply Finset.sum_le_sum
    intro d hd
    exact intersect_two c d (fun e => outsideX (e.symm ▸ (Finset.mem_filter.mp hd).2.1))
  rw [List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp c.property)).1,hex] at bound
  simp at per
  change H.card ≤ 2 at few
  omega

private theorem adjacent_bad_faces {c a d : Face G} (ca : c ≠ a) (ad : a ≠ d)
    {e f : Edge G} (ea : sides e = {c,a}) (ed : sides f = {c,d}) :
    ∃ x y z : Fin n, [x,y,z].Nodup ∧
      ∀ v ∈ [x,y,z], v ∈ c.val ∧ (v ∈ a.val ∨ v ∈ d.val) := by
  classical
  have neq : e ≠ f := by
    intro eq
    subst f
    have ma : a ∈ ({c,d} : Finset _) := (ea.symm.trans ed) ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp [ca.symm,ad] at ma
  have ne : src G e ≠ dst G e := unequal G e.val
  have ft : src G f ≠ dst G f := unequal G f.val
  have fresh : ∃ z, atVertex z f ∧ z ≠ src G e ∧ z ≠ dst G e := by
    by_contra! no
    have hs := or_iff_not_imp_left.mpr (no (src G f) (.inl rfl))
    have ht := or_iff_not_imp_left.mpr (no (dst G f) (.inr rfl))
    have same : f.val.val = e.val.val := by
      have ef := e.property
      have ff := f.property
      change src G e < dst G e at ef
      change src G f < dst G f at ff
      rcases hs with hs|hs <;> rcases ht with ht|ht
      · exact False.elim (ft (hs.trans ht.symm))
      · exact Prod.ext hs ht
      · exact False.elim ((lt_asymm ef) (by simpa [hs,ht] using ff))
      · exact False.elim (ft (hs.trans ht.symm))
    exact neq (Subtype.ext (Subtype.ext same.symm))
  obtain ⟨z,zf,zs,zt⟩ := fresh
  have ec : c ∈ sides e := by simp [ea]
  have ee : a ∈ sides e := by simp [ea]
  have fc : c ∈ sides f := by simp [ed]
  have fd : d ∈ sides f := by simp [ed]
  refine ⟨src G e,dst G e,z,by simp [ne,zs.symm,zt.symm],?_⟩
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl
  · exact ⟨(side_contains ec).1,.inl (side_contains ee).1⟩
  · exact ⟨(side_contains ec).2,.inl (side_contains ee).2⟩
  · rcases zf with eq|eq
    · exact ⟨eq.symm ▸ (side_contains fc).1,.inr (eq.symm ▸ (side_contains fd).1)⟩
    · exact ⟨eq.symm ▸ (side_contains fc).2,.inr (eq.symm ▸ (side_contains fd).2)⟩

/-- If every face is covered, a matchable shore with exactly one C face
cannot consist of that hexagon and just two faces of each other color. -/
theorem no_five_covered_shore {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    {f : Fin n → ℚ} {s : Face G → Bool} {k : ℚ} (b : Bool) (M : Perfect G)
    (internal : ∀ v, Strict s b v → Strict s b (M.mate v))
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = k ∧ f (dst G e) = k)
    (occ : ∀ g, s g = b → 0 < occupancyQ P f g)
    (c : Face G) (insideC : ∀ g : Face G, g.val ∈ C → (s g = b ↔ g = c)) (hex : c.val.length = 6)
    (cm : c.val ∈ C) (twoA : shoreCount s b A = 2) (twoB : shoreCount s b B = 2) : False := by
  classical
  have am (l) (ha : l ∈ A) := part.mem_iff.mp (show l ∈ A ++ B ++ C by simp [ha])
  have bm (l) (hb : l ∈ B) := part.mem_iff.mp (show l ∈ A ++ B ++ C by simp [hb])
  have cmem (l) (hc : l ∈ C) := part.mem_iff.mp (show l ∈ A ++ B ++ C by simp [hc])
  have nd := List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))
  have nA : c.val ∉ A := fun h => nd.2.2 _ (List.mem_append_left _ h) _ cm rfl
  have nB : c.val ∉ B := fun h => nd.2.2 _ (List.mem_append_right _ h) _ cm rfl
  obtain ⟨a,aa,sa,e,ea⟩ := missing_neighbor ac am hex nA s b (by omega)
  obtain ⟨d,dd,sd,e',ed⟩ := missing_neighbor bc bm hex nB s b (by omega)
  have ad : a ≠ d := fun eq => (List.pairwise_append.mp nd.1).2.2 _ aa _ dd (congrArg Subtype.val eq)
  obtain ⟨i,j,l,nodup,outer⟩ := adjacent_bad_faces (c := c) (a := a) (d := d) (fun e => nA (e.symm ▸ aa)) ad ea ed
  have allc {x : Fin n} (hx : Strict s b x) : x ∈ c.val := by
    obtain ⟨g,gc,xg⟩ := has_face_class C cc cmem x
    exact ((insideC _ gc).mp (hx _ xg)) ▸ xg
  have none {v} (hv : v ∈ [i,j,l]) : ¬Strict s b v := by
    intro strict
    rcases (outer _ hv).2 with ha|hd
    · exact sa (strict _ ha)
    · exact sd (strict _ hd)
  have small (T : Finset (Fin n)) (sub : ∀ v ∈ T, Strict s b v) : T.card ≤ 3 := by
    have dis : Disjoint T [i,j,l].toFinset := Finset.disjoint_left.mpr
      (fun x hx hz => none (List.mem_toFinset.mp hz) (sub x hx))
    have bound : (T ∪ [i,j,l].toFinset).card ≤ c.val.toFinset.card := Finset.card_le_card (by
      intro v hv
      rcases Finset.mem_union.mp hv with h|h
      · exact List.mem_toFinset.mpr (allc (sub v h))
      · exact List.mem_toFinset.mpr ((outer v (List.mem_toFinset.mp h)).1))
    rw [Finset.card_union_of_disjoint dis,List.toFinset_card_of_nodup nodup,
      List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp c.property)).1,hex] at bound
    simp at bound
    omega
  have sc : s c = b := (insideC c cm).mpr rfl
  obtain ⟨x,xc,xp,_⟩ := occupied_strict P flat c (occ c sc)
  rw [sc] at xp
  let y := M.mate x
  have yp : Strict s b y := internal x xp
  have xy : x ≠ y := by
    intro h
    have adj : y ∈ G.neighbors x := M.adjacent x
    rw [←h] at adj
    exact (G.simple x).2 adj
  have every {z : Fin n} (zp : Strict s b z) : z = x ∨ z = y := by
    apply Classical.byContradiction
    intro contra
    obtain ⟨zx,zy⟩ := not_or.mp contra
    have zM := internal z zp
    have rev (u : Fin n) : M.mate (M.mate u) = u := M.invol u
    have neX : M.mate z ≠ x := fun e => zy ((rev z).symm.trans (congrArg M.mate e))
    have neY : M.mate z ≠ y := fun e => zx ((rev z).symm.trans ((congrArg M.mate e).trans (rev x)))
    have neZ : z ≠ M.mate z := by
      intro e
      have adj := M.adjacent z
      rw [←e] at adj
      exact (G.simple z).2 adj
    have cap := small {x,y,z,M.mate z} (by
      intro v hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl|rfl|rfl <;> assumption)
    simp [xy,Ne.symm zx,Ne.symm zy,neX.symm,neY.symm,neZ] at cap
  obtain ⟨a',d',different,xa,ya,xd,yd⟩ := edge_faces (M.adjacent x)
  have choose_other : ∃ g : Face G, g ≠ c ∧ x ∈ g.val ∧ y ∈ g.val := by
    by_cases eq : a' = c
    · exact ⟨d',fun e => different (eq.trans e.symm),xd,yd⟩
    · exact ⟨a',eq,xa,ya⟩
  obtain ⟨g,gc,xg,yg⟩ := choose_other
  have notC : g.val ∉ C := fun h => gc ((insideC _ h).mp (xp _ xg))
  have gClass : g.val ∈ A ∨ g.val ∈ B := by
    simpa [notC] using part.mem_iff.mpr (List.mem_toFinset.mp g.property)
  have tooSmall (X : List (List (Fin n))) (cv : CoversOnce X) (gx : g.val ∈ X) :
      shoreCount s b X ≤ 1 := by
    have sub : Finset.univ.filter (fun q : Face G => q.val ∈ X ∧ s q = b) ⊆ {g} := by
      intro q m
      obtain ⟨qx,qb⟩ := (Finset.mem_filter.mp m).2
      obtain ⟨v,vq,vp,_⟩ := occupied_strict P flat q (occ q qb)
      rw [qb] at vp
      have vg : v ∈ g.val := by rcases every vp with eq|eq <;> simp_all
      exact Finset.mem_singleton.mpr (Subtype.ext (common_vertex_unique (cover_separates cv) qx gx vq vg))
    exact (Finset.card_le_card sub).trans_eq (Finset.card_singleton _)
  rcases gClass with ha|hb
  · have := tooSmall A ac ha; omega
  · have := tooSmall B bc hb; omega

private theorem shore_classes_bound {s : Face G → Bool} (X : List (List (Fin n))) :
    shoreCount s true X + shoreCount s false X ≤ X.length := by
  classical
  let T := Finset.univ.filter (fun g : Face G => g.val ∈ X ∧ s g = true)
  let F := Finset.univ.filter (fun g : Face G => g.val ∈ X ∧ s g = false)
  have dis : Disjoint T F := Finset.disjoint_left.mpr (fun g hg hf => by
    have a := (Finset.mem_filter.mp hg).2.2
    have b := (Finset.mem_filter.mp hf).2.2
    simp_all)
  have sub : (T ∪ F).image Subtype.val ⊆ X.toFinset := by
    intro l m
    obtain ⟨g,mg,rfl⟩ := Finset.mem_image.mp m
    rcases Finset.mem_union.mp mg with h|h <;> exact List.mem_toFinset.mpr (Finset.mem_filter.mp h).2.1
  have lim := (Finset.card_le_card sub).trans (List.toFinset_card_le X)
  rw [Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_union_of_disjoint dis] at lim
  exact lim

private theorem no_three_class_counts {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    {s : Face G → Bool} {b : Bool} {M : Perfect G} {x : Fin n}
    (xp : Strict s b x) (yp : Strict s b (M.mate x))
    (a : shoreCount s b A ≤ 1) (b' : shoreCount s b B ≤ 1) (c : shoreCount s b C ≤ 1) : False := by
  classical
  have unique (X : List (List (Fin n))) (cv : CoversOnce X) (inside : ∀ l ∈ X, l ∈ G.faces)
      (one : shoreCount s b X ≤ 1) (g : Face G) (gx : g.val ∈ X) (xg : x ∈ g.val) : M.mate x ∈ g.val := by
    obtain ⟨d,dx,yd⟩ := has_face_class X cv inside (M.mate x)
    let H := Finset.univ.filter (fun q : Face G => q.val ∈ X ∧ s q = b)
    have sub : ({g,d} : Finset _) ⊆ H := by
      intro q h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact Finset.mem_filter.mpr ⟨by simp,gx,xp _ xg⟩
      · obtain rfl := Finset.mem_singleton.mp h
        exact Finset.mem_filter.mpr ⟨by simp,dx,yp _ yd⟩
    have card := (Finset.card_le_card sub).trans one
    by_cases eq : g = d
    · exact eq.symm ▸ yd
    · simp [eq] at card
  have eq : x = M.mate x := starFaces_unique (fun g h => by
    have xg := (Finset.mem_filter.mp h).2
    refine Finset.mem_filter.mpr ⟨by simp,?_⟩
    rcases (List.mem_append.mp (part.mem_iff.mpr (List.mem_toFinset.mp g.property))) with ab|hc
    · rcases List.mem_append.mp ab with ha|hb
      · exact unique A ac (fun l h => part.mem_iff.mp (by simp [h])) a g ha xg
      · exact unique B bc (fun l h => part.mem_iff.mp (by simp [h])) b' g hb xg
    · exact unique C cc (fun l h => part.mem_iff.mp (by simp [h])) c g hc xg)
  have adj := M.adjacent x
  rw [←eq] at adj
  exact (G.simple x).2 adj

/-- For a filled regular fractional support, every matchable missed bond
uses at least five A faces over its two shores. The side containing the
overfull C hexagon requires three A faces, and its complement requires two. -/
theorem regular_matched_shore_sizes {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    {f : Fin n → ℚ} {s : Face G → Bool} {k : ℚ} (M : Perfect G)
    (internal : ∀ b v, Strict s b v → Strict s b (M.mate v))
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = k ∧ f (dst G e) = k)
    (yes : ∃ g, s g = true) (no : ∃ g, s g = false)
    (c : Face G) (cm : c.val ∈ C) (hex : c.val.length = 6)
    (occ : ∀ g, occupancyQ P f g = 1 + (if g = c then 1 else 0)) : (∀ b, 2 ≤ shoreCount s b A) ∧ 3 ≤ shoreCount s (s c) A := by
  classical
  have pos (g) : 0 < occupancyQ P f g := by rw [occ]; split_ifs <;> norm_num
  have tally := shore_counts P f c s k flat occ part ac bc cc cm
  have base (b : Bool) : 2 ≤ shoreCount s b A := by
    by_contra! small
    have eqs := tally b
    have has : ∃ g, s g = b := by cases b <;> assumption
    obtain ⟨g,sg⟩ := has
    obtain ⟨v,_,pure,_⟩ := occupied_strict P flat g (pos g)
    rw [sg] at pure
    exact no_three_class_counts part ac bc cc pure (internal _ _ pure)
      (by omega) (by omega) (by split_ifs at eqs <;> omega)
  have central : 3 ≤ shoreCount s (s c) A := by
    by_contra! small
    have atLeast := base (s c)
    have two : shoreCount s (s c) A = 2 := by omega
    have eqB := (tally (s c)).1
    have eqC : shoreCount s (s c) A = shoreCount s (s c) C + 1 := by
      simpa only [if_pos rfl] using (tally (s c)).2
    have one : shoreCount s (s c) C = 1 := by omega
    let H := Finset.univ.filter (fun g : Face G => g.val ∈ C ∧ s g = s c)
    have cIn : c ∈ H := Finset.mem_filter.mpr ⟨by simp,cm,rfl⟩
    have eq : H = {c} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr cIn)
      (by change H.card ≤ 1; exact one.le)).symm
    have insideC (g : Face G) (gc : g.val ∈ C) : s g = s c ↔ g = c := by
      have test : g ∈ H ↔ s g = s c := by simp [H,gc]
      rwa [eq,Finset.mem_singleton,iff_comm] at test
    exact no_five_covered_shore P part ac bc cc (s c) M (internal _) flat (fun g _ => pos g)
      c insideC hex cm two (by omega)
  exact ⟨base,central⟩

/-- The two matched shores together require at least five actual A faces. -/
theorem regular_matched_shore_budget {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    {f : Fin n → ℚ} {s : Face G → Bool} {k : ℚ} (M : Perfect G)
    (internal : ∀ b v, Strict s b v → Strict s b (M.mate v))
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = k ∧ f (dst G e) = k)
    (yes : ∃ g, s g = true) (no : ∃ g, s g = false)
    (c : Face G) (cm : c.val ∈ C) (hex : c.val.length = 6)
    (occ : ∀ g, occupancyQ P f g = 1 + (if g = c then 1 else 0)) : 5 ≤ A.length := by
  obtain ⟨base,central⟩ :=
    regular_matched_shore_sizes P part ac bc cc M internal flat yes no c cm hex occ
  have room := shore_classes_bound (G := G) (s := s) A
  have other := base (!s c)
  cases h : s c <;> simp [h] at central other <;> omega

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.no_five_covered_shore

#print axioms HeZhang.FacialMap.Sphere.Branch330.regular_matched_shore_budget

#print axioms HeZhang.FacialMap.Sphere.Branch330.regular_matched_shore_sizes
