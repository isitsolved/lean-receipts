import HeZhangSphere.Branch330Profile
import HeZhangSphere.FaceRim

namespace HeZhang.FacialMap.Sphere.Branch330
variable {n : ℕ} {G : Map n}

private theorem other_face {C A B : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (cc : CoversOnce C) {f : List (Fin n)} (fc : f ∈ C) {x y} (t : Touch f x y) :
    ∃ g ∈ A ++ B, Touch g x y := by
  have fm := part.mem_iff.mp (show f ∈ A ++ B ++ C by simp [fc])
  obtain ⟨col,proper⟩ := face_three_color G
  let d := dartOf G (touch_adj fm t)
  have ne (d : Dart G) : faceOf G d ≠ faceOf G (reverseDart G d) := by
    obtain ⟨s,rfl⟩ := (orientations G).surjective d
    cases s with
    | inl e => exact fun eq => proper e (congrArg col eq)
    | inr e => exact fun eq => proper e ((congrArg col eq).symm)
  let u := faceOf G d
  let v := faceOf G (reverseDart G d)
  have ut : (x,y) ∈ darts u.val := (faceOf_eq G).mp rfl
  have vt : (y,x) ∈ darts v.val := (faceOf_eq G).mp rfl
  have choose {g : Face G} (tg : Touch g.val x y) (fg : g.val ≠ f) : ∃ k ∈ A ++ B, Touch k x y := by
    have mem := part.mem_iff.mpr (List.mem_toFinset.mp g.property)
    rcases List.mem_append.mp mem with ab|c
    · exact ⟨_,ab,tg⟩
    · exact False.elim (fg (common_vertex_unique (cover_separates cc) c fc (Fold.touch_ends tg).1 (Fold.touch_ends t).1))
  by_cases uf : u.val = f
  · exact choose (Or.inr vt) (fun vf => ne d (Subtype.ext (uf.trans vf.symm)))
  · exact choose (Or.inl ut) uf

private theorem square_lift {f : List (Fin n)} (mem : f ∈ G.faces) (sq : f.length = 4)
    (M : Perfect G) (alt : alternating M f) {x y} (dart : (x,y) ∈ darts f)
    (unused : M.mate x ≠ y) : M.mate y ∈ G.neighbors (M.mate x) := by
  obtain ⟨l,perm,dp⟩ := start_at_dart (by omega) dart
  have ll := perm.length_eq
  simp only [List.length_cons] at ll
  obtain ⟨z,w,rfl⟩ := List.length_eq_two.mp (show l.length = 2 by omega)
  have nd := perm.nodup_iff.mpr (G.facial _ mem).1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at nd
  have tx := alt x (perm.mem_iff.mp (by simp))
  have ty := alt y (perm.mem_iff.mp (by simp))
  have options (v) (h : ∃ d ∈ darts f, (d.1 = v ∧ d.2 = M.mate v) ∨ (d.2 = v ∧ d.1 = M.mate v)) :
      Touch [x,y,z,w] v (M.mate v) := by
    obtain ⟨⟨a,b⟩,hd,eq⟩ := h
    change (a = v ∧ b = _) ∨ (b = v ∧ a = _) at eq
    rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl (dp.mem_iff.mpr hd)
    · exact Or.inr (dp.mem_iff.mpr hd)
  have ax := options _ tx
  have ay := options _ ty
  have notBack : M.mate y ≠ x := fun e => unused (by rw [←e,M.invol])
  simp [Touch,darts,List.rotateLeft,List.zip] at ax ay
  have xw : M.mate x = w := by grind
  have yz : M.mate y = z := by grind
  have zw : (z,w) ∈ darts f := dp.mem_iff.mp (by simp [darts,List.rotateLeft,List.zip])
  rw [xw,yz]
  exact G.symmetric _ _ (dart_iff.mpr ⟨f,mem,zw⟩)

private theorem exhaust {x a b c : Fin n} (ha : a ∈ G.neighbors x) (hb : b ∈ G.neighbors x)
    (hc : c ∈ G.neighbors x) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) {v} (hv : v ∈ G.neighbors x) :
    v = a ∨ v = b ∨ v = c := by
  by_contra! no
  have nd : [v,a,b,c].Nodup := by simp [ab,ac,bc,no.1,no.2.1,no.2.2]
  have cap := packing_length _ (G.neighbors x) nd (by simp [hv,ha,hb,hc])
  simp [G.cubic] at cap

private abbrev I := ZMod 6

/-- Labels reconstructed from a single hexagon and the color-pair
matching. The second rim is obtained by lifting each edge around a square. -/
private structure Belt (G : Map n) where
  vertex : Bool × I ≃ Fin n
  around : ∀ s i, vertex (s,i+1) ∈ G.neighbors (vertex (s,i))
  rung : ∀ s i, vertex (!s,i) ∈ G.neighbors (vertex (s,i))

private theorem belt_of_rim (order : n = 12) (f : List (Fin n)) (mem : f ∈ G.faces)
    (hex : f.length = 6) (M : Perfect G)
    (miss : ∀ {x y}, Touch f x y → M.mate x ≠ y)
    (lift : ∀ {x y}, (x,y) ∈ darts f → M.mate y ∈ G.neighbors (M.mate x)) : Nonempty (Belt G) := by
  classical
  let t (i : I) := f[i.val]'(by have := ZMod.val_lt i; omega)
  have bound (i : I) : i.val < 6 := ZMod.val_lt _
  have ti : Function.Injective t := by
    intro i j eq
    have pair := List.pairwise_iff_getElem.mp (G.facial _ mem).1
    have := bound i
    have := bound j
    apply ZMod.val_injective
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact pair _ _ (by omega) (by omega) lt eq
    · exact pair _ _ (by omega) (by omega) lt eq.symm
  have edge (i : I) : (t i,t (i+1)) ∈ darts f := by
    have next : (i+1).val = (i.val+1)%6 := by revert i; decide
    unfold t
    rw [List.mem_iff_getElem]
    refine ⟨i.val,by rw [darts_length,hex]; exact bound _,?_⟩
    simp only [darts,List.getElem_zip]
    congr 1
    simp only [List.rotateLeft,show ¬f.length ≤ 1 by omega,if_false,
      Nat.mod_eq_of_lt (show 1 < f.length by omega)]
    by_cases le : i.val+1 < 6
    · rw [List.getElem_append_left (by simp; omega),List.getElem_drop]
      congr 1; rw [next,Nat.mod_eq_of_lt le]; omega
    · rw [List.getElem_append_right (by simp; omega),List.getElem_take]
      congr 1; rw [next,List.length_drop,hex]; have := bound i; omega
  let v : Bool × I → Fin n := fun z => if z.1 then M.mate (t z.2) else t z.2
  have cycle (s : Bool) (i : I) : v (s,i+1) ∈ G.neighbors (v (s,i)) := by
    cases s
    · exact dart_iff.mpr ⟨f,mem,edge i⟩
    · exact lift (edge i)
  have rung (s : Bool) (i : I) : v (!s,i) ∈ G.neighbors (v (s,i)) := by
    cases s
    · exact M.adjacent _
    · exact G.symmetric _ _ (M.adjacent _)
  have avoid (i : I) : M.mate (t i) ≠ t (i+1) ∧ M.mate (t i) ≠ t (i-1) := by
    have back := edge (i-1)
    simp at back
    exact ⟨miss (Or.inl (edge _)),miss (Or.inr back)⟩
  have distinct (s : Bool) (i : I) :
      v (s,i+1) ≠ v (s,i-1) ∧ v (s,i+1) ≠ v (!s,i) ∧ v (s,i-1) ≠ v (!s,i) := by
    have diff : ∀ i : I, i+1 ≠ i-1 := by decide
    have hj := (Function.LeftInverse.injective M.invol)
    cases s <;> simp only [v,Bool.not_false,Bool.not_true,if_true,if_false,Bool.false_eq_true]
    · exact ⟨fun e => diff i (ti e),(avoid i).1.symm,(avoid i).2.symm⟩
    · exact ⟨fun e => diff i (ti (hj e)),fun e => (avoid i).1 (by rw [←e,M.invol]),
        fun e => (avoid i).2 (by rw [←e,M.invol])⟩
  have surj : Function.Surjective v := by
    intro y
    have walk := G.connected [] (by simp) (v (false,0)) y (by simp) (by simp)
    induction walk with
    | start => exact ⟨_,rfl⟩
    | step _ adj _ ih =>
      obtain ⟨⟨s,i⟩,rfl⟩ := ih
      have back := cycle s (i-1)
      simp at back
      obtain ⟨ab,ac,bc⟩ := distinct s i
      rcases exhaust (cycle s i) (G.symmetric _ _ back) (rung s i) ab ac bc adj with h|h|h
      all_goals exact ⟨_,h.symm⟩
  have card : Fintype.card (Bool × I) = Fintype.card (Fin n) := by simp [I,ZMod.card,order]
  exact ⟨⟨Equiv.ofBijective v ((Fintype.bijective_iff_surjective_and_card v).mpr ⟨surj,card⟩),cycle,rung⟩⟩

private abbrev Label := Bool × I
private def plus (l : Label) : Label := (l.1,l.2+1)
private def minus (l : Label) : Label := (l.1,l.2-1)
private def across (l : Label) : Label := (!l.1,l.2)
private abbrev centers : List Label := [(false,0),(false,2),(true,4)]

private theorem neighbors (T : Belt G) (l : Label) {v} (hv : v ∈ G.neighbors (T.vertex l)) :
    v = T.vertex (plus l) ∨ v = T.vertex (minus l) ∨ v = T.vertex (across l) := by
  obtain ⟨s,i⟩ := l
  have back := T.around s (i-1)
  simp at back
  have separate : ∀ l : Label, plus l ≠ minus l ∧ plus l ≠ across l ∧ minus l ≠ across l := by decide
  obtain ⟨h,j,k⟩ := separate (s,i)
  exact exhaust (T.around s i) (G.symmetric _ _ back) (T.rung s i) (T.vertex.injective.ne h)
    (T.vertex.injective.ne j) (T.vertex.injective.ne k) hv

private def star (x : Fin n) := (G.neighbors x).map (edge x)
private theorem edge_pair_cases {x y a b : Fin n} (h : edge x y = edge a b) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  unfold edge at h; split at h <;> split at h <;> simp_all

private def forcedEdges (T : Belt G) := centers.flatMap fun l => star (G := G) (T.vertex l)

private theorem three_stars (T : Belt G) : (forcedEdges T).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro l _
    exact (G.simple _).1.map (fun _ _ h => by rcases edge_pair_cases h with h|h <;> simp_all)
  · have nd : centers.Nodup := by decide
    apply nd.imp_of_mem
    intro i j hi hj ne a ha b hb ab
    obtain ⟨u,iu,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,jv,rfl⟩ := List.mem_map.mp hb
    rcases edge_pair_cases ab with h|h
    · exact ne (T.vertex.injective h.1)
    · have far : ∀ i ∈ centers, ∀ j ∈ centers, j ≠ plus i ∧ j ≠ minus i ∧ j ≠ across i := by decide
      have adj : T.vertex j ∈ G.neighbors (T.vertex i) := h.2 ▸ iu
      rcases neighbors T i adj with e|e|e
      · exact (far i hi j hj).1 (T.vertex.injective e)
      · exact (far i hi j hj).2.1 (T.vertex.injective e)
      · exact (far i hi j hj).2.2 (T.vertex.injective e)

/-- Two agreeing neighbors determine a cubic vertex. The selected centers
fix their partners, giving a starting point for propagation around the
remaining cycle. -/
private theorem belt_forces (T : Belt G) : forcing G (forcedEdges T) := by
  intro M N given
  let ok (l : Label) := N.mate (T.vertex l) = M.mate (T.vertex l)
  have fixed (l) (hl : l ∈ centers) : ok l := given _ (List.mem_flatMap.mpr
    ⟨l,hl,List.mem_map.mpr ⟨_,M.adjacent _,rfl⟩⟩)
  have partner {l a : Label} (h : ok l) (e : M.mate (T.vertex l) = T.vertex a) : ok a := by
    change N.mate _ = M.mate _
    change N.mate _ = M.mate _ at h
    rw [←e,←h,N.invol,h,M.invol]
  have propagate (l : Label) (h :
      (ok (plus l) ∧ ok (minus l)) ∨ (ok (plus l) ∧ ok (across l)) ∨ (ok (minus l) ∧ ok (across l))) : ok l := by
    have a := neighbors T l (M.adjacent _)
    have b := neighbors T l (N.adjacent _)
    have fromM {z} (hz : ok z) (e : M.mate (T.vertex l) = T.vertex z) : ok l := by
      change N.mate _ = M.mate _ at hz ⊢
      rw [←e,M.invol] at hz
      simpa only [N.invol] using (congrArg N.mate hz).symm
    have fromN {z} (hz : ok z) (e : N.mate (T.vertex l) = T.vertex z) : ok l := by
      change N.mate _ = M.mate _ at hz ⊢
      rw [←e,N.invol] at hz
      simpa only [M.invol] using (congrArg M.mate hz).symm
    rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rcases a with a|a|a <;>
      rcases b with b|b|b <;> first | exact b.trans a.symm | exact fromM h₁ a | exact fromM h₂ a | exact fromN h₁ b | exact fromN h₂ b
  have t0 := fixed (false,0) (by decide)
  have t2 := fixed (false,2) (by decide)
  have b4 := fixed (true,4) (by decide)
  have seed := neighbors T (true,4) (M.adjacent _)
  rcases seed with e|e|e
  · have b5 : ok (true,5) := partner b4 e
    have t1 := propagate (false,1) (Or.inl ⟨t2,t0⟩)
    have t5 := propagate (false,5) (Or.inr (Or.inl ⟨t0,b5⟩))
    have t4 := propagate (false,4) (Or.inr (Or.inl ⟨t5,b4⟩))
    have t3 := propagate (false,3) (Or.inl ⟨t4,t2⟩)
    have b0 := propagate (true,0) (Or.inr (Or.inr ⟨b5,t0⟩))
    have b1 := propagate (true,1) (Or.inr (Or.inr ⟨b0,t1⟩))
    have b2 := propagate (true,2) (Or.inr (Or.inr ⟨b1,t2⟩))
    have b3 := propagate (true,3) (Or.inl ⟨b4,b2⟩)
    intro x
    obtain ⟨⟨side,i⟩,rfl⟩ := T.vertex.surjective x
    cases side <;> fin_cases i <;> assumption
  · have b3 : ok (true,3) := partner b4 e
    have t1 := propagate (false,1) (Or.inl ⟨t2,t0⟩)
    have t3 := propagate (false,3) (Or.inr (Or.inr ⟨t2,b3⟩))
    have t4 := propagate (false,4) (Or.inr (Or.inr ⟨t3,b4⟩))
    have t5 := propagate (false,5) (Or.inl ⟨t0,t4⟩)
    have b2 := propagate (true,2) (Or.inr (Or.inl ⟨b3,t2⟩))
    have b1 := propagate (true,1) (Or.inr (Or.inl ⟨b2,t1⟩))
    have b0 := propagate (true,0) (Or.inr (Or.inl ⟨b1,t0⟩))
    have b5 := propagate (true,5) (Or.inl ⟨b0,b4⟩)
    intro x
    obtain ⟨⟨side,i⟩,rfl⟩ := T.vertex.surjective x
    cases side <;> fin_cases i <;> assumption
  · have t4 : ok (false,4) := partner b4 e
    have t1 := propagate (false,1) (Or.inl ⟨t2,t0⟩)
    have t3 := propagate (false,3) (Or.inl ⟨t4,t2⟩)
    have t5 := propagate (false,5) (Or.inl ⟨t0,t4⟩)
    have b3 := propagate (true,3) (Or.inr (Or.inl ⟨b4,t3⟩))
    have b2 := propagate (true,2) (Or.inr (Or.inl ⟨b3,t2⟩))
    have b1 := propagate (true,1) (Or.inr (Or.inl ⟨b2,t1⟩))
    have b0 := propagate (true,0) (Or.inr (Or.inl ⟨b1,t0⟩))
    have b5 := propagate (true,5) (Or.inl ⟨b0,b4⟩)
    intro x
    obtain ⟨⟨side,i⟩,rfl⟩ := T.vertex.surjective x
    cases side <;> fin_cases i <;> assumption

/-- The smallest (3,3,0) quota is attained on every map with twelve
vertices. The hexagonal belt and the chosen nine edges are derived. -/
theorem twelve_vertices {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (order : n = 12) : cfSize G (2*A.length+B.length) := by
  have am (f) (hf : f ∈ A) := part.mem_iff.mp (show f ∈ A ++ B ++ C by simp [hf])
  have bm (f) (hf : f ∈ B) := part.mem_iff.mp (show f ∈ A ++ B ++ C by simp [hf])
  have cm (f) (hf : f ∈ C) := part.mem_iff.mp (show f ∈ A ++ B ++ C by simp [hf])
  have ca := color_incidence G A am ac
  have cb := color_incidence G B bm bc
  have c := color_incidence G C cm cc
  have allSq {X : List (List (Fin n))} (len : X.length = 3) (s : squares X = 3) :
      ∀ f ∈ X, f.length = 4 := by
    have eq : X.countP (fun f => f.length == 4) = X.length := s.trans len.symm
    simpa using List.countP_eq_length.mp eq
  obtain ⟨f,fc⟩ := List.length_pos_iff_exists_mem.mp (show 0 < C.length by omega)
  have hex : f.length = 6 := by
    have zero := List.countP_eq_zero.mp qc f fc
    have sizes := (G.facial f (cm _ fc)).2
    simp at zero
    omega
  obtain ⟨M,pair,alt⟩ := color_pair_matching part ac bc cc
  have miss {x y} (t : Touch f x y) : M.mate x ≠ y := by
    rintro rfl
    exact triple_impossible part ⟨(pair x).1,(pair x).2,f,fc,t⟩
  have lift {x y} (d : (x,y) ∈ darts f) : M.mate y ∈ G.neighbors (M.mate x) := by
    obtain ⟨g,hg,t⟩ := other_face part cc fc (Or.inl d)
    have gm := part.mem_iff.mp (List.mem_append_left C hg)
    have gs : g.length = 4 := (List.mem_append.mp hg).elim
      (allSq (by omega) qa g) (allSq (by omega) qb g)
    rcases t with t|t
    · exact square_lift gm gs M (alt g hg) t (miss (Or.inl d))
    · exact G.symmetric _ _ (square_lift gm gs M (alt g hg) t (miss (Or.inr d)))
  obtain ⟨T⟩ := belt_of_rim order f (cm _ fc) hex M miss lift
  refine ⟨forcedEdges T,three_stars T,?_,?_,belt_forces T⟩
  · simp [forcedEdges,centers,star,G.cubic]; omega
  · intro e he
    obtain ⟨l,_,v⟩ := List.mem_flatMap.mp he
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp v
    have ne : T.vertex l ≠ y := fun e => (G.simple _).2 (e ▸ hy)
    unfold edge
    split <;> simp_all [G.symmetric _ _ hy] <;> omega

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.twelve_vertices
