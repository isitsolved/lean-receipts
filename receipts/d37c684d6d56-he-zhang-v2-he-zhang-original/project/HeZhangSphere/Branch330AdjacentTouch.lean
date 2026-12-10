import HeZhangSphere.Branch330Adjacent
import HeZhangSphere.Branch330SmallShore
import HeZhangSphere.Branch330MatchedBond
import HeZhangSphere.Branch330EndBands
import HeZhangSphere.Branch600Six

namespace HeZhang.FacialMap.Sphere.Branch330
open TriangleRoot Branch411 Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)

private theorem triangle_occ (g : Face G) :
    occupancyQ P (fun v => (triangleLevel P o v : ℚ)) g = (faceValue P o g.val : ℚ) := by
  have value (v : Fin n) : signedValue P (fun v => (triangleLevel P o v : ℚ)) v = (faceSigned P o v : ℚ) := by
    cases col : P.part v <;> simp [signedValue,faceSigned,col]
  have cast (vs : List (Fin n)) : (vs.map (fun v => (faceSigned P o v : ℚ))).sum =
      ((vs.map (faceSigned P o)).sum : ℚ) := by
    induction vs with
    | nil => simp
    | cons _ _ ih => simp [ih]
  unfold occupancyQ faceValue
  rw [List.map_congr_left (fun v _ => value v)]
  exact cast _

/-- If the regular adjacent-root profile has two touching flat faces, one
in each large class, a single anchor gives an exact completely forcing
support. The only remaining short-cut pattern would be a matched five-face
shore around the third face at that anchor. -/
theorem adjacent_touching_holes {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (white : P.part o = true) {i j : Face G} (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j)
    (si : i.val.length = 4) (sj : j.val.length = 4) {a b : Face G}
    (aa : a.val ∈ A) (bb : b.val ∈ B) (reg : ∀ g, faceDegree P o g ≤ 2)
    (holes : ∀ g, flatFace P o g ↔ g = a ∨ g = b)
    {x : Fin n} (xa : x ∈ a.val) (xb : x ∈ b.val) :
    cfSize G (2*A.length+B.length) := by
  classical
  let f (v : Fin n) : ℚ := triangleLevel P o v
  let F := anchorPotential P f x
  let U := supp P F
  have bin : Binary P f := by
    intro e
    rw [show load P f e = _ from unit_load P o white e]
    split <;> simp
  have nd := List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))
  have noAB {l} (lb : l ∈ B) : l ∉ A := fun la => (List.pairwise_append.mp nd.1).2.2 _ la _ lb rfl
  have ab : a ≠ b := fun e => noAB bb (e ▸ aa)
  have orig (g : Face G) : occupancyQ P f g = if g = a ∨ g = b then 0 else 1 := by
    rw [show occupancyQ P f g = _ from triangle_occ P o g]
    have degree := degree_signed P o white g
    change (faceDegree P o g : ℤ) = 2*faceValue P o g.val at degree
    have upper : (faceDegree P o g : ℤ) ≤ 2 := by exact_mod_cast (reg g)
    have lower : 0 ≤ (faceDegree P o g : ℤ) := by positivity
    by_cases e : g = a ∨ g = b
    · have flat := (flat_value P o white g).mp ((holes g).mpr e)
      simp [e,flat]
    · have nonzero : faceValue P o g.val ≠ 0 := fun h => e ((holes g).mp ((flat_value P o white g).mpr h))
      have eq : faceValue P o g.val = 1 := by omega
      simp [e,eq]
  have empty (e : Edge G) (xe : atVertex x e) : load P f e = 0 :=
    empty_star_of_two_holes P xa xb ab bin (by simp [orig]) (by simp [orig]) xe
  obtain ⟨unit,inc⟩ := Branch222.fill_triangle P f bin x empty
  have full (e : Edge G) (xe : atVertex x e) : load P F e = 1 := by
    simp [F,anchor_load,xe,empty e xe]
  obtain ⟨l,lc,xl⟩ := List.mem_flatten.mp (cc.mem_iff.mpr (List.mem_finRange x))
  let c : Face G := ⟨l,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [lc]))⟩
  have cm : c.val ∈ C := lc
  have xc : x ∈ c.val := xl
  have ca : c ≠ a := fun eq => nd.2.2 _ (List.mem_append_left _ aa) _ cm (congrArg Subtype.val eq.symm)
  have cb : c ≠ b := fun eq => nd.2.2 _ (List.mem_append_right _ bb) _ cm (congrArg Subtype.val eq.symm)
  have hex : c.val.length = 6 := by
    have len := (G.facial _ (List.mem_toFinset.mp c.property)).2
    have pos : c.val.length ≠ 4 := by
      intro h
      have p : 0 < squares C := List.countP_pos_iff.mpr ⟨_,cm,by simp [h]⟩
      omega
    omega
  have covered (g : Face G) : 0 < occupancyQ P F g := by
    rw [show occupancyQ P F g = _ from Branch222.anchor_occupancy P f x g,orig]
    by_cases hit : g = a ∨ g = b
    · rcases hit with rfl|rfl <;> simp [xa,xb]
    · simp [hit]; split_ifs <;> norm_num
  have cost : U.card = 2*A.length+B.length := by
    have holeA : faceHoles P o A = 1 := by
      let pred (l : List (Fin n)) := faceValue P o l == 0
      have list : A.filter pred = [a.val] := by
        apply List.Perm.eq_singleton
        apply (List.perm_ext_iff_of_nodup ((List.pairwise_append.mp nd.1).1.filter pred) (by simp)).mpr
        intro l
        rw [List.mem_filter,List.mem_singleton]
        constructor
        · rintro ⟨la,zero⟩
          let g : Face G := ⟨l,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [la]))⟩
          have zg := (flat_value P o white g).mpr (by simpa [pred,g] using zero)
          rcases (holes g).mp zg with e|e
          · exact congrArg Subtype.val e
          · exact False.elim (noAB bb (e ▸ la))
        · rintro rfl
          exact ⟨aa,by simpa [pred] using (flat_value P o white a).mp ((holes a).mpr (.inl rfl))⟩
      unfold faceHoles
      rw [List.countP_eq_length_filter,show A.filter (fun l => faceValue P o l == 0) = _ from list]
      rfl
    have excA : faceExcess P o A = 0 := by
      have per (l) (la : l ∈ A) : max 0 (faceValue P o l - 1) = 0 := by
        let g : Face G := ⟨l,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [la]))⟩
        have eq := degree_signed P o white g
        change (faceDegree P o g : ℤ) = 2*faceValue P o l at eq
        have cap := reg g
        omega
      unfold faceExcess
      rw [List.map_congr_left (g := fun _ => (0 : ℤ)) per]
      simp [List.map_const']
    have mass := triangle_mass P o white A ac (fun g h => part.mem_iff.mp (by simp [h]))
    rw [holeA,excA] at mass
    have ia := color_incidence G A (fun g gm => part.mem_iff.mp (by simp [gm])) ac
    have ib := color_incidence G B (fun g gm => part.mem_iff.mp (by simp [gm])) bc
    change U.card = (TriangleRoot.support P o).card + 3 at inc
    omega
  have force : forcing G (primalEdges G U) := by
    apply Classical.byContradiction
    intro failure
    change ¬forcing G (primalEdges G (supp P F)) at failure
    change Binary P F at unit
    have nn (e : Edge G) : 0 ≤ load P F e := by rcases unit e with h|h <;> rw [h] <;> norm_num
    obtain ⟨M,s,k,yes,no,_,_,bound,zero,matched⟩ := matched_level_bond P F nn failure
    have clear {e : Edge G} (he : s (left G e) ≠ s (right G e)) : ¬atVertex x e := by
      intro xe
      have one := full e xe
      obtain ⟨q,v⟩ := bound e he
      simp [load,q,v] at one
    have old (e : Edge G) (he : s (left G e) ≠ s (right G e)) : f (src G e) = k ∧ f (dst G e) = k := by
      have s1 : src G e ≠ x := fun eq => clear he (.inl eq)
      have s2 : dst G e ≠ x := fun eq => clear he (.inr eq)
      simpa [F,anchorPotential,s1,s2] using bound e he
    obtain ⟨e,diff⟩ : ∃ e : Edge G, s (left G e) ≠ s (right G e) := by
      by_contra! same
      obtain ⟨i,si⟩ := yes
      obtain ⟨j,sj⟩ := no
      have eq := dual_connected G s same i j
      simp [si,sj] at eq
    let K := triangleLevel P o (src G e)
    have oldLevel : BoundaryAt s (triangleLevel P o) K := fun e' he =>
      ⟨Nat.cast_injective (R := ℚ) ((old e' he).1.trans (old e diff).1.symm),
        Nat.cast_injective (R := ℚ) ((old e' he).2.trans (old e diff).1.symm)⟩
    have Kpos : K ≠ 0 := by
      intro z
      have atO {v} (hv : triangleLevel P o v = 0) : v = o := by by_contra h; simp [triangleLevel,h] at hv
      exact unequal G e.val ((atO ((oldLevel e diff).1.trans z)).trans (atO ((oldLevel e diff).2.trans z)).symm)
    obtain ⟨h,hk⟩ := Nat.exists_eq_succ_of_ne_zero Kpos
    rw [hk] at oldLevel
    have root := strict_off_level oldLevel (by simp [triangleLevel] : triangleLevel P o o ≠ h+1) oi
    let far := !s i
    have farNe : far ≠ s i := by cases a : s i <;> simp [far,a]
    have cut := band_boundary P o oldLevel
    let R := highPart (band P o) s far h
    have anchorPure : Strict s (s a) x := by
      let mask (v : Fin n) : Nat := if v = x then 1 else 0
      have bc : BoundaryAt s mask 0 := fun e he => by
        have ns : src G e ≠ x := fun eq => clear he (.inl eq)
        have nt : dst G e ≠ x := fun eq => clear he (.inr eq)
        simp [mask,ns,nt]
      exact strict_off_level bc (by simp [mask] : mask x ≠ 0) xa
    have highAt {g : Face G} (side : s g = far) (pos : 0 < occupancyQ P f g) :
        ∃ v ∈ g.val, R v = true := by
      by_contra! miss
      have eq (v) (vg : v ∈ g.val) : f v = (h : ℚ)+1 := by
        have vo : v ≠ o := fun e => farNe (side.symm.trans (root g (e ▸ vg)))
        have flat : band P o v = h := by
          refine le_antisymm (le_of_not_gt (fun gt => ?_)) (le_of_not_gt (fun lt => ?_))
          · exact (miss _ vg) (decide_eq_true ⟨gt,side ▸ strict_off_level cut gt.ne' vg⟩)
          · exact farNe (side.symm.trans (low_center P o cut root lt g vg))
        have l : triangleLevel P o v = h+1 := by
          simp only [triangleLevel,if_neg vo]
          exact congrArg (·+1) flat
        simp [f,l]
      rw [flat_occupancy P g f _ eq] at pos
      norm_num at pos
    have has : ∃ g : Face G, s g = far := by
      cases v : s i
      · simpa only [far,v,Bool.not_false] using yes
      · simpa only [far,v,Bool.not_true] using no
    have rHit : ∃ v, R v = true := by
      obtain ⟨g,sg⟩ := has
      by_cases flat : g = a ∨ g = b
      · have sc : s c = far := by
          rcases flat with eq|eq
          · exact (anchorPure c xc).trans ((congrArg s eq).symm.trans sg)
          · exact (anchorPure c xc).trans ((anchorPure b xb).symm.trans ((congrArg s eq).symm.trans sg))
        obtain ⟨v,_,rv⟩ := highAt sc (by simp [orig,ca,cb])
        exact ⟨v,rv⟩
      · obtain ⟨v,_,rv⟩ := highAt sg (by simp [orig,flat])
        exact ⟨v,rv⟩
    obtain ⟨y,ry⟩ := rHit
    have excluded {v} {g : Face G} (vg : v ∈ g.val) (og : o ∈ g.val) : R v = false := by
      cases eq : R v
      · rfl
      · exact False.elim (farNe (((of_decide_eq_true eq).2 g vg).symm.trans (root g og)))
    have ro : R o = false := excluded oi oi
    have low : largeShore (fun v => !R v) := by
      obtain ⟨v,ov⟩ := List.exists_mem_of_length_pos (show 0 < (G.neighbors o).length by rw [G.cubic]; decide)
      obtain ⟨g,_,_,og,vg,_,_⟩ := Fold.edge_faces ov
      exact ⟨o,v,by simp [ro],by simp [excluded vg og],fun e => (G.simple o).2 (by simpa [←e] using ov)⟩
    have upper := balanced_boundary_three P o white oi oj ij si sj cut root (zero _)
    have lower := at_least_three_crossings (G := G) R ⟨y,ry⟩ ⟨o,ro⟩
    have three : boundaryLength (G := G) R = 3 := le_antisymm upper lower
    have forbid : ¬largeShore R := by
      intro large
      have budget := forcing_budget_lower part ac bc cc (Seam.complete_of_three_cut P R three large low)
      have ia := color_incidence G A (fun g gm => part.mem_iff.mp (by simp [gm])) ac
      have ic := color_incidence G C (fun g gm => part.mem_iff.mp (by simp [gm])) cc
      have size := part.length_eq
      simp only [List.length_append] at size
      omega
    have unique {v} (hv : R v = true) : v = y := Classical.byContradiction (fun ne => forbid ⟨v,y,hv,ry,ne⟩)
    have py : Strict s far y := (of_decide_eq_true ry).2
    have hits {g : Face G} (pos : 0 < occupancyQ P f g) : s g = far ↔ y ∈ g.val := by
      constructor
      · intro sg
        obtain ⟨v,vg,rv⟩ := highAt sg pos
        exact unique rv ▸ vg
      · exact py g
    by_cases sa : s a = far
    · have sb := (anchorPure b xb).trans sa
      have sc := (anchorPure c xc).trans sa
      have yc := (hits (by simp [orig,ca,cb])).mp sc
      have all (g : Face G) : s g = far ↔ g = a ∨ g = b ∨ y ∈ g.val := by
        by_cases e : g = a ∨ g = b
        · rcases e with rfl|rfl <;> simp [sa,sb]
        · have e1 : g ≠ a := fun i => e (.inl i)
          have e2 : g ≠ b := fun i => e (.inr i)
          simp [e1,e2,hits (g := g) (by simp [orig,e])]
      have inC (g : Face G) (cg : g.val ∈ C) : s g = far ↔ g = c := by
        constructor
        · intro sg
          rcases (all g).mp sg with e|e|yg
          · exact False.elim (nd.2.2 _ (List.mem_append_left _ aa) _ cg (congrArg Subtype.val e.symm))
          · exact False.elim (nd.2.2 _ (List.mem_append_right _ bb) _ cg (congrArg Subtype.val e.symm))
          · exact Subtype.ext (common_vertex_unique (cover_separates cc) cg cm yg yc)
        · rintro rfl; exact sc
      have twoX (X : List (List (Fin n))) (cv : CoversOnce X) (inside : ∀ l ∈ X, l ∈ G.faces)
          (a' b' : Face G) (ax : a'.val ∈ X) (bx : b'.val ∉ X) (na : y ∉ a'.val)
          (params : ∀ g : Face G, s g = far ↔ g = a' ∨ g = b' ∨ y ∈ g.val) :
          shoreCount s far X = 2 := by
        obtain ⟨l,m,yl⟩ := List.mem_flatten.mp (cv.mem_iff.mpr (List.mem_finRange y))
        let p : Face G := ⟨l,List.mem_toFinset.mpr (inside _ m)⟩
        have ap : a' ≠ p := fun eq => na (eq.symm ▸ yl)
        have eq : Finset.univ.filter (fun g : Face G => g.val ∈ X ∧ s g = far) = {a',p} := by
          ext g
          simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
          rw [params]
          constructor
          · rintro ⟨gx,rfl|rfl|yg⟩
            · exact .inl rfl
            · exact False.elim (bx gx)
            · exact .inr (Subtype.ext (common_vertex_unique (cover_separates cv) gx m yg yl))
          · rintro (rfl|rfl)
            · exact ⟨ax,.inl rfl⟩
            · exact ⟨m,.inr (.inr yl)⟩
        change (Finset.univ.filter (fun g : Face G => g.val ∈ X ∧ s g = far)).card = 2
        rw [eq,Finset.card_pair ap]
      have yNot {g : Face G} (f' : flatFace P o g) : y ∉ g.val := by
        intro yg
        obtain ⟨v,_,_,touch,_⟩ := two_neighbors (List.mem_toFinset.mp g.property) yg
        have vg := (Fold.touch_ends touch).2
        have adj := touch_adj (List.mem_toFinset.mp g.property) touch
        have ne : v ≠ y := fun e => (G.simple y).2 (e ▸ adj)
        have old := f' v vg y yg
        have hy := (of_decide_eq_true ry).1
        have yo : y ≠ o := fun e => by simp [e,ro] at ry
        have highY : h+1 < triangleLevel P o y := by
          simp only [triangleLevel,if_neg yo]
          exact Nat.add_lt_add_right hy 1
        have vo : v ≠ o := by
          intro e
          rw [e,show triangleLevel P o o = 0 by simp [triangleLevel]] at old
          omega
        have hv : h < band P o v := by
          have eq : band P o v + 1 = band P o y + 1 := by simpa [triangleLevel,band,vo,yo] using old
          exact (Nat.add_right_cancel eq).symm ▸ hy
        have sg := py g yg
        have vr : R v = true := decide_eq_true ⟨hv,sg ▸ strict_off_level cut hv.ne' vg⟩
        exact ne (unique vr)
      have oneA := twoX A ac (fun l h => part.mem_iff.mp (by simp [h])) a b aa (noAB bb)
        (yNot ((holes a).mpr (.inl rfl))) all
      have notBA : a.val ∉ B := fun h => noAB h aa
      have oneB := twoX B bc (fun l h => part.mem_iff.mp (by simp [h])) b a bb notBA
        (yNot ((holes b).mpr (.inr rfl))) (fun g => (all g).trans (by tauto))
      exact no_five_covered_shore P part ac bc cc far M (matched _) bound (fun g _ => covered g)
        c inC hex cm oneA oneB
    · have sb : s b ≠ far := fun eq => sa ((anchorPure b xb).symm.trans eq)
      have ster (g : Face G) : s g = far ↔ y ∈ g.val := by
        by_cases hg : g = a ∨ g = b
        · rcases hg with rfl|rfl
          · exact ⟨fun e => False.elim (sa e),fun yd => False.elim (sa (py _ yd))⟩
          · exact ⟨fun e => False.elim (sb e),fun yd => False.elim (sb (py _ yd))⟩
        · exact hits (by simp [orig,hg])
      have ch := facial_shore_charge (P := P) y s far ster
      rw [zero] at ch
      cases p : P.part y <;> simp [p] at ch
  exact ⟨primalEdges G U,U.nodup_toList.map (fun _ _ h => Subtype.ext (Subtype.ext h)),
    by simpa [primalEdges] using cost,fun _ he => by
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp he
      exact ⟨e.property,adjacent G e.val⟩,force⟩

/-- The regular adjacent-root case has either a completely forcing anchor,
at least five flat faces, or precisely two flat faces that do not meet. -/
theorem adjacent_regular_alternative {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (white : P.part o = true) {i j : Face G} (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j)
    (si : i.val.length = 4) (sj : j.val.length = 4) (reg : ∀ g, faceDegree P o g ≤ 2) :
    cfSize G (2*A.length+B.length) ∨ 5 ≤ faceHoles P o G.faces ∨
      ∃ a b : Face G, a.val ∈ A ∧ b.val ∈ B ∧
        (∀ g, flatFace P o g ↔ g = a ∨ g = b) ∧ ¬∃ x : Fin n, x ∈ a.val ∧ x ∈ b.val := by
  classical
  have ia (f) (hf : f ∈ A) := part.mem_iff.mp (show f ∈ A ++ B ++ C by simp [hf])
  have ib (f) (hf : f ∈ B) := part.mem_iff.mp (show f ∈ A ++ B ++ C by simp [hf])
  have ic (f) (hf : f ∈ C) := part.mem_iff.mp (show f ∈ A ++ B ++ C by simp [hf])
  have noExcess {X : List (List (Fin n))} (inside : ∀ f ∈ X, f ∈ G.faces) : faceExcess P o X = 0 := by
    have per (l) (la : l ∈ X) : max 0 (faceValue P o l - 1) = 0 := by
      let g : Face G := ⟨l,List.mem_toFinset.mpr (inside _ la)⟩
      have eq := degree_signed P o white g
      change (faceDegree P o g : ℤ) = 2*faceValue P o l at eq
      have cap := reg g
      omega
    unfold faceExcess
    rw [List.map_congr_left (g := fun _ => (0 : ℤ)) per]
    simp [List.map_const']
  have massA := triangle_mass P o white A ac ia
  have massB := triangle_mass P o white B bc ib
  have massC := triangle_mass P o white C cc ic
  rw [noExcess ia] at massA
  rw [noExcess ib] at massB
  rw [noExcess ic] at massC
  have ai := color_incidence G A ia ac
  have bi := color_incidence G B ib bc
  have ci := color_incidence G C ic cc
  have total : faceHoles P o G.faces = faceHoles P o A + faceHoles P o B + faceHoles P o C := by
    unfold faceHoles
    rw [←List.Perm.countP_eq _ part,List.countP_append,List.countP_append]
  by_cases many : 5 ≤ faceHoles P o G.faces
  · exact .inr (.inl many)
  have ha : faceHoles P o A = 1 := by omega
  have hb : faceHoles P o B = 1 := by omega
  have hc : faceHoles P o C = 0 := by omega
  have flat {X : List (List (Fin n))} (sub : ∀ l ∈ X, l ∈ G.faces) (one : faceHoles P o X = 1) :
      ∃ g : Face G, g.val ∈ X ∧ (∀ q : Face G, q.val ∈ X → (flatFace P o q ↔ q = g)) := by
    unfold faceHoles at one
    rw [List.countP_eq_length_filter] at one
    obtain ⟨l,eq⟩ := List.length_eq_one_iff.mp one
    have lmem : l ∈ X ∧ faceValue P o l = 0 := by
      have yes : l ∈ X.filter (fun x => faceValue P o x == 0) := by simp [eq]
      simpa using yes
    let g : Face G := ⟨l,List.mem_toFinset.mpr (sub _ lmem.1)⟩
    refine ⟨g,lmem.1,fun q hq => ⟨?_,?_⟩⟩
    · intro fq
      have z := (flat_value P o white q).mp fq
      have hit : q.val ∈ X.filter (fun x => faceValue P o x == 0) := by simp [hq,z]
      exact Subtype.ext (by simpa [g,eq] using hit)
    · rintro rfl
      exact (flat_value P o white g).mpr lmem.2
  obtain ⟨a,aa,onlyA⟩ := flat ia ha
  obtain ⟨b,bb,onlyB⟩ := flat ib hb
  have holes (g : Face G) : flatFace P o g ↔ g = a ∨ g = b := by
    constructor
    · intro h
      have all := List.mem_append.mp (part.mem_iff.mpr (List.mem_toFinset.mp g.property))
      rcases all with ab|c
      · rcases List.mem_append.mp ab with a'|b'
        · exact .inl ((onlyA g a').mp h)
        · exact .inr ((onlyB g b').mp h)
      · have z := (flat_value P o white g).mp h
        have yes : 0 < faceHoles P o C := List.countP_pos_iff.mpr ⟨g.val,c,by simp [z]⟩
        omega
    · rintro (eq|eq)
      · exact eq.symm ▸ (onlyA a aa).mpr rfl
      · exact eq.symm ▸ (onlyB b bb).mpr rfl
  by_cases meet : ∃ x : Fin n, x ∈ a.val ∧ x ∈ b.val
  · obtain ⟨x,xa,xb⟩ := meet
    exact .inl (adjacent_touching_holes P o part ac bc cc qa qb qc white oi oj ij si sj aa bb reg holes xa xb)
  · exact .inr (.inr ⟨a,b,aa,bb,holes,meet⟩)

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.adjacent_touching_holes

#print axioms HeZhang.FacialMap.Sphere.Branch330.adjacent_regular_alternative
