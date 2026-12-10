import HeZhangSphere.Branch330FractionalJunction
import HeZhangSphere.Branch330IntegerKind
import HeZhangSphere.Branch330LayerDegree
import HeZhangSphere.Branch330Adjacent
import HeZhangSphere.Parallel330AdjacentComplete
import HeZhangSphere.Branch330FractionalBondsShrink
import HeZhangSphere.Branch330FractionalBondsSweep
import HeZhangSphere.Branch330MainPath
import HeZhangSphere.Branch330MainPathThreshold
import HeZhangSphere.Branch330AdjacentTouch
import HeZhangSphere.Branch330MatchedBond
import HeZhangSphere.Branch330SmallShore
import HeZhangSphere.Branch330Mixed
import HeZhangSphere.Branch330Double
import HeZhangSphere.Branch330Four
import HeZhangSphere.Branch330Prism
import HeZhangSphere.Branch330ExactProfile
import HeZhangSphere.Branch330NoFraction
import HeZhangSphere.Branch330Triangle
import HeZhangSphere.Branch330EndBands
import HeZhangSphere.Branch330Above
import HeZhangSphere.SeamForcing

namespace HeZhang.FacialMap.Sphere.Branch330
variable {n : ℕ} {G : Map n}

/-- With fewer than 18 vertices the quota forces the twelve-vertex
case. This is an exact forcing theorem on the supplied map. -/
theorem below_eighteen {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (small : n < 18) : cfSize G (2*A.length+B.length) := by
  have ca := color_incidence G A (fun f hf => part.mem_iff.mp (by simp [hf])) ac
  have enough : squares A ≤ A.length := List.countP_le_length
  apply twelve_vertices part ac bc cc qa qb qc
  omega

/-- The quota itself excludes every nontrivial three-edge cut. -/
theorem no_three_seam {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (R : Fin n → Bool) (cut : boundaryLength (G := G) R = 3) :
    ¬(largeShore R ∧ largeShore (fun x => !R x)) := by
  rintro ⟨a,b⟩
  obtain ⟨P⟩ := bipartition G
  have low := forcing_budget_lower part ac bc cc (Seam.complete_of_three_cut P R cut a b)
  have ia := color_incidence G A (fun f hf => part.mem_iff.mp (by simp [hf])) ac
  have ib := color_incidence G B (fun f hf => part.mem_iff.mp (by simp [hf])) bc
  have ic := color_incidence G C (fun f hf => part.mem_iff.mp (by simp [hf])) cc
  have len := part.length_eq
  simp only [List.length_append] at len
  omega

/-- The formal initial budget and the unique zero slot of B are obtained
from the actual classes. The caller need not produce a root. -/
theorem point_source {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0) :
    ∃ (P : Bipartition G) (r : Face G), r.val ∈ A ∧ r.val.length = 4 ∧
      (C.map (valence P r)).count 0 = 0 ∧ (B.map (valence P r)).count 0 = 1 ∧
      (A.map (valence P r)).count 0 = (A.map (valence P r)).count 2 + 1 ∧
      (Finset.univ.filter (selected P r)).card + 3 = 2*A.length+B.length := by
  obtain ⟨P⟩ := bipartition G
  have pos : 0 < squares A := by omega
  obtain ⟨f,fa,sq⟩ := List.countP_pos_iff.mp pos
  let r : Face G := ⟨f,List.mem_toFinset.mpr (part.mem_iff.mp (by simp [fa]))⟩
  have size : r.val.length = 4 := by simpa [r] using sq
  exact ⟨P,r,fa,size,exact_profile P r part ac bc cc qa qb qc fa size⟩

/-- For either residue and any number of fractional saddles permitted by the
square-source budget, construct the actual binary support and its occupancy. -/
theorem fractional_fill (P : Bipartition G) (r : Face G) {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {w : Fin n} (hit : Critical P r (.center w)) :
    Filled P r A B C := by
  classical
  by_cases one : ∀ v : Fin n, Critical P r (.center v) → v = w
  · rcases hit with ⟨u,third⟩|⟨u,b,t,two⟩
    · obtain ⟨x,p,c,f,touch,white,pb,cm,xc,peak,bin,cost,full,bands,first,occ⟩ :=
        single_third_fill P r part ac bc cc qa qb qc ra sq third one
      have wWhite : P.part x = true := by
        simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp u.property) touch),third.black]
      exact ⟨x,p,c,f,pb,cm,xc,peak,bin,cost,full,bands,first,
        ⟨white,fun black => by simp [wWhite] at black⟩,occ⟩
    · obtain ⟨p,c,f,pb,cm,xc,peak,bin,cost,full,bands,first,occ⟩ :=
        single_two_thirds_fill P r part ac bc cc qa qb qc ra sq two one
      exact ⟨b,p,c,f,pb,cm,xc,peak,bin,cost,full,bands,first,
        ⟨(fun white => by simp [two.fan.1] at white),(fun _ => ⟨u,t,w,two⟩)⟩,occ⟩
  · push_neg at one
    obtain ⟨v,cv,ne⟩ := one
    exact double_fractional_fill P r part ac bc cc qa qb qc ra sq ne cv hit

/-- If no integer saddle remains, the actual construction covers every face,
with one additional unit at the C tip. -/
theorem fractional_occupancy (P : Bipartition G) (r : Face G) {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {w : Fin n} (hit : Critical P r (.center w))
    (regular : ∀ g : Face G, Fold.arity P r g < 2) :
    ∃ (x : Fin n) (c : Face G) (f : Fin n → ℚ), c.val ∈ C ∧ x ∈ c.val ∧ Branch600.Binary P f ∧
      (Branch600.supp P f).card = 2*A.length+B.length ∧ (∀ e, atVertex x e → load P f e = 1) ∧
      FractionalBands P r x f ∧ AnchorFirstInward P r x f ∧ FractionalAnchorGeometry P r x ∧
      ∀ g, Branch600.occupancyQ P f g = 1 + (if g = c then 1 else 0) := by
  classical
  obtain ⟨x,p,c,f,pb,ccol,cx,z,unit,cost,full,bands,first,white,occ⟩ := fractional_fill P r part ac bc cc qa qb qc ra sq hit
  obtain ⟨t,tb,tr,slots⟩ := two_holes_of_no_integer P r part ac bc cc qa qb qc ra sq regular
  have pr : p ≠ r := by
    intro eq
    exact (List.pairwise_append.mp (List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))).1).2.2
      _ ra _ pb (congrArg Subtype.val eq).symm
  have pt : p = t := by by_contra ne; simp [slots,pr,ne] at z
  subst t
  refine ⟨x,c,f,ccol,cx,unit,cost,full,bands,first,white,fun g => ?_⟩
  rw [occ,slots]
  by_cases gr : g = r
  · subst g; simp [Ne.symm pr]
  by_cases gp : g = p <;> simp [gr,gp,pr]

/-- In the regular fractional cases an actual failure gives a balanced bond
flat for the constructed potential. Both shores additionally satisfy the
color counts, including the independently selectable upper child disk. -/
theorem fractional_cut (P : Bipartition G) (r : Face G) {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {w : Fin n} (hit : Critical P r (.center w))
    (regular : ∀ g : Face G, Fold.arity P r g < 2) :
    ∃ (x : Fin n) (c : Face G) (f : Fin n → ℚ), c.val ∈ C ∧ Branch600.Binary P f ∧
      (Branch600.supp P f).card = 2*A.length+B.length ∧ (∀ e, atVertex x e → load P f e = 1) ∧
      (∀ g, Branch600.occupancyQ P f g = 1 + (if g = c then 1 else 0)) ∧
      (¬forcing G (primalEdges G (Branch600.supp P f)) → ∃ (s : Face G → Bool) (k : ℚ),
        (∃ g, s g = true) ∧ (∃ g, s g = false) ∧ ConnectedSide (fun g => s g = true) ∧
        ConnectedSide (fun g => s g = false) ∧
        (∀ e : Edge G, s (left G e) ≠ s (right G e) → f (src G e) = k ∧ f (dst G e) = k) ∧
        ∀ b, charge P s b = 0 ∧ shoreCount s b A = shoreCount s b B ∧
          shoreCount s b A = shoreCount s b C + (if s c = b then 1 else 0)) := by
  obtain ⟨x,c,f,cm,cx,bin,cost,full,bands,_,_,occ⟩ := fractional_occupancy P r part ac bc cc qa qb qc ra sq hit regular
  refine ⟨x,c,f,cm,bin,cost,full,occ,?_⟩
  intro bad
  have nn (e : Edge G) : 0 ≤ load P f e := by rcases bin e with h|h <;> simp [h]
  obtain ⟨s,k,h,l,ct,cf,hk,zero⟩ := level_bond_of_not_forcing P f nn bad
  exact ⟨s,k,h,l,ct,cf,hk,fun b => ⟨zero b,shore_counts P f c s k hk occ part ac bc cc cm b⟩⟩

/-- If the regular fractional construction fails, its omission has a
positive integral height. The parts strictly above or below the junction
have the stated bounds for the actual shores of the omitted cut. -/
theorem fractional_forcing_or_short_bond (P : Bipartition G) (r : Face G)
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {w : Fin n} (hit : Critical P r (.center w))
    (regular : ∀ g : Face G, Fold.arity P r g < 2) :
    cfSize G (2*A.length+B.length) ∨
    ∃ (x : Fin n) (c : Face G) (F : Fin n → ℚ) (s : Face G → Bool) (k : ℕ) (M : Perfect G),
      c.val ∈ C ∧ x ∈ c.val ∧ Branch600.Binary P F ∧ (Branch600.supp P F).card = 2*A.length+B.length ∧
      (∀ g, Branch600.occupancyQ P F g = 1 + (if g = c then 1 else 0)) ∧
      FractionalBands P r x F ∧ AnchorFirstInward P r x F ∧ FractionalAnchorGeometry P r x ∧ (∀ e, atVertex x e → load P F e = 1) ∧
      0 < k ∧ (∃ g, s g = true) ∧ (∃ g, s g = false) ∧
      ConnectedSide (fun g => s g = true) ∧ ConnectedSide (fun g => s g = false) ∧
      (∀ e : Edge G, s (left G e) ≠ s (right G e) → F (src G e) = (k : ℚ) ∧ F (dst G e) = (k : ℚ)) ∧
      (∀ b, charge P s b = 0 ∧ shoreCount s b A = shoreCount s b B ∧
        shoreCount s b A = shoreCount s b C + (if s c = b then 1 else 0)) ∧
      (∀ b v, Strict s b v → Strict s b (M.mate v)) ∧
      (k < level P r x → boundaryLength (G := G) (highShore P r s k) ≤ 9) ∧
      (level P r x < k → ∃ p : Fin n → ℕ,
        let R := highPart p s (!s r) k
        boundaryLength (G := G) R = 6 ∧ largeShore R ∧ largeShore (fun v => !R v) ∧
        (∀ g : Face G, s g = !s r ↔ ∃ v ∈ g.val, R v = true) ∧
        (Branch411.ordinaryEars P r s k).card = 1 ∧
        (∃ (a d : Face G) (b w : Fin n), Branch600.Inward P r a d b w ∧
          level P r b = k+1 ∧ level P r w = k+1 ∧ p b = k ∧ p w = k) ∧
        InwardBands P r (fun v => (p v : ℚ)) ∧
        ∀ (c : Face G → ZMod 3) (_proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
          (a d : Face G) (b w : Fin n), Branch600.Inward P r a d b w →
          level P r b = k+1 → p b = k → c a ≠ c r) := by
  classical
  obtain ⟨x,c,F,cm,cx,bin,cost,full,bands,first,white,occ⟩ := fractional_occupancy P r part ac bc cc qa qb qc ra sq hit regular
  let U := Branch600.supp P F
  by_cases force : forcing G (primalEdges G U)
  · refine .inl ⟨primalEdges G U,U.nodup_toList.map (fun _ _ h => Subtype.ext (Subtype.ext h)),
      by simpa [U,primalEdges] using cost,?_,force⟩
    intro e he
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
    exact ⟨a.property,adjacent G a.val⟩
  have nn (e : Edge G) : 0 ≤ load P F e := by rcases bin e with h|h <;> simp [h]
  obtain ⟨M,s,h,yes,no,ct,cf,bound,zero,matched⟩ := matched_level_bond P F nn force
  obtain ⟨e,diff⟩ : ∃ e : Edge G, s (left G e) ≠ s (right G e) := by
    by_contra! same
    obtain ⟨i,si⟩ := yes
    obtain ⟨j,sj⟩ := no
    have eq := dual_connected G s same i j
    simp [si,sj] at eq
  obtain ⟨k,hk⟩ := bands.natural_values P r (src G e)
  rw [(bound e diff).1] at hk
  subst h
  have positive : 0 < k := by
    by_contra! hp
    have e : k = 0 := by omega
    subst k
    exact fractional_no_zero P r bands full sq s yes no (by simpa using bound)
  have covered (g : Face G) : 0 < Branch600.occupancyQ P F g := by
    rw [occ]
    split_ifs <;> norm_num
  refine .inr ⟨x,c,F,s,k,M,cm,cx,bin,cost,occ,bands,first,white,full,positive,yes,no,ct,cf,bound,
    fun b => ⟨zero b,shore_counts P F c s k bound occ part ac bc cc cm b⟩,matched,?_,?_⟩
  · intro low
    obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    exact (fractional_width_below P r bands full sq low (by simpa [Branch411.MissedLevel] using bound) (zero _)).2
  · intro high
    obtain ⟨p,faces,div,lim,critical,_,_,_,history,color⟩ := fractional_above_six P r bands full covered sq high bound (zero _)
    obtain ⟨inside,outside,minimum⟩ := Branch222.high_shores P r sq yes no (zero _) faces
    have three : boundaryLength (G := G) (highPart p s (!s r) k) ≠ 3 :=
      fun three => no_three_seam part ac bc cc qa qb qc _ three ⟨inside,outside⟩
    have six : boundaryLength (G := G) (highPart p s (!s r) k) = 6 := by omega
    obtain ⟨ears,a,d,b,w,mv,lb,lw,bk,wk,_⟩ := critical (by omega)
    exact ⟨p,six,inside,outside,faces,ears,⟨a,d,b,w,mv,lb,lw,bk,wk⟩,history,color⟩

/-- With separated squares, no missed bond of the regular fractional
support can lie strictly above the repaired junction. -/
theorem fractional_bond_not_above (P : Bipartition G) (r : Face G)
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (sq : r.val.length = 4) (separate : ¬Disk.AdjacentSquares G)
    {x : Fin n} {F : Fin n → ℚ} (bands : FractionalBands P r x F)
    (full : ∀ e, atVertex x e → load P F e = 1)
    (covered : ∀ g, 0 < Branch600.occupancyQ P F g)
    {s : Face G → Bool} {k : ℕ} (yes : ∃ g, s g = true) (no : ∃ g, s g = false)
    (bound : ∀ e : Edge G, s (left G e) ≠ s (right G e) → F (src G e) = (k : ℚ) ∧ F (dst G e) = (k : ℚ))
    (balance : charge P s (!s r) = 0) : k ≤ level P r x := by
  by_contra! above
  obtain ⟨p,faces,div,lim,critical,bin,cut,stop,history,color⟩ :=
    fractional_above_six P r bands full covered sq above bound balance
  obtain ⟨inside,outside,minimum⟩ := Branch222.high_shores P r sq yes no balance faces
  have noThree : ¬∃ S : Fin n → Bool, boundaryLength (G := G) S = 3 ∧
      largeShore S ∧ largeShore (fun v => !S v) := by
    rintro ⟨S,h,inside,outside⟩
    exact no_three_seam part ac bc cc qa qb qc S h ⟨inside,outside⟩
  have different : boundaryLength (G := G) (highPart p s (!s r) k) ≠ 3 :=
    fun h => noThree ⟨_,h,inside,outside⟩
  have six : boundaryLength (G := G) (highPart p s (!s r) k) = 6 := by omega
  obtain ⟨_,a,d,b,w,mv,lb,_,bk,_,record⟩ := critical (by omega)
  let c := Branch600.classColor (G := G) A B
  have proper := Branch600.classColor_proper part ac bc cc
  exact no_six_inward_of_separation P r history bin (fun _ => rfl)
    (fun e he => ⟨by exact_mod_cast (cut e he).1,by exact_mod_cast (cut e he).2⟩)
    balance six sq (by omega) stop above.le mv lb record c proper (color c proper _ _ _ _ mv lb bk) separate noThree

/-- For separated squares, any missed bond in the regular fractional
case is at the junction or on a lower integral level of width at most nine. -/
theorem fractional_forcing_or_lower_bond (P : Bipartition G) (r : Face G)
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {w : Fin n} (hit : Critical P r (.center w))
    (regular : ∀ g : Face G, Fold.arity P r g < 2) (separate : ¬Disk.AdjacentSquares G) :
    cfSize G (2*A.length+B.length) ∨
      ∃ (x : Fin n) (c : Face G) (F : Fin n → ℚ) (s : Face G → Bool) (k : ℕ) (M : Perfect G),
        c.val ∈ C ∧ x ∈ c.val ∧ Branch600.Binary P F ∧ (Branch600.supp P F).card = 2*A.length+B.length ∧
        (∀ g, Branch600.occupancyQ P F g = 1 + (if g = c then 1 else 0)) ∧
        FractionalBands P r x F ∧ AnchorFirstInward P r x F ∧ FractionalAnchorGeometry P r x ∧ (∀ e, atVertex x e → load P F e = 1) ∧
        0 < k ∧ k ≤ level P r x ∧ (∃ g, s g = true) ∧ (∃ g, s g = false) ∧
        ConnectedSide (fun g => s g = true) ∧ ConnectedSide (fun g => s g = false) ∧
        (∀ e : Edge G, s (left G e) ≠ s (right G e) → F (src G e) = (k : ℚ) ∧ F (dst G e) = (k : ℚ)) ∧
        (∀ b, charge P s b = 0 ∧ shoreCount s b A = shoreCount s b B ∧
          shoreCount s b A = shoreCount s b C + (if s c = b then 1 else 0)) ∧
        (∀ b v, Strict s b v → Strict s b (M.mate v)) ∧
        (k < level P r x → boundaryLength (G := G) (highShore P r s k) ≤ 9) := by
  rcases fractional_forcing_or_short_bond P r part ac bc cc qa qb qc ra sq hit regular with
    force|⟨x,c,F,s,k,M,cm,cx,bin,cost,occ,bands,first,white,full,pos,yes,no,ct,cf,bound,mass,matched,low,_⟩
  · exact .inl force
  have covered (g) : 0 < Branch600.occupancyQ P F g := by rw [occ]; split_ifs <;> norm_num
  have le := fractional_bond_not_above P r part ac bc cc qa qb qc sq separate bands full covered yes no bound (mass _).1
  exact .inr ⟨x,c,F,s,k,M,cm,cx,bin,cost,occ,bands,first,white,full,pos,le,yes,no,ct,cf,bound,mass,matched,low⟩

/-- On separated maps the sole remaining regular fractional obstruction
is a black anchor on the far side of its own junction. The other high
components together have boundary six or nine. -/
theorem fractional_forcing_or_black_junction (P : Bipartition G) (r : Face G)
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {w : Fin n} (hit : Critical P r (.center w))
    (regular : ∀ g : Face G, Fold.arity P r g < 2) (separate : ¬Disk.AdjacentSquares G) :
    cfSize G (2*A.length+B.length) ∨
      ∃ (x : Fin n) (c : Face G) (F : Fin n → ℚ) (s : Face G → Bool) (M : Perfect G),
        c.val ∈ C ∧ x ∈ c.val ∧ Branch600.Binary P F ∧
        (Branch600.supp P F).card = 2*A.length+B.length ∧
        (∀ g, Branch600.occupancyQ P F g = 1 + (if g = c then 1 else 0)) ∧
        FractionalBands P r x F ∧ AnchorFirstInward P r x F ∧ (∀ e, atVertex x e → load P F e = 1) ∧
        (∃ g, s g = true) ∧ (∃ g, s g = false) ∧
        ConnectedSide (fun g => s g = true) ∧ ConnectedSide (fun g => s g = false) ∧
        (∀ b, charge P s b = 0 ∧ shoreCount s b A = shoreCount s b B ∧
          shoreCount s b A = shoreCount s b C + (if s c = b then 1 else 0)) ∧
        (∀ b v, Strict s b v → Strict s b (M.mate v)) ∧
        P.part x = false ∧ (∃ (a b : Face G) (v : Fin n), TwoThirds P r a x v b) ∧ Strict s (!s r) x ∧
        (let k := level P r x
         ∃ p : Fin n → ℕ,
          (∀ v, (p v : ℚ) = F v) ∧ BoundaryAt s p k ∧ p x = k+1 ∧ (∀ v ∈ G.neighbors x, p v = k) ∧
          (∀ q : Face G, s q = !s r ↔ ∃ v ∈ q.val, highPart p s (!s r) k v = true) ∧
          let S : Fin n → Bool := fun v => highPart p s (!s r) k v && decide (v ≠ x)
          boundaryLength (G := G) S = 6 ∨ boundaryLength (G := G) S = 9) := by
  classical
  rcases fractional_forcing_or_lower_bond P r part ac bc cc qa qb qc ra sq hit regular separate with
    force|⟨x,c,F,s,k,M,cm,cx,bin,cost,occ,bands,first,geom,full,pos,le,yes,no,ct,cf,bound,mass,matched,_⟩
  · exact .inl force
  have covered (g : Face G) : 0 < Branch600.occupancyQ P F g := by rw [occ]; split_ifs <;> norm_num
  have noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v) := by
    rintro ⟨R,h,l,r⟩
    exact no_three_seam part ac bc cc qa qb qc R h ⟨l,r⟩
  have eq : level P r x = k := by
    by_contra ne
    have lt : k < level P r x := by omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have far : ∃ g, s g = !s r := by
      cases h : s r
      · simpa [h] using yes
      · simpa [h] using no
    have many := fractional_matched_shore_many P part ac bc cc M matched bound covered c
      (fun b => (mass b).2) _ far
    have missed : Branch411.MissedLevel F j s := by simpa [Branch411.MissedLevel,Nat.cast_succ] using bound
    exact no_fractional_bond_below_separated P r part ac bc cc qa qb qc bands full covered ra sq separate
      noThree regular ⟨w,hit⟩ lt missed yes no (mass _).1 many (mass _).2.1
  subst k
  let k := level P r x
  obtain ⟨p,cast,low,u,xu,pureX,small,raised,whiteTip,faceOrStar⟩ :=
    fractional_junction_shore P r bands full covered (rfl : level P r x = k) bound
  have hex : c.val.length = 6 := by
    have len := (G.facial _ (List.mem_toFinset.mp c.property)).2
    have notFour : c.val.length ≠ 4 := by
      intro h
      have positiveC : 0 < squares C := List.countP_pos_iff.mpr ⟨c.val,cm,by simp [h]⟩
      omega
    omega
  have cut : BoundaryAt s p k := fun e h =>
    ⟨by exact_mod_cast ((cast _).trans (bound e h).1),by exact_mod_cast ((cast _).trans (bound e h).2)⟩
  let color := Branch600.classColor (G := G) A B
  have proper := Branch600.classColor_proper part ac bc cc
  have far := fractional_junction_anchor_far P r bands full covered sq separate rfl yes no
    bound (mass _).1 color proper noThree
  have black : P.part x = false := by
    cases hx : P.part x
    · rfl
    · obtain ⟨a,b,ab,xa,xb,ha,hb⟩ := geom.1 hx
      have same (q : Face G) (xq : x ∈ q.val) (qh : height P r (.corner q) ≤ 6*k) : q = u := by
        by_contra qu
        have conflict := (far q xq).symm.trans (small q qh qu)
        cases hs : s r <;> simp [hs] at conflict
      exact False.elim (ab ((same a xa ha).trans (same b xb hb).symm))
  obtain ⟨px,neigh,adjoin,per⟩ := fractional_black_anchor_isolated P r bands full rfl black far cast
  have faces (q : Face G) : s q = !s r ↔ ∃ v ∈ q.val, highPart p s (!s r) k v = true := by
    refine ⟨fun h => ?_,fun v => (faceOrStar q).mpr (.inl v)⟩
    rcases (faceOrStar q).mp h with already|⟨xq,_⟩
    · exact already
    · exact ⟨x,xq,decide_eq_true ⟨by omega,far⟩⟩
  have width := fractional_junction_without_anchor_width P r part ac bc cc sq noThree bands bin full
    rfl yes no bound M matched cm cx hex occ (mass _).1 cast black far faces
  exact .inr ⟨x,c,F,s,M,cm,cx,bin,cost,occ,bands,first,full,yes,no,ct,cf,mass,matched,black,geom.2 black,
    far,p,cast,cut,px,neigh,faces,width⟩

/-- If all fractional saddles of a separated regular square source have
the first residue, its exact repair is completely forcing. -/
theorem fractional_one_third_forcing (P : Bipartition G) (r : Face G)
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {w : Fin n} (hit : Critical P r (.center w))
    (regular : ∀ g : Face G, Fold.arity P r g < 2) (separate : ¬Disk.AdjacentSquares G)
    (first : ∀ (a b : Face G) (v z : Fin n), ¬TwoThirds P r a v z b) :
    cfSize G (2*A.length+B.length) := by
  rcases fractional_forcing_or_black_junction P r part ac bc cc qa qb qc ra sq hit regular separate with
    force|⟨x,c,F,s,M,cm,cx,bin,cost,occ,bands,_,full,yes,no,ct,cf,mass,matched,black,⟨a,b,v,saddle⟩,_⟩
  · exact force
  · exact False.elim (first a b x v saddle)

private theorem covered_candidate_below_twenty_four (P : Bipartition G)
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qc : squares C = 0) (small : n < 24)
    {c : Face G} {F : Fin n → ℚ} (cm : c.val ∈ C) (bin : Branch600.Binary P F)
    (cost : (Branch600.supp P F).card = 2*A.length+B.length)
    (occ : ∀ g, Branch600.occupancyQ P F g = 1 + (if g = c then 1 else 0)) :
    cfSize G (2*A.length+B.length) := by
  classical
  let U := Branch600.supp P F
  have force : forcing G (primalEdges G U) := by
    by_contra fail
    have nn (e : Edge G) : 0 ≤ load P F e := by rcases bin e with h|h <;> simp [h]
    obtain ⟨M,s,k,yes,no,_,_,bound,_,internal⟩ := matched_level_bond P F nn fail
    have hex : c.val.length = 6 := by
      have len := (G.facial _ (List.mem_toFinset.mp c.property)).2
      have noSq : c.val.length ≠ 4 := by
        intro eq
        have h : 0 < squares C := List.countP_pos_iff.mpr ⟨c.val,cm,by simp [eq]⟩
        omega
      omega
    have need := regular_matched_shore_budget P part ac bc cc M internal bound yes no c cm hex occ
    have ia := color_incidence G A (fun g gm => part.mem_iff.mp (by simp [gm])) ac
    omega
  refine ⟨primalEdges G U,U.nodup_toList.map (fun _ _ h => Subtype.ext (Subtype.ext h)),
    by simpa [U,primalEdges] using cost,?_,force⟩
  intro e he
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
  exact ⟨a.property,adjacent G a.val⟩

/-- With no integer saddle and fewer than twenty-four vertices, the
fractional repair is completely forcing. An omitted matched bond would
require at least five A faces, a quota first possible at order 24. -/
theorem fractional_below_twenty_four (P : Bipartition G) (r : Face G)
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {w : Fin n} (hit : Critical P r (.center w))
    (regular : ∀ g : Face G, Fold.arity P r g < 2) (small : n < 24) :
    cfSize G (2*A.length+B.length) := by
  classical
  obtain ⟨x,c,F,cm,cx,bin,cost,full,bands,_,_,occ⟩ := fractional_occupancy P r part ac bc cc qa qb qc ra sq hit regular
  exact covered_candidate_below_twenty_four P part ac bc cc qa qc small cm bin cost occ

/-- A square point source with a fractional saddle gives exact forcing
below order twenty-four, including either order in the mixed case. -/
theorem any_fractional_below_twenty_four (P : Bipartition G) (r : Face G)
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {w : Fin n} (hit : Critical P r (.center w))
    (small : n < 24) :
    cfSize G (2*A.length+B.length) := by
  by_cases regular : ∀ g : Face G, Fold.arity P r g < 2
  · exact fractional_below_twenty_four P r part ac bc cc qa qb qc ra sq hit regular small
  push_neg at regular
  obtain ⟨g,saddle⟩ := regular
  obtain ⟨x,c,F,cm,bin,cost,full,occ⟩ := mixed_occupancy P r part ac bc cc qa qb qc ra sq saddle hit
  exact covered_candidate_below_twenty_four P part ac bc cc qa qc small cm bin cost occ

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.below_eighteen
#print axioms HeZhang.FacialMap.Sphere.Branch330.no_three_seam
#print axioms HeZhang.FacialMap.Sphere.Branch330.point_source
#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_fill
#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_occupancy
#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_cut

#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_forcing_or_short_bond

#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_below_twenty_four

#print axioms HeZhang.FacialMap.Sphere.Branch330.any_fractional_below_twenty_four

#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_bond_not_above
#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_forcing_or_lower_bond

#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_forcing_or_black_junction
#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_one_third_forcing

