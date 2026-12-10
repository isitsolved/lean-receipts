import HeZhangSphere.Split330MixedBelowRegularGate
import HeZhangSphere.Parallel330MixedEars

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam
open private Branch411.exceptional_defect Branch411.lowPure from HeZhangSphere.Branch411Width

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem repaired_width_by_charge {k t f} (rep : Branch411.Repaired P r k t f) (j : Nat)
    (s : Face G → Bool) (cut : Branch411.MissedLevel (G := G) f j s) :
    (boundaryLength (G := G) (highShore P r s (j+1)) : ℤ) ≤
      3*((Branch411.ordinaryEars P r s (j+1)).card+1) - 3*charge P s (!s r) := by
  classical
  let c := !s r
  let R := highPart (level P r) s c (j+1)
  let mask (x : Fin n) : Nat := if f x = (j : ℚ)+1 then 1 else 0
  have bound : BoundaryAt s mask 1 := fun e d => by simp [mask,(cut e d).1,(cut e d).2]
  have closed (x y) (hx : R x = true) (xy : y ∈ G.neighbors x) (hy : j+2 ≤ level P r y) : R y = true := by
    obtain ⟨g,gm,di⟩ := dart_iff.mp xy
    let g' : Face G := ⟨g,List.mem_toFinset.mpr gm⟩
    obtain ⟨xg,yg⟩ := dart_ends di
    have sg := (of_decide_eq_true hx).2 g' xg
    have gt : (j : ℚ)+1 < (level P r y : ℚ) := by exact_mod_cast hy
    have ne : f y ≠ (j : ℚ)+1 := by
      rcases rep.range P r y with a|a <;> unfold Branch411.initial at a <;> linarith
    have pure := strict_off_level bound (show mask y ≠ 1 by simp [mask,ne]) (f := g') yg
    exact decide_eq_true ⟨hy,sg ▸ pure⟩
  have mass := corrected_charge P r (j+2) R s c (fun _ h => (of_decide_eq_true h).1) closed
  have corr : correction P s c R = ((Branch411.lowPure P r s c (j+1) false).card : ℤ) -
      (Branch411.lowPure P r s c (j+1) true).card := by
    have counts (b : Bool) : ((Branch411.lowPure P r s c (j+1) b).card : ℤ) =
        ∑ x : Fin n, if Strict s c x ∧ level P r x ≤ j+1 ∧ P.part x = b then 1 else 0 := by
      simp [Branch411.lowPure]
    rw [counts,counts,← Finset.sum_sub_distrib]
    unfold correction
    apply Finset.sum_congr rfl
    intro x _
    by_cases a : Strict s c x <;> by_cases l : j+1 < level P r x <;> cases b : P.part x <;>
      simp [R,highPart,spin,a,l,b,Nat.le_of_not_gt,not_le.mpr]
  rw [corr] at mass
  have good := Branch411.exceptional_defect P r rep j s cut
  change (Branch411.lowPure P r s c (j+1) true).card ≤
    (Branch411.lowPure P r s c (j+1) false).card + (Branch411.ordinaryEars P r s (j+1)).card + 1 at good
  change (boundaryLength (G := G) R : ℤ) ≤ 3*((Branch411.ordinaryEars P r s (j+1)).card+1) - 3*charge P s c
  omega

/-- A regular A gate at or above the saddle can add at most one white
vertex to the restored strict side. If it added both, the restored
positive charge would force a boundary of at most three edges around
the two high tips. -/
theorem mixed_regular_gate_perimeter
    {m : ℕ} {t u a d : Face G} {f g : Fin n → ℚ}
    (ray : Branch411.Repaired P r m u f) (arm : InwardBands P r g)
    {s : Face G → Bool} {j : ℕ}
    (integer : 2 ≤ arity P r t) (above : height P r (corner t)/6 ≤ j+1)
    (sq : r.val.length = 4)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v))
    (zero : charge P s (!s r) = 0)
    {b w : Fin n} (mv : Inward P r a d b w) (bk : level P r b = j+2)
    (values : ∀ v, level P r v = j+2 →
      g v = initial P r v - (if v = b then 1 else 0) - (if v = w then 1 else 0))
    (ar : a ≠ r) (aRoot : s a = s r)
    (rim : ∀ v ∈ a.val, v ≠ b → f v = ((j+1 : ℕ) : ℚ))
    (hit : ∃ e : Edge G, atVertex b e ∧ BondEdge s e)
    (cut : MixedLevelCut (Branch222.combine (initial P r) f g) s ((j+1 : ℕ) : ℚ))
    (onlyBlack : regularGateAdded P r s a false = {b}) :
    let S : Face G → Bool := fun q => if q = a then !s r else s q
    let width := boundaryLength (G := G) (highShore P r S (j+1))
    (regularGateAdded P r s a true).card ≤ 1 ∧
    6 ≤ width ∧ 3 ∣ (width : ℤ) ∧
    (width : ℤ) ≤ 6 - 3*charge P S (!S r) := by
  classical
  let S : Face G → Bool := fun q => if q = a then !s r else s q
  have sr : S r = s r := by simp [S,ar.symm]
  obtain ⟨sourceCut,bFar,_,_⟩ := mixed_regular_black_gate_rollback P r ray arm cut mv bk
    values aRoot rim hit
  have mass := mixed_regular_black_gate_charge P r (s := s) ar
  change charge P S (!S r) = _ at mass
  rw [zero,onlyBlack,Finset.card_singleton] at mass
  have sourceMiss : Branch411.MissedLevel (G := G) f j S := by
    simpa only [Nat.cast_add,Nat.cast_one] using sourceCut
  have bound := repaired_width_by_charge P r ray j S sourceMiss
  have ears := (integer_ended_ray P r integer).ordinary_ear_count_at_or_above P r sq S above
  let R := highShore P r S (j+1)
  have bHi : R b = true := decide_eq_true ⟨by omega, by rwa [sr]⟩
  have wHi : R w = true := by
    have wk := mv.flat.symm.trans bk
    have bw : b ≠ w := unequal G (dartOf G mv.across)
    have wDown : g w = initial P r w - 1 := by simp [values w wk,bw.symm]
    have wf := (mixed_vertex_disjoint P r ray arm w).resolve_right (by linarith)
    let mask (x : Fin n) : ℕ := if f x = ((j+1 : ℕ) : ℚ) then 1 else 0
    have old : BoundaryAt S mask 1 := fun e diff => by simp [mask,(sourceCut e diff).1,(sourceCut e diff).2]
    have off : mask w ≠ 1 := by simp [mask,wf,initial,wk,Nat.cast_add]
    obtain ⟨q,_,_,bq,wq,_,_⟩ := edge_faces mv.across
    have pure := strict_off_level old off wq
    have side : S q = !S r := by rw [sr]; exact bFar q bq
    exact decide_eq_true ⟨by omega,side ▸ pure⟩
  have inside : largeShore R := ⟨b,w,bHi,wHi,unequal G (dartOf G mv.across)⟩
  have out (v : Fin n) (vr : v ∈ r.val) : R v = false := by
    have h := incident_height (P := P) vr
    have vl : level P r v = 0 := by unfold level; cases c : P.part v <;> simp [phase,c] at h <;> omega
    simp [R,highShore,highPart,vl]
  obtain ⟨v,vr⟩ := List.exists_mem_of_length_pos (l := r.val) (by omega)
  obtain ⟨y,z,yz,vy,vz⟩ := two_neighbors (List.mem_toFinset.mp r.property) vr
  have outside : largeShore (fun v => !R v) :=
    ⟨y,z,by simp [out y (touch_ends vy).2],by simp [out z (touch_ends vz).2],yz⟩
  have lower := at_least_three_crossings (G := G) R ⟨b,bHi⟩ ⟨v,out v vr⟩
  have aboveThree : 3 < boundaryLength (G := G) R :=
    lt_of_le_of_ne lower (fun eq => noThree ⟨R,eq.symm,inside,outside⟩)
  change (boundaryLength (G := G) R : ℤ) ≤ _ at bound
  obtain ⟨eq,div⟩ := ray.perimeter P r S (j+1) sourceCut
  rw [eq] at div
  change 3 ∣ (boundaryLength (G := G) R : ℤ) at div
  obtain ⟨scale,scaled⟩ := div
  have minSix : 6 ≤ boundaryLength (G := G) R := by omega
  have upper : (boundaryLength (G := G) R : ℤ) ≤ 6 - 3*charge P S (!S r) := by omega
  exact ⟨by omega,minSix,⟨scale,scaled⟩,upper⟩


private theorem inward_source_arity_pos {a d : Face G} {b w : Fin n}
    (mv : Inward P r a d b w) : 0 < arity P r a := by
  obtain ⟨v,_,_,bv,_⟩ := two_neighbors (List.mem_toFinset.mp a.property) mv.start.onFace
  have vw : v ≠ w := fun eq => ((mv.tips P r a).1.mpr rfl).2 (eq ▸ (touch_ends bv).2)
  have len := mv.blackLegs v (touch_adj (List.mem_toFinset.mp a.property) bv) vw
  have positive :
      0 < ((darts a.val).filter (fun d => decide (level P r d.1 ≠ level P r d.2))).length := by
    apply List.length_pos_iff_exists_mem.mpr
    rcases bv with bv|vb
    · exact ⟨(b,v),by simp [bv,show level P r b ≠ level P r v by omega]⟩
    · exact ⟨(v,b),by simp [vb,show level P r v ≠ level P r b by omega]⟩
  rw [degree_eq_twice_arity P r] at positive
  omega

/-- A crossing next-band black tip at or above the actual integer saddle
rolls back by flipping its source face. Only the black tip and at most
one lower white join the strict far shore. The original matching stays
internal on that restored shore exactly when it matches these two
newly strict vertices to one another. -/
theorem mixed_next_black_gate_regular_remainder
    {t u : Face G} {v x : Fin n} {f g p F : Fin n → ℚ}
    (rep : MixedRepairs P r t u f g p)
    (integer : 2 ≤ arity P r t) (fractional : Critical P r (center v))
    (sq : r.val.length = 4)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v))
    (anchor : level P r x = height P r (corner u)/6)
    (join : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) g p)) x)
    (full : ∀ e, atVertex x e → load P F e = 1)
    (occ : ∀ q, 0 < occupancyQ P F q)
    {s : Face G → Bool} {k : ℕ} (pos : 0 < k)
    (above : height P r (corner t)/6 ≤ k) (below : k < level P r x)
    (cut : MixedLevelCut F s (k : ℚ)) (zero : charge P s (!s r) = 0)
    (M : Perfect G) (internal : ∀ y, Strict s (!s r) y → Strict s (!s r) (M.mate y))
    {b : Fin n} (black : P.part b = false) (bk : level P r b = k+1)
    (moved : g b ≠ initial P r b)
    (hit : ∃ e : Edge G, atVertex b e ∧ BondEdge s e) :
    ∃ (a d : Face G) (w : Fin n), Inward P r a d b w ∧ s a = s r ∧
      let S : Face G → Bool := fun q => if q = a then !s r else s q
      MixedLevelCut f S (k : ℚ) ∧ Strict S (!S r) b ∧
      (∀ q : Face G, S q = !S r ↔
        ∃ y ∈ q.val, Branch411.repairedHigh r f S k y = true) ∧
      charge P S (!S r) ∈ ({-1,0} : Finset ℤ) ∧
      (regularGateAdded P r s a false = {b}) ∧
      (regularGateAdded P r s a true).card ≤ 1 ∧
      boundaryLength (G := G) (highShore P r S k) ∈ ({6,9} : Finset ℕ) ∧
      (charge P S (!S r) = 0 → boundaryLength (G := G) (highShore P r S k) = 6) ∧
      ((∀ y, Strict S (!S r) y → Strict S (!S r) (M.mate y)) ↔ Strict S (!S r) (M.mate b)) := by
  classical
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rcases rep.aBands (j+2) with fixed|⟨a,d,b',w,mv,b'k,wk,values⟩
  · exact (moved (fixed b bk)).elim
  have bw : b ≠ w := fun eq => by simp [eq,mv.white] at black
  have eq : b = b' := Classical.byContradiction (fun ne =>
    moved (by simpa [ne,bw] using values b bk))
  subst b'
  have aBand := (mv.band P r).1
  have reg : arity P r a = 1 := by
    have positive := inward_source_arity_pos P r mv
    by_cases large : 2 ≤ arity P r a
    · have e := mixed_unique_integer_saddle P r sq integer fractional a large
      rw [e] at aBand
      omega
    · omega
  have ar : a ≠ r := by
    intro eq
    rw [eq,root_height] at aBand
    omega
  obtain ⟨aRoot,bValue,rim,z,za,zWhite,_,_,zRoot⟩ := mixed_regular_black_gate_root_rim P r rep
    anchor join full pos below cut (occ a) mv reg bk values hit
  obtain ⟨m,ray⟩ := rep.source
  have projected : MixedLevelCut (Branch222.combine (initial P r) f g) s (j.succ : ℚ) :=
    (rep.boundary_reductions (join ▸ full) (join ▸ cut)).1
      (by rw [←anchor]; exact_mod_cast below)
  obtain ⟨_,y₀,y₁,yy,legs⟩ := mixed_next_black_gate_has_two_lower_legs P r ray rep.aBands
    projected mv bk values hit
  obtain ⟨source,bFar,keep,fresh⟩ := mixed_regular_black_gate_rollback P r ray rep.aBands
    projected mv bk values aRoot rim hit
  have localLegs (v : Fin n) (hv : v = y₀ ∨ v = y₁) :
      v ∈ G.neighbors b ∧ ∃ e : Edge G, atVertex b e ∧ atVertex v e ∧ BondEdge s e := by
    obtain ⟨ad,_,_,_,e,be,ve,_,cross⟩ := legs v hv
    exact ⟨ad,e,be,ve,cross⟩
  obtain ⟨onlyBlack,_⟩ := mixed_regular_gate_added_vertices P r mv aRoot za zWhite zRoot yy localLegs bFar
  obtain ⟨cap,minSix,⟨scale,scaled⟩,width⟩ := mixed_regular_gate_perimeter P r ray rep.aBands integer above sq
    noThree zero mv bk values ar aRoot rim hit projected onlyBlack
  let S : Face G → Bool := fun q => if q = a then !s r else s q
  have sr : S r = s r := by simp [S,ar.symm]
  have mass := mixed_regular_black_gate_charge P r (s := s) ar
  change charge P S (!S r) = _ at mass
  rw [zero,onlyBlack,Finset.card_singleton] at mass
  have chargeCases : charge P S (!S r) ∈ ({-1,0} : Finset ℤ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  let len := boundaryLength (G := G) (highShore P r S (j+1))
  have widthCases : len ∈ ({6,9} : Finset ℕ) := by
    change 6 ≤ len at minSix
    change (len : ℤ) = 3*scale at scaled
    change (len : ℤ) ≤ 6 - 3*charge P S (!S r) at width
    simp only [Finset.mem_insert,Finset.mem_singleton] at chargeCases ⊢
    omega
  have six (balanced : charge P S (!S r) = 0) : len = 6 := by
    change 6 ≤ len at minSix
    change (len : ℤ) ≤ 6 - 3*charge P S (!S r) at width
    omega
  have covers (q : Face G) : S q = !S r ↔
      ∃ y ∈ q.val, Branch411.repairedHigh r f S j.succ y = true := by
    constructor
    · intro side
      by_cases qa : q = a
      · subst q
        have high : (j.succ : ℚ) < f b := by rw [bValue]; linarith
        exact ⟨b,mv.start.onFace,decide_eq_true ⟨high,by rwa [sr]⟩⟩
      have old : s q = !s r := by simpa [S,qa,sr] using side
      obtain ⟨y,yq,yStrict,yOff⟩ := occupied_strict P cut q (occ q)
      have high : (j.succ : ℚ) < f y := by
        apply lt_of_not_ge
        intro low
        have min : (level P r y : ℚ) ≤ f y := by
          rcases ray.range P r y with hv|hv <;> unfold Branch411.initial at hv <;> linarith
        have ly : level P r y ≤ j.succ := by exact_mod_cast min.trans low
        have yx : y ≠ x := fun eq => by rw [eq] at ly; omega
        have pFix := rep.bLow y (by omega)
        let H := Branch222.combine (initial P r) f g
        have eq : F y = H y := by simp [join,H,anchorPotential,Branch222.combine,yx,pFix]
        have hLe : H y ≤ f y := by
          rcases rep.aBands.range P r y with same|down <;> unfold H Branch222.combine <;> linarith
        have under : H y < (j.succ : ℚ) :=
          lt_of_le_of_ne (hLe.trans low) (eq ▸ yOff)
        have projected' : MixedLevelCut H s ((j : ℚ)+1) := by simpa [Nat.cast_succ] using projected
        have root := mixed_source_inward_low_shore P r ray rep.aBands projected' y
          (by simpa [Nat.cast_succ] using under) q yq
        rw [root] at old
        cases sr' : s r <;> simp [sr'] at old
      exact ⟨y,yq,decide_eq_true ⟨high,by rw [sr]; exact keep _ (old ▸ yStrict)⟩⟩
    · rintro ⟨y,yq,hy⟩
      exact (of_decide_eq_true hy).2 q yq
  refine ⟨a,d,w,mv,aRoot,source,?_,covers,chargeCases,onlyBlack,cap,widthCases,six,?_⟩
  · change Strict S (!S r) b
    rw [sr]
    exact bFar
  · change ((∀ y, Strict S (!S r) y → Strict S (!S r) (M.mate y)) ↔ Strict S (!S r) (M.mate b))
    rw [sr]
    refine ⟨fun hs => hs b bFar,?_⟩
    intro mate v vf
    by_cases vold : Strict s (!s r) v
    · exact keep _ (internal v vold)
    have vFace := fresh v vf vold
    cases col : P.part v
    · have mem : v ∈ regularGateAdded P r s a false := by
        simp [regularGateAdded,col,vFace,vold,S] at vf ⊢
        exact vf
      rw [onlyBlack,Finset.mem_singleton] at mem
      exact mem.symm ▸ mate
    · have mateOld : ¬Strict s (!s r) (M.mate b) := by
        intro old
        have bOld := internal _ old
        rw [M.invol] at bOld
        have h := aRoot.symm.trans (bOld a mv.start.onFace)
        cases rs : s r <;> simp [rs] at h
      have mateFace := fresh (M.mate b) mate mateOld
      have mateWhite : P.part (M.mate b) = true := by
        simp [P.cross _ _ (M.adjacent b),black]
      have vMem : v ∈ regularGateAdded P r s a true := by
        simpa [regularGateAdded,col,vFace,vold,S] using vf
      have mateMem : M.mate b ∈ regularGateAdded P r s a true := by
        simpa [regularGateAdded,mateWhite,mateFace,mateOld,S] using mate
      have same := Finset.card_le_one.mp cap v vMem _ mateMem
      rw [same,M.invol]
      exact bFar


/-- A balanced regular-gate rollback with two far A faces retains an
exceptional low arrival. The fractional terminal is therefore already
far on the actual, unflipped cut. -/
theorem mixed_regular_gate_balanced_source_terminal_far
    {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (sep : ¬Disk.AdjacentSquares G)
    {m j : ℕ} {u a : Face G} {f g : Fin n → ℚ}
    (ray : Branch411.Repaired P r m u f) (arm : InwardBands P r g)
    {s : Face G → Bool} (ah : height P r (corner a) = 6*(j+2))
    (cut : Branch411.MissedLevel (G := G) (Branch222.combine (initial P r) f g) j s)
    (rollback :
      let S : Face G → Bool := fun q => if q = a then !s r else s q
      Branch411.MissedLevel (G := G) f j S ∧
      (∀ q : Face G, S q = !S r ↔ ∃ y ∈ q.val, Branch411.repairedHigh r f S (j+1) y = true) ∧
      charge P S (!S r) = 0 ∧ 2 ≤ shoreCount S (!S r) A) :
    s u = !s r := by
  classical
  let S : Face G → Bool := fun q => if q = a then !s r else s q
  have ar : a ≠ r := fun eq => by rw [eq,root_height] at ah; omega
  have sr : S r = s r := by simp [S,ar.symm]
  obtain ⟨source,faces,zero,many⟩ := rollback
  have exceptional : ∃ q : Face G, height P r (corner q) ≤ 6*(j+1) ∧ S q ≠ S r := by
    apply Classical.byContradiction
    intro absent
    apply no_regular_fractional_below P r part ac bc cc ra sq sep ray source faces zero many
    intro q low
    exact Classical.byContradiction (fun diff => absent ⟨q,low,diff⟩)
  obtain ⟨q,low,diff⟩ := exceptional
  have qa : q ≠ a := fun eq => by rw [eq,ah] at low; omega
  have old : s q ≠ s r := by simpa [S,qa,sr] using diff
  have terminal := mixed_low_exception_takes_terminal P r ray arm cut low old
  rw [←terminal]
  cases sRoot : s r <;> cases side : s q <;> simp [sRoot,side] at old ⊢

/-- For the first A gate, the crossing is exactly through the saddle
side of the rhombus, and the black tip's matching edge crosses that side.
The split excludes the terminating ray's ordinary ear. -/
theorem mixed_first_black_gate_matching_remainder
    {t u : Face G} {v x : Fin n} {f g p F : Fin n → ℚ}
    (rep : MixedRepairs P r t u f g p)
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    (integer : 2 ≤ arity P r t) (fractional : Critical P r (center v))
    (sq : r.val.length = 4) (uRegular : arity P r u ≤ 1) (ur : u ≠ r)
    (anchor : level P r x = height P r (corner u)/6)
    (join : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) g p)) x)
    (full : ∀ e, atVertex x e → load P F e = 1)
    (atS : occupancyQ P F t = 1) (coveredU : 1 ≤ occupancyQ P F u)
    {s : Face G → Bool} {k : ℕ}
    (before : k+1 = height P r (corner t)/6) (below : k < level P r x)
    (cut : MixedLevelCut F s (k : ℚ))
    (M : Perfect G) (internal : ∀ b y, Strict s b y → Strict s b (M.mate y))
    {b : Fin n} (black : P.part b = false) (bk : level P r b = k+1)
    (moved : g b ≠ initial P r b)
    (hit : ∃ e : Edge G, atVertex b e ∧ BondEdge s e) :
    ∃ (d : Face G) (w : Fin n), Inward P r t d b w ∧ s t ≠ s d ∧
      (Branch411.ordinaryEars P r s k).card ≤ 1 ∧
      (∀ y ∈ Branch411.ordinaryEars P r s k, f y = initial P r y + 1) ∧
      ∃ e : Edge G, atVertex b e ∧ atVertex (M.mate b) e ∧ t ∈ sides e ∧
        selected P r e ∧ BondEdge s e := by
  classical
  have lowU : k < height P r (corner u)/6 := by rwa [←anchor]
  have order : height P r (corner t)/6 ≤ height P r (corner u)/6 := by omega
  obtain ⟨d,b',w,mv,bb,wb,values,_⟩ := rep.first_integer_rhombus P r c proper sq integer
    uRegular ur order anchor join atS coveredU
  have bw : b ≠ w := fun eq => by simp [eq,mv.white] at black
  have same : b = b' := Classical.byContradiction (fun ne =>
    moved (by simpa [ne,bw] using values b (bk.trans before)))
  subst b'
  obtain ⟨m,ray⟩ := rep.source
  have projected := (rep.boundary_reductions (join ▸ full) (join ▸ cut)).1
    (show (k : ℚ) < (height P r (corner u)/6 : ℕ) by exact_mod_cast lowU)
  have values' (y : Fin n) (hy : level P r y = k+1) := values y (hy.trans before)
  obtain ⟨noWhite,strict⟩ := mixed_next_inward_white_off_boundary P r ray rep.aBands
    projected mv (wb.trans before.symm) values'
  have targetStrict := strict d mv.target
  have wOff := ((mv.tips P r t).1.mpr rfl).2
  have shared (q : Face G) (bq : b ∈ q.val) (qt : q ≠ t) : s q = s d :=
    targetStrict q (other_corners_shared mv.across mv.start.onFace wOff bq qt)
  obtain ⟨e,be,cross⟩ := hit
  have faceSide (i : Edge G) (bi : atVertex b i) (cross : BondEdge s i) : t ∈ sides i := by
    apply Classical.byContradiction
    intro no
    have l := show left G i ∈ sides i by simp [sides]
    have h := show right G i ∈ sides i by simp [sides]
    have sl := shared _ (Branch222.endpoints_on_face bi l) (fun eq => no (eq ▸ l))
    have sr := shared _ (Branch222.endpoints_on_face bi h) (fun eq => no (eq ▸ h))
    exact cross (sl.trans sr.symm)
  have separation : s t ≠ s d := by
    intro eq
    have same (q : Face G) (bq : b ∈ q.val) : s q = s d := by
      by_cases qt : q = t
      · simpa [qt] using eq
      · exact shared q bq qt
    have l := Branch222.endpoints_on_face be (show left G e ∈ sides e by simp [sides])
    have h := Branch222.endpoints_on_face be (show right G e ∈ sides e by simp [sides])
    exact cross ((same _ l).trans (same _ h).symm)
  have ears := mixed_integer_previous_band_at_most_one_ear P r sq integer fractional mv
    before.symm targetStrict separation
  have raised (y : Fin n) (ear : y ∈ Branch411.ordinaryEars P r s k) :=
    mixed_integer_previous_band_ordinary_ear_raised P r sq integer fractional mv ray uRegular
      lowU before.symm targetStrict separation ear
  have mateOff : M.mate b ≠ w := by
    intro eq
    have mateB : M.mate w = b := by rw [←eq,M.invol]
    have strictB := internal (s d) w targetStrict
    rw [mateB] at strictB
    have l := Branch222.endpoints_on_face be (show left G e ∈ sides e by simp [sides])
    have h := Branch222.endpoints_on_face be (show right G e ∈ sides e by simp [sides])
    exact cross ((strictB _ l).trans (strictB _ h).symm)
  obtain ⟨_,y,z,yz,legs⟩ := mixed_next_black_gate_has_two_lower_legs P r ray rep.aBands
    projected mv bk values' ⟨e,be,cross⟩
  have mateLeg : M.mate b = y ∨ M.mate b = z := by
    apply Classical.byContradiction
    intro ne
    have cap := packing_length [M.mate b,w,y,z] (G.neighbors b)
      (by simp [mateOff,(not_or.mp ne).1,(not_or.mp ne).2,
        (legs y (.inl rfl)).2.1.symm,(legs z (.inr rfl)).2.1.symm,yz])
      (by simp [M.adjacent b,mv.across,(legs y (.inl rfl)).1,(legs z (.inr rfl)).1])
    simp [G.cubic] at cap
  obtain ⟨_,_,_,_,ie,ib,im,sel,cr⟩ := legs (M.mate b) mateLeg
  exact ⟨d,w,mv,separation,ears,raised,ie,ib,im,faceSide ie ib cr,sel,cr⟩

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_regular_gate_perimeter
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_next_black_gate_regular_remainder
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_regular_gate_balanced_source_terminal_far
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_first_black_gate_matching_remainder
