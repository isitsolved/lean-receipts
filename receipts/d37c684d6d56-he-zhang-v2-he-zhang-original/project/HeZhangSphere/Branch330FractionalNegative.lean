import HeZhangSphere.Branch330
import HeZhangSphere.Branch330FractionalAnchorMate
import HeZhangSphere.Branch330FractionalAnchorRollback

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
open private plateauBlacks from HeZhangSphere.Branch330FractionalBondsUpper
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)


set_option maxHeartbeats 420000 in
/-- A nine-edge inward rollback of charge minus one saturates the two
available white plateau positions. The ordinary ear and the lowered
white vertex are strict, and no black plateau vertex is strict. -/
theorem negative_nine_inward_plateau {h : Fin n → ℚ} (bands : InwardBands P r h)
    (bin : Binary P h) (fixedZero : ∀ v, level P r v = 0 → h v = 0)
    {s : Face G → Bool} {k : ℕ} {p : Fin n → ℕ} (cast : ∀ v, (p v : ℚ) = h v)
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      h (src G e) = (k : ℚ) ∧ h (dst G e) = (k : ℚ))
    (negative : charge P s (!s r) = -1)
    (nine : boundaryLength (G := G) (highPart p s (!s r) k) = 9)
    (sq : r.val.length = 4) (stopped : EndedRay P r k) :
    ∃ (a d : Face G) (b w v : Fin n), Inward P r a d b w ∧ level P r b = k+1 ∧
      (∀ u, level P r u = k+1 →
        h u = initial P r u - (if u = b then 1 else 0) - (if u = w then 1 else 0)) ∧
      Branch411.ordinaryEars P r s k = {v} ∧ v ≠ w ∧ p v = k ∧ p w = k ∧
      (∀ u, p u = k → (Strict s (!s r) u ↔ u = v ∨ u = w)) := by
  classical
  let E := Branch411.ordinaryEars P r s k
  let W := plateauWhites P p s (!s r) k
  have capE : E.card ≤ 1 := stopped.ordinary_ear_count_at_or_above P r sq s le_rfl
  obtain ⟨q,val,div,cap,flatCap,delta,origin⟩ := bands.width_of_charge P r bin fixedZero cut
  have eqQ : q = p := funext fun v => Nat.cast_injective (R := ℚ) ((val v).trans (cast v).symm)
  subst q
  have many : 2 ≤ W.card := by
    rw [negative,nine] at delta
    change (9 : ℤ) ≤ -3 * (-1 : ℤ) + 3*(W.card : ℤ) at delta
    omega
  rcases bands (k+1) with flat|⟨a,d,b,w,mv,lb,lw,values⟩
  · have lim := flatCap flat
    rw [negative,nine] at lim
    change (9 : ℤ) ≤ -3 * (-1 : ℤ) + 3*(E.card : ℤ) at lim
    omega
  have sub : W ⊆ insert w E := by
    intro u hu
    rcases origin u hu with ordinary|⟨lu,moved⟩
    · exact Finset.mem_insert_of_mem ordinary
    have uw : P.part u = true := (Finset.mem_filter.mp hu).2.1
    have ub : u ≠ b := fun eq => by simp [eq,mv.start.black] at uw
    have same : u = w := by
      by_contra neq
      exact moved (by simpa [ub,neq] using values u lu)
    exact Finset.mem_insert.mpr (.inl same)
  have sup := Finset.card_le_card sub
  have insertCap := Finset.card_insert_le w E
  have sizeW : W.card = 2 := by omega
  have sizeE : E.card = 1 := by omega
  have eqSet : W = insert w E := Finset.eq_of_subset_of_card_le sub (by omega)
  obtain ⟨v,onlyV⟩ := Finset.card_eq_one.mp sizeE
  have vw : v ≠ w := by
    intro eq
    have impossible : W = {w} := by simp [eqSet,onlyV,eq]
    rw [impossible,Finset.card_singleton] at sizeW
    omega
  have vW : v ∈ W := by simp [eqSet,onlyV]
  have wW : w ∈ W := by simp [eqSet]
  have info {b : Fin n} (mem : b ∈ W) : P.part b = true ∧ p b = k ∧ Strict s (!s r) b :=
    (Finset.mem_filter.mp mem).2
  let B := inwardPlateauBlacks P r p s k
  have mass := inward_plateau_mass P r bands bin cast cut
  change 3*((W.card : ℤ) - B.card - charge P s (!s r)) =
    (boundaryLength (G := G) (highPart p s (!s r) k) : ℤ) at mass
  rw [sizeW,negative,nine] at mass
  have blackEmpty : B.card = 0 := by omega
  refine ⟨a,d,b,w,v,mv,lb,values,onlyV,vw,(info vW).2.1,(info wW).2.1,?_⟩
  intro u atK
  constructor
  · intro pure
    cases part : P.part u
    · have mem : u ∈ B := by simp [B,inwardPlateauBlacks,plateauBlacks,part,atK,pure]
      have pos := Finset.card_pos.mpr ⟨u,mem⟩
      omega
    · have mem : u ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _,part,atK,pure⟩
      rw [eqSet,onlyV,Finset.mem_insert,Finset.mem_singleton] at mem
      exact mem.symm
  · rintro (rfl|rfl)
    · exact (info vW).2.2
    · exact (info wW).2.2

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.negative_nine_inward_plateau

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The nine-edge case of an inward rollback has a seven-edge pure
shore. The shortening uses the actual ordinary ear and the actual
inward-repair ear, each with two retained high neighbors. -/
theorem negative_nine_inward_shortens_to_seven {h : Fin n → ℚ} (bands : InwardBands P r h)
    (bin : Binary P h) (fixedZero : ∀ v, level P r v = 0 → h v = 0)
    {s : Face G → Bool} {k : ℕ} {p : Fin n → ℕ} (cast : ∀ v, (p v : ℚ) = h v)
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      h (src G e) = (k : ℚ) ∧ h (dst G e) = (k : ℚ))
    (negative : charge P s (!s r) = -1)
    (nine : boundaryLength (G := G) (highPart p s (!s r) k) = 9)
    (sq : r.val.length = 4) (stopped : EndedRay P r k) :
    boundaryLength (G := G) (pureShore s (!s r)) = 7 := by
  classical
  obtain ⟨a,d,b,w,v,mv,lb,values,ear,vw,vk,wk,pure⟩ :=
    negative_nine_inward_plateau P r bands bin fixedZero cast cut negative nine sq stopped
  have ve : v ∈ Branch411.ordinaryEars P r s k := by simp [ear]
  have wp : Strict s (!s r) w := (pure w wk).mpr (.inr rfl)
  obtain ⟨u,e,q,white,uw,fan,ue,uq,ep,bp,uR,wR,du,dw,shape⟩ :=
    inward_gates_of_plateau P r bands cast cut sq stopped le_rfl mv lb values ve vk wp pure
  let R := highPart p s (!s r) k
  let T := Disk.adjoin R u
  have wT : T w = false := by simp [T,Disk.adjoin,show R w = false from wR,uw.symm]
  have nonadj : u ∉ G.neighbors w := by
    intro adj
    have cross := P.cross _ _ adj
    simp [white,mv.white] at cross
  have sameDegree : Disk.inwardDegree G T w = Disk.inwardDegree G R w :=
    Disk.adjoin_degree_same nonadj
  have first := Disk.adjoin_perimeter (G := G) R u uR
  have second := Disk.adjoin_perimeter (G := G) T w wT
  have firstLen : boundaryLength (G := G) T = 8 := by
    change boundaryLength (G := G) T + 2*Disk.inwardDegree G R u =
      boundaryLength (G := G) R + 3 at first
    rw [du,nine] at first
    omega
  rw [shape]
  change boundaryLength (G := G) (Disk.adjoin T w) = 7
  rw [sameDegree,dw,firstLen] at second
  omega

/-- At a far black anchor the first inward white cannot be strict after
rollback: the first move starts at a face incident to the retained
anchor. This excludes the nine-edge negative case. -/
theorem no_nine_black_anchor_rollback {x z : Fin n} {a t : Face G}
    (geometry : TwoThirds P r a x z t) {F : Fin n → ℚ}
    (data : FractionalBands P r x F) (first : AnchorFirstInward P r x F)
    (full : ∀ e, atVertex x e → load P F e = 1) (occ : ∀ g, 0 < occupancyQ P F g)
    {s : Face G → Bool} {k : ℕ} (junction : level P r x = k)
    (bound : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      F (src G e) = (k : ℚ) ∧ F (dst G e) = (k : ℚ))
    (far : Strict s (!s r) x) {p : Fin n → ℕ} (cast : ∀ v, (p v : ℚ) = F v)
    (sq : r.val.length = 4)
    (negative : let S := Branch411.restoreRoot r s a; charge P S (!S r) = -1)
    (nine : boundaryLength (G := G) (fun v => highPart p s (!s r) k v && decide (v ≠ x)) = 9) :
    False := by
  classical
  let S := Branch411.restoreRoot r s a
  obtain ⟨g,h,q,bin,bands,uses,stop,color,hLow,hHigh,val,cut,high⟩ :=
    fractional_black_anchor_rollback P r geometry data full occ junction bound far cast
  have fixedZero (v : Fin n) (vz : level P r v = 0) : h v = 0 := by
    rw [hLow v (by omega),initial,vz]; rfl
  have wide : boundaryLength (G := G) (highPart q S (!S r) k) = 9 := high ▸ nine
  obtain ⟨e,d,b,w,v,move,lb,values,ear,ne,vk,wk,pure⟩ :=
    negative_nine_inward_plateau P r bands bin fixedZero val cut negative wide sq stop
  have changeB : h b ≠ initial P r b := by
    intro eq
    have bw : b ≠ w := unequal G (dartOf G move.across)
    have h := values b lb
    simp [bw,eq] at h
    linarith
  have xe : x ∈ e.val := first _ _ _ _ move (lb.trans (by rw [junction]))
    (fun init => changeB ((hHigh b (by omega)).trans init))
  have bandA : height P r (corner a)/6 = k := by
    have radius := height_of_radius P r geometry.fan.2.1
    have pos := fan_black_high P r geometry.fan x geometry.fan.2.1 geometry.fan.1
    have modA := height_mod P r (corner a)
    simp [phase,geometry.fan.1] at radius modA
    unfold level at junction
    omega
  have ea : e ≠ a := by
    intro eq
    have levelE := (move.band P r).1
    rw [eq,bandA,lb] at levelE
    omega
  have root : S r = s r := by simp [S,Branch411.restoreRoot]
  have eFar : S e = !S r := by simpa [S,Branch411.restoreRoot,ea] using far e xe
  have wFar : Strict S (!S r) w := (pure w wk).mpr (.inr rfl)
  have bFar : Strict S (!S r) b := by
    intro j bj
    by_cases wj : w ∈ j.val
    · exact wFar j wj
    · have eq := ((move.tips P r j).1.mp ⟨bj,wj⟩)
      exact eq.symm ▸ eFar
  have bk : q b = k := by
    have num := (val b).trans (values b lb)
    have bw : b ≠ w := unequal G (dartOf G move.across)
    have eq : (q b : ℚ) = (k : ℚ) := by simpa [initial,lb,bw] using num
    exact_mod_cast eq
  rcases (pure b bk).mp bFar with bv|bw
  · have vWhite : P.part v = true := by
      change Branch411.ordinaryEars P r S k = {v} at ear
      have item : v ∈ Branch411.ordinaryEars P r S k := by rw [ear]; simp
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp item).1).2.2.2
    have color := move.start.black
    rw [bv,vWhite] at color
    contradiction
  · have ne : b ≠ w := unequal G (dartOf G move.across)
    exact ne bw

/-- For a separated regular point source, failed exact construction
forces the two-thirds black junction with a negative rollback, both
white neighbors on the low face strict, and remaining high boundary
exactly six. -/
theorem fractional_forcing_or_negative_junction
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {w : Fin n} (hit : Critical P r (center w))
    (regular : ∀ g : Face G, arity P r g < 2) (separate : ¬Disk.AdjacentSquares G) :
    cfSize G (2*A.length+B.length) ∨
      ∃ (x z : Fin n) (a t c : Face G) (F : Fin n → ℚ)
        (s : Face G → Bool) (M : Perfect G) (p : Fin n → ℕ),
        TwoThirds P r a x z t ∧ c.val ∈ C ∧ x ∈ c.val ∧ Binary P F ∧
        (supp P F).card = 2*A.length+B.length ∧
        (∀ g, occupancyQ P F g = 1 + (if g = c then 1 else 0)) ∧
        FractionalBands P r x F ∧ AnchorFirstInward P r x F ∧ (∀ e, atVertex x e → load P F e = 1) ∧
        (∃ g, s g = true) ∧ (∃ g, s g = false) ∧
        ConnectedSide (fun g => s g = true) ∧ ConnectedSide (fun g => s g = false) ∧
        (∀ b, charge P s b = 0 ∧ shoreCount s b A = shoreCount s b B ∧
          shoreCount s b A = shoreCount s b C + (if s c = b then 1 else 0)) ∧
        (∀ b v, Strict s b v → Strict s b (M.mate v)) ∧
        Strict s (!s r) x ∧ M.mate x ∈ a.val ∧ a.val.length = 6 ∧
        (∀ y ∈ G.neighbors x, y ∈ a.val → Strict s (!s r) y) ∧
        (∀ v, (p v : ℚ) = F v) ∧
        let k := level P r x
        let S := Branch411.restoreRoot r s a
        let R : Fin n → Bool := fun v => highPart p s (!s r) k v && decide (v ≠ x)
        BoundaryAt s p k ∧ p x = k+1 ∧ (∀ v ∈ G.neighbors x, p v = k) ∧
        charge P S (!S r) = -1 ∧
        boundaryLength (G := G) R = 6 ∧
        ∃ (g : Face G) (h : Fin n → ℚ) (q : Fin n → ℕ),
          Binary P h ∧ InwardBands P r h ∧ InwardUses P r g h ∧ EndedRay P r k ∧
          (∀ (d : Face G → ZMod 3), (∀ e : Edge G, d (left G e) ≠ d (right G e)) → d g ≠ d r) ∧
          (∀ v, level P r v ≤ k → h v = initial P r v) ∧
          (∀ v, k < level P r v → h v = F v) ∧ (∀ v, (q v : ℚ) = h v) ∧
          (∀ e : Edge G, S (left G e) ≠ S (right G e) →
            h (src G e) = (k : ℚ) ∧ h (dst G e) = (k : ℚ)) ∧
          highPart q S (!S r) k = R := by
  classical
  rcases fractional_forcing_or_black_junction P r part ac bc cc qa qb qc ra sq hit regular separate with
    done|⟨x,c,F,s,M,cm,cx,bin,cost,occ,data,first,full,yes,no,ct,cf,zero,internal,black,
      ⟨a,t,z,geometry⟩,far,p,cast,cut,px,neighbors,faces,width⟩
  · exact .inl done
  let k := level P r x
  have bound (e : Edge G) (ec : s (left G e) ≠ s (right G e)) :
      F (src G e) = (k : ℚ) ∧ F (dst G e) = (k : ℚ) := by
    obtain ⟨l,r⟩ := cut e ec
    exact ⟨(cast _).symm.trans (congrArg Nat.cast l),(cast _).symm.trans (congrArg Nat.cast r)⟩
  have covered (g : Face G) : 0 < occupancyQ P F g := by rw [occ]; split_ifs <;> norm_num
  have noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v) := by
    rintro ⟨R,len,left,right⟩
    exact no_three_seam part ac bc cc qa qb qc R len ⟨left,right⟩
  have lower : 6 ≤ boundaryLength (G := G) (fun v => highPart p s (!s r) k v && decide (v ≠ x)) := by
    change 6 ≤ boundaryLength (G := G) (fun v => highPart p s (!s r) (level P r x) v && decide (v ≠ x))
    rcases width with eq|eq
    · exact le_of_eq eq.symm
    · rw [eq]
      decide
  have mate := fractional_black_anchor_mate_on_low_face P r geometry data full covered rfl bound far M internal
  have rollback := fractional_black_anchor_rollback P r geometry data full covered rfl bound far cast
  rcases fractional_black_anchor_rollback_charge P r geometry data full covered rfl bound far M internal
      (zero _).1 with balanced|⟨hex,negative,white⟩
  · exact False.elim (no_balanced_fractional_black_anchor_rollback P r geometry data full covered rfl
      bound far cast lower sq (classColor A B) (classColor_proper part ac bc cc) separate noThree balanced)
  · have six : boundaryLength (G := G) (fun v => highPart p s (!s r) k v && decide (v ≠ x)) = 6 := by
      rcases width with six|nine
      · exact six
      · exact False.elim (no_nine_black_anchor_rollback P r geometry data first full covered rfl
          bound far cast sq negative nine)
    exact .inr ⟨x,z,a,t,c,F,s,M,p,geometry,cm,cx,bin,cost,occ,data,first,full,yes,no,ct,cf,zero,internal,
      far,mate,hex,white,cast,cut,px,neighbors,negative,six,rollback⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.negative_nine_inward_shortens_to_seven

#print axioms HeZhang.FacialMap.Sphere.Branch330.no_nine_black_anchor_rollback
#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_forcing_or_negative_junction

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
open private plateauBlacks from HeZhangSphere.Branch330FractionalBondsUpper
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

set_option maxHeartbeats 520000 in
/-- The six-edge case has a genuine ordinary ear. A lone inward white
could not account for the imbalance because its black partner would
also be strict on the restored shore. -/
theorem six_negative_black_junction_has_ordinary_ear {x z : Fin n} {a t : Face G}
    (geometry : TwoThirds P r a x z t) {F : Fin n → ℚ}
    (data : FractionalBands P r x F) (first : AnchorFirstInward P r x F)
    (full : ∀ e, atVertex x e → load P F e = 1) (occ : ∀ g, 0 < occupancyQ P F g)
    {s : Face G → Bool} {k : ℕ} (junction : level P r x = k)
    (bound : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      F (src G e) = (k : ℚ) ∧ F (dst G e) = (k : ℚ))
    (far : Strict s (!s r) x) {p : Fin n → ℕ} (cast : ∀ v, (p v : ℚ) = F v)
    (sq : r.val.length = 4)
    (negative : let S := Branch411.restoreRoot r s a; charge P S (!S r) = -1)
    (six : boundaryLength (G := G) (fun v => highPart p s (!s r) k v && decide (v ≠ x)) = 6) :
    (Branch411.ordinaryEars P r (Branch411.restoreRoot r s a) k).card = 1 := by
  classical
  let S := Branch411.restoreRoot r s a
  let E := Branch411.ordinaryEars P r S k
  obtain ⟨g,h,q,bin,bands,uses,stop,color,hLow,hHigh,val,cut,high⟩ :=
    fractional_black_anchor_rollback P r geometry data full occ junction bound far cast
  have fixedZero (v : Fin n) (vz : level P r v = 0) : h v = 0 := by
    rw [hLow v (by omega),initial,vz]; rfl
  have wide : boundaryLength (G := G) (highPart q S (!S r) k) = 6 := by rw [high]; exact six
  let W := plateauWhites P q S (!S r) k
  let K := inwardPlateauBlacks P r q S k
  have cap := stop.ordinary_ear_count_at_or_above P r sq S (k := k) le_rfl
  change E.card ≤ 1 at cap
  change E.card = 1
  by_contra other
  have empty : E = ∅ := Finset.card_eq_zero.mp (by omega)
  obtain ⟨q',val',div,width,flatWidth,wBound,origin⟩ :=
    bands.width_of_charge P r bin fixedZero cut
  have eq : q' = q := funext fun v => Nat.cast_injective (R := ℚ) ((val' v).trans (val v).symm)
  subst q'
  have balance := inward_plateau_mass P r bands bin val cut
  change 3*((W.card : ℤ) - K.card - charge P S (!S r)) =
    (boundaryLength (G := G) (highPart q S (!S r) k) : ℤ) at balance
  rw [negative,wide] at balance
  have many : 1 ≤ W.card := by omega
  obtain ⟨u,uW⟩ := Finset.card_pos.mp many
  have must (v : Fin n) (vW : v ∈ W) :
      level P r v = k+1 ∧ h v ≠ initial P r v := by
    rcases origin v vW with ear|via
    · have item : v ∈ E := ear
      rw [empty] at item
      simp at item
    · exact via
  rcases bands (k+1) with flat|⟨e,d,b,w,move,lb,lw,values⟩
  · exact (must u uW).2 (flat u (must u uW).1)
  have eqW (v : Fin n) (vW : v ∈ W) : v = w := by
    have white : P.part v = true := (Finset.mem_filter.mp vW).2.1
    have vb : v ≠ b := fun eq => by simp [eq,move.start.black] at white
    by_cases vw : v = w
    · exact vw
    · obtain ⟨lv,diff⟩ := must v vW
      exact False.elim (diff (by simpa [vb,vw] using values v lv))
  have wW : w ∈ W := (eqW u uW) ▸ uW
  have wp : Strict S (!S r) w := (Finset.mem_filter.mp wW).2.2.2
  have few : W.card ≤ 1 := (Finset.card_le_card (t := {w}) (fun v vm => Finset.mem_singleton.mpr
    (eqW v vm))).trans (by simp)
  have bw : b ≠ w := unequal G (dartOf G move.across)
  have changed : h b ≠ initial P r b := by
    intro eq
    have value := values b lb
    simp [eq,bw] at value
    linarith
  have xe : x ∈ e.val := first _ _ _ _ move (lb.trans (by rw [junction]))
    (fun init => changed ((hHigh b (by omega)).trans init))
  have bandA : height P r (corner a)/6 = k := by
    have radius := height_of_radius P r geometry.fan.2.1
    have pos := fan_black_high P r geometry.fan x geometry.fan.2.1 geometry.fan.1
    have modA := height_mod P r (corner a)
    simp [phase,geometry.fan.1] at radius modA
    unfold level at junction
    omega
  have ea : e ≠ a := by
    intro eq
    have levelE := (move.band P r).1
    rw [eq,bandA,lb] at levelE
    omega
  have eFar : S e = !S r := by simpa [S,Branch411.restoreRoot,ea] using far e xe
  have bp : Strict S (!S r) b := by
    intro j bj
    by_cases wj : w ∈ j.val
    · exact wp j wj
    · exact (((move.tips P r j).1.mp ⟨bj,wj⟩).symm) ▸ eFar
  have bK : q b = k := by
    have num := (val b).trans (values b lb)
    have eq : (q b : ℚ) = (k : ℚ) := by simpa [initial,lb,bw] using num
    exact_mod_cast eq
  have mem : b ∈ K := by simp [K,inwardPlateauBlacks,plateauBlacks,move.start.black,bK,bp]
  have black := Finset.card_pos.mpr ⟨b,mem⟩
  omega

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.six_negative_black_junction_has_ordinary_ear
