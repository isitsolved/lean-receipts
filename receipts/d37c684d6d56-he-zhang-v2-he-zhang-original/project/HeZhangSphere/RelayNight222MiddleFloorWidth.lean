import HeZhangSphere.RelayNight222MiddleBounded
import HeZhangSphere.RelayNight222MiddleFloor

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330 Disk
open scoped Classical
open private relay_first_layer_pos from HeZhangSphere.Split222RelayBetween
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers
open private flat_white_is_peak from HeZhangSphere.Takeover222CompleteUpperShore
open private relay_walk_one_crossing from HeZhangSphere.RelayNight222MiddleBetween
open private uncrossed_walk_has_constant_shore from HeZhangSphere.RelayNight222MiddleCentered
open private high_join from HeZhangSphere.Takeover222CompleteHighProvenance
open private spoke_shore_constant from HeZhangSphere.Branch222RelayLowerShore
open private strict_above_bounded from HeZhangSphere.Takeover222CompleteUpperBounded
open private same_black_endpoint from HeZhangSphere.Branch330MainPathSingleton
open private first_saddle_black_transition_exposes_outer third_lost_white_count
  ringWhite ringBlack ringUpperBlack ringUpperBlack_card_lt ringUpperBlack_card_le
  rollback_charge_from_third_loss from HeZhangSphere.RelayNight222MiddleBounded

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The first-ring charge estimate uses only the actual first crossings.
Its lower bound therefore also applies before clearing successor seeds. -/
theorem GuardedRelayResidual.first_saddle_rollback_charge
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (floor : cut.bond.firstLayer = min (level P r u) (level P r v))
    (pureAt : ∀ x, Strict cut.bond.shore (!cut.bond.shore r) x → cut.bond.firstLayer ≤ level P r x)
    (fanSafe : ∀ {f : Face G} {x : Fin n}, Fan P r f x → level P r x = cut.bond.firstLayer →
      ∀ e : Edge G, atVertex x e → cut.bond.shore (left G e) = cut.bond.shore (right G e))
    :
    let k := cut.bond.firstLayer
    let s := cut.bond.shore
    let S (g : Face G) := if 6*k < height P r (corner g) then s g else s r
    (-1 : ℤ) ≤ charge P S (!S r) ∧
      (((∀ e ∈ cut.ab, selected P r e → oldEdgeLayer P r e = k → s (left G e) = s (right G e)) ∨
        (∀ e ∈ cut.ca, selected P r e → oldEdgeLayer P r e = k → s (left G e) = s (right G e)) ∨
        (∃ x, P.part x = false ∧ level P r x = k ∧ Strict s (!s r) x ∧
          ∀ g, x ∈ g.val → height P r (corner g) = 6*k)) → 0 ≤ charge P S (!S r)) := by
  classical
  let s := cut.bond.shore
  let k := cut.bond.firstLayer
  let hit (x : Fin n) (es : List (Edge G)) :=
    P.part x = false ∧ ∃ e ∈ es, atVertex x e ∧ selected P r e ∧ oldEdgeLayer P r e = k ∧
      s (left G e) ≠ s (right G e)
  let DA := Finset.univ.filter (fun x => hit x cut.ab)
  let DC := Finset.univ.filter (fun x => hit x cut.ca)
  have perList {es : List (Edge G)} (once : OneRemovalPerLayer P r es) :
      (Finset.univ.filter (fun x => hit x es)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨xb,e,eMem,eX,eOld,eBand,_⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨yb,d,dMem,dY,dOld,dBand,_⟩ := (Finset.mem_filter.mp hy).2
    have same := once e eMem eOld d dMem dOld (eBand.trans dBand.symm)
    exact same_black_endpoint eX (same.symm ▸ dY) xb yb
  have defects : (DA ∪ DC).card ≤ 2 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (perList source.onceA) (perList source.onceC))
  have below (g : Face G) (gh : height P r (corner g) < 6*k) : s g = s r :=
    cut.bond.root_shore_below_first_layer P r gh
  have wHigh : k < level P r w := by
    change cut.bond.firstLayer < level P r w
    by_cases order : level P r u ≤ level P r v
    · exact (floor.trans (min_eq_left order)).symm ▸
        upper_arm_floor P r (relay_shared_floors P r first second different order).1
    · have reverse := Nat.le_of_lt (Nat.lt_of_not_ge order)
      exact (floor.trans (min_eq_right reverse)).symm ▸
        upper_arm_floor P r (relay_shared_floors P r second first different.symm reverse).1
  have unique := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2
  have highWhite (x : Fin n) (white : P.part x = true) (lev : level P r x = k) :
      ∃ g : Face G, x ∈ g.val ∧ 6*k < height P r (corner g) := by
    apply Classical.byContradiction
    intro noHigh
    have flat (g : Face G) (xg : x ∈ g.val) : height P r (corner g) ≤ 6*k :=
      Nat.le_of_not_gt (fun h => noHigh ⟨g,xg,h⟩)
    exact (Nat.ne_of_gt wHigh) (unique x (flat_white_is_peak P r white lev flat) ▸ lev)
  have exposure (x : Fin n) (black : P.part x = false) (lev : level P r x = k)
      (low : ∃ g : Face G, x ∈ g.val ∧ height P r (corner g) = 6*k ∧ s g = !s r)
      (high : ∃ h : Face G, x ∈ h.val ∧ 6*k < height P r (corner h) ∧ s h = !s r) :
      Strict s (!s r) x ∨ x ∈ DA ∪ DC := by
    by_cases pure : Strict s (!s r) x
    · exact .inl pure
    right
    obtain ⟨g,xg,gh,gs⟩ := low
    obtain ⟨h,xh,hh,hs⟩ := high
    obtain ⟨a,xa,root⟩ : ∃ a : Face G, x ∈ a.val ∧ s a = s r := by
      apply Classical.byContradiction
      intro missing
      exact pure (fun a xa => (by decide : ∀ c d : Bool, c ≠ d → c = !d) _ _
        (fun eq => missing ⟨a,xa,eq⟩))
    obtain ⟨e,on,atX,old,cross,band⟩ := first_saddle_black_transition_exposes_outer P r part ac bc cc qa qb qc ra sq none
      pb tc first second cut (relay_first_layer_pos P r cut.bond) floor fanSafe black lev xg xh xa gh hh gs hs root
    apply Finset.mem_union.mpr
    rcases on with left|right
    · exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,black,e,left,atX,old,band,cross⟩)
    · exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,black,e,right,atX,old,band,cross⟩)
  have lossCount := third_lost_white_count P r (DA ∪ DC) highWhite exposure
  have active := ringUpperBlack_card_le P r s k
  let S (g : Face G) := if 6*k < height P r (corner g) then s g else s r
  have chargeBound : -1 ≤ charge P S (!S r) := by
    exact rollback_charge_from_third_loss P r (s := s) (k := k) (lossLimit := 1)
      (cut.bond.balanced _) pureAt below (by
        omega)
  refine ⟨chargeBound,?_⟩
  intro free
  have losses : ((ringWhite P r s k).card : ℤ) ≤ ((ringBlack P r s k).card : ℤ)+0 := by
    rcases free with noCross|noCross|⟨x,black,level',strict,flat⟩
    · have noA : DA = ∅ := by
        ext x
        have absent : x ∉ DA := by
          intro member
          obtain ⟨_,e,on,_,old,band,cross⟩ := (Finset.mem_filter.mp member).2
          exact cross (noCross e on old band)
        simpa using absent
      have limited : (DA ∪ DC).card ≤ 1 := by simpa [noA] using perList source.onceC
      omega
    · have noC : DC = ∅ := by
        ext x
        have absent : x ∉ DC := by
          intro member
          obtain ⟨_,e,on,_,old,band,cross⟩ := (Finset.mem_filter.mp member).2
          exact cross (noCross e on old band)
        simpa using absent
      have limited : (DA ∪ DC).card ≤ 1 := by simpa [noC] using perList source.onceA
      omega
    · have slack : (ringUpperBlack P r s k).card < (ringBlack P r s k).card :=
        ringUpperBlack_card_lt P r black level' strict flat
      omega
  simpa only [neg_zero] using rollback_charge_from_third_loss P r (s := s) (k := k) (lossLimit := 0)
    (cut.bond.balanced _) pureAt below losses

/-- Rolling back a bounded first saddle ring costs at most one unit
of charge. If one source has no withdrawal on the cut, or a flat
black vertex is strict, the rollback preserves nonnegative charge. -/
theorem GuardedRelayResidual.bounded_first_saddle_high_width
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (floor : cut.bond.firstLayer = min (level P r u) (level P r v))
    (pureAt : ∀ x, Strict cut.bond.shore (!cut.bond.shore r) x → cut.bond.firstLayer ≤ level P r x)
    (fanSafe : ∀ {f : Face G} {x : Fin n}, Fan P r f x → level P r x = cut.bond.firstLayer →
      ∀ e : Edge G, atVertex x e → cut.bond.shore (left G e) = cut.bond.shore (right G e))
    (bounded : ∀ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
      level P r (src G e) ≤ cut.bond.firstLayer ∧ level P r (dst G e) ≤ cut.bond.firstLayer) :
    let k := cut.bond.firstLayer
    let s := cut.bond.shore
    let R (x : Fin n) := decide (k < level P r x ∧ Strict s (!s r) x)
    boundaryLength (G := G) R ≤ 3+3*(fullEars P r (k+1)).card ∧
      (((∀ e ∈ cut.ab, selected P r e → oldEdgeLayer P r e = k → s (left G e) = s (right G e)) ∨
        (∀ e ∈ cut.ca, selected P r e → oldEdgeLayer P r e = k → s (left G e) = s (right G e)) ∨
        (∃ x, P.part x = false ∧ level P r x = k ∧ Strict s (!s r) x ∧
          ∀ g, x ∈ g.val → height P r (corner g) = 6*k)) →
        boundaryLength (G := G) R ≤ 3*(fullEars P r (k+1)).card) := by
  classical
  let s := cut.bond.shore
  let k := cut.bond.firstLayer
  let S (g : Face G) := if 6*k < height P r (corner g) then s g else s r
  let R := highShore P r S k
  have charges := cut.first_saddle_rollback_charge P r part ac bc cc qa qb qc ra sq none
    different pb tc first second source floor pureAt fanSafe
  have chargeBound : -1 ≤ charge P S (!S r) := charges.1
  obtain ⟨upper,kept⟩ := lower_bond_upper_rollback P r bounded
  have width := original_cut_boundary_le_ear_history P r upper (h := k+1) (by omega) le_rfl
  have bound : boundaryLength (G := G) R ≤ 3+3*(fullEars P r (k+1)).card := by
    change (boundaryLength (G := G) R : ℤ) ≤
      -3*charge P S (!S r)+3*((fullEars P r (k+1)).card : ℤ) at width
    omega
  have agree : (fun x => decide (k < level P r x ∧ Strict s (!s r) x)) = R := by
    funext x
    change decide (k < level P r x ∧ Strict s (!s r) x) =
      decide (k < level P r x ∧ Strict S (!S r) x)
    by_cases inside : k < level P r x ∧ Strict s (!s r) x
    · rw [decide_eq_true inside,decide_eq_true ⟨inside.1,(kept x inside.1).mpr inside.2⟩]
    · rw [decide_eq_false inside,decide_eq_false (fun h => inside ⟨h.1,(kept x h.1).mp h.2⟩)]
  dsimp only
  change boundaryLength (G := G) (fun x => decide (k < level P r x ∧ Strict s (!s r) x)) ≤
    3+3*(fullEars P r (k+1)).card ∧ _
  refine ⟨by rw [agree]; exact bound,?_⟩
  intro free
  have zeroCharge : 0 ≤ charge P S (!S r) := charges.2 free
  change boundaryLength (G := G) (fun x => decide (k < level P r x ∧ Strict s (!s r) x)) ≤
    3*(fullEars P r (k+1)).card
  rw [agree]
  change (boundaryLength (G := G) R : ℤ) ≤
    -3*charge P S (!S r)+3*((fullEars P r (k+1)).card : ℤ) at width
  omega

theorem GuardedRelayResidual.bounded_first_source_sides
    {A B C : List (List (Fin n))} {u v w : Fin n} {p t : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (bounded : ∀ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
      level P r (src G e) ≤ cut.bond.firstLayer ∧ level P r (dst G e) ≤ cut.bond.firstLayer) :
    let s := cut.bond.shore
    let k := cut.bond.firstLayer
    (s p = !s r ↔ ∃ e ∈ cut.ab, selected P r e ∧ oldEdgeLayer P r e = k ∧ s (left G e) ≠ s (right G e)) ∧
    (s t = !s r ↔ ∃ e ∈ cut.ca, selected P r e ∧ oldEdgeLayer P r e = k ∧ s (left G e) ≠ s (right G e)) := by
  classical
  let s := cut.bond.shore
  let k := cut.bond.firstLayer
  have sourceSide {c : Face G → ZMod 3} {i j : ZMod 3} {q : Face G} {vs es}
      (walk : RelayWalk P r c i j r q vs es) (simple : vs.Nodup) (once : OneRemovalPerLayer P r es)
      (inRelay : ∀ e ∈ es, e ∈ cut.ab ∨ e ∈ cut.bt ∨ e ∈ cut.ca) :
      s q = !s r ↔ ∃ e ∈ es, selected P r e ∧ oldEdgeLayer P r e = k ∧ s (left G e) ≠ s (right G e) := by
    have fromWalk {e : Edge G} (on : e ∈ es) (cross : s (left G e) ≠ s (right G e)) :
        selected P r e ∧ oldEdgeLayer P r e = k := by
      have old := (relay_crossing P cut.loads cut.bond.flat e cross).mpr (inRelay e on)
      have atLeast := cut.bond.first e cross old
      have atMost := bounded e cross
      exact ⟨old,by unfold oldEdgeLayer at *; omega⟩
    constructor
    · intro side
      apply Classical.byContradiction
      intro absent
      have eq := uncrossed_walk_has_constant_shore P r walk s (fun e on => by
        apply Classical.byContradiction
        intro cross
        exact absent ⟨e,on,(fromWalk on cross).1,(fromWalk on cross).2,cross⟩)
      exact (by decide : ∀ b : Bool, b ≠ !b) _ (eq.trans side)
    · rintro ⟨e,on,old,band,cross⟩
      have ne := relay_walk_one_crossing P r walk (walk.edge_nodup P r c i j simple) s on cross
        (fun d inWalk crossed => once d inWalk (fromWalk inWalk crossed).1 e on old
          ((fromWalk inWalk crossed).2.trans band.symm))
      exact (by decide : ∀ a b : Bool, a ≠ b → b = !a) _ _ ne
  refine ⟨sourceSide cut.walkA cut.simpleA source.onceA (fun e on => .inl on),?_⟩
  have back := cut.walkC.reverse P r
  have simpBack : cut.vc.reverse.Nodup := by simpa using cut.simpleC
  have onceBack : OneRemovalPerLayer P r cut.ca.reverse := by simpa [OneRemovalPerLayer] using source.onceC
  simpa using sourceSide back simpBack onceBack (fun e on => .inr (.inr (List.mem_reverse.mp on)))

private theorem bounded_high_corner_shore {s : Face G → Bool} {k : ℕ}
    (bounded : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      level P r (src G e) ≤ k ∧ level P r (dst G e) ≤ k)
    {a b : Face G} (path : Via (fun z => 6*k+4 < height P r z) (corner a) (corner b)) : s a = s b := by
  apply spoke_shore_constant (D := fun z => 6*k+4 < height P r z) _ path
  intro x xHigh q xq
  have higher : k < level P r x := by
    have rem := height_mod P r (center x)
    change 6*k+4 < height P r (center x) at xHigh
    unfold level
    cases color : P.part x <;> simp [phase,color] at rem <;> omega
  exact strict_above_bounded P r bounded higher xq

/-- Immediately above a bounded unequal first saddle, every retained
corner has the shore of its original exterior peak or of the component
containing the later saddle and its two endpoints. -/
theorem GuardedRelayResidual.bounded_unequal_first_high_regions
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (atFloor : cut.bond.firstLayer = level P r u) (order : level P r u < level P r v)
    (bounded : ∀ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
      level P r (src G e) ≤ cut.bond.firstLayer ∧ level P r (dst G e) ≤ cut.bond.firstLayer) :
    let k := cut.bond.firstLayer
    let s := cut.bond.shore
    let D (z : Site G) := 6*k+4 < height P r z
    (∀ g : Face G, 6*k < height P r (corner g) →
      (Via D (corner g) (corner p) ∧ s g = s p) ∨ (Via D (corner g) (corner t) ∧ s g = s t)) ∧
    (∀ g : Face G, w ∈ g.val → s g = s t) := by
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let H := 6*k+4
  let D (z : Site G) := H < height P r z
  have ordered : height P r (center u) ≤ height P r (center v) := by unfold level at order; omega
  have clear : height P r (center u) ≤ H := by
    have mod := height_mod P r (center u)
    dsimp [H,k]
    unfold level at atFloor
    cases color : P.part u <;> simp [phase,color] at mod <;> omega
  have vHigh : H < height P r (center v) := by
    dsimp [H,k]
    unfold level at order atFloor
    omega
  obtain ⟨cover,_,_,tw⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none pb tc
    first second different ordered clear
  have twPath := tw.mpr vHigh
  have wSide : ∀ g : Face G, w ∈ g.val → s g = s t := by
    intro g wg
    have strict (x : Fin n) (hx : D (center x)) (q : Face G) (xq : x ∈ q.val) : Strict s (s q) x := by
      have rem := height_mod P r (center x)
      have hi : k < level P r x := by
        dsimp [D,H] at hx
        unfold level
        cases color : P.part x <;> simp [phase,color] at rem <;> omega
      exact strict_above_bounded P r bounded hi xq
    have walk {z : Site G} (path : Relation.ReflTransGen (fun a b => Spoke a b ∧ D a ∧ D b) (corner t) z) :
        match z with
        | corner q => s q = s t
        | center x => Strict s (s t) x := by
      induction path with
      | refl => rfl
      | tail _ step prev =>
        obtain ⟨edge,_,dy⟩ := step
        cases edge with
        | out inc => exact prev ▸ strict _ dy _ inc
        | back inc => exact prev _ inc
        | across adj =>
          obtain ⟨q,_,_,xq,yq,_,_⟩ := edge_faces adj
          exact (prev q xq) ▸ strict _ dy q yq
    exact walk twPath.2 g wg
  refine ⟨?_,wSide⟩
  intro g gh
  have gHigh : D (corner g) := by
    have mod := height_mod P r (corner g)
    simp [phase] at mod
    dsimp [D,H]
    omega
  rcases cover _ gHigh with pPath|tPath|wPath
  · exact .inl ⟨pPath,bounded_high_corner_shore P r bounded pPath⟩
  · exact .inr ⟨tPath,bounded_high_corner_shore P r bounded tPath⟩
  · have path := high_join wPath (via_symm twPath)
    exact .inr ⟨path,bounded_high_corner_shore P r bounded path⟩

#print axioms GuardedRelayResidual.first_saddle_rollback_charge
#print axioms GuardedRelayResidual.bounded_first_saddle_high_width
#print axioms GuardedRelayResidual.bounded_unequal_first_high_regions

end HeZhang.FacialMap.Sphere.Branch222
