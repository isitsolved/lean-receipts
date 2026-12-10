import HeZhangSphere.RelayNight222MiddleEntry
import HeZhangSphere.Takeover222CompleteUpperShore
import HeZhangSphere.Takeover222CompleteInwardFlat

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private selected_layer_at_black high_join from HeZhangSphere.Takeover222CompleteHighProvenance
open private flat_white_is_peak via_strict_of_bounded from HeZhangSphere.Takeover222CompleteUpperShore
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers
open private local_color_pair_unique from HeZhangSphere.Split222RelayAboveTerminal
open private centered_old_unique from HeZhangSphere.Split222RelayBetween
open private cross_iff_slots from HeZhangSphere.Branch222FractionalCutLowTrace

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- In a first-floor cut with only centered withdrawals, the terminal
corners of both live source prefixes have the root label. Accordingly
neither terminal ear can be a strict vertex of the opposite shore. -/
theorem GuardedRelayResidual.centered_first_floor_strict_levels
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) (ra : r.val ∈ A)
    (sq : r.val.length = 4)
    {u v w : Fin n} {p t : Face G} (different : u ≠ v)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (source : RelayNight222Sources P r u v cut)
    (atFloor : cut.bond.firstLayer = min (level P r u) (level P r v))
    (noOuter : ∀ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
      selected P r e → oldEdgeLayer P r e = cut.bond.firstLayer → e ∉ cut.ab ∧ e ∉ cut.ca) :
    ∀ x, Strict cut.bond.shore (!cut.bond.shore r) x → cut.bond.firstLayer ≤ level P r x := by
  classical
  let k := cut.bond.firstLayer
  let c := classColor (G := G) A B
  obtain ⟨e,et,eh,eo,ek,_⟩ := cut.bond.firstCrossings true
  have eCross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) := by
    have dir : cut.bond.shore (tail P e) ≠ cut.bond.shore (head P e) := by simp [et,eh]
    cases co : P.part (src G e) <;> simpa [tail,head,co,ne_comm] using dir
  have centered (d : Edge G) (cross : cut.bond.shore (left G d) ≠ cut.bond.shore (right G d))
      (old : selected P r d) (band : oldEdgeLayer P r d = min (level P r u) (level P r v)) :
      d ∈ cut.bt ∧ (atVertex u d ∨ atVertex v d) := by
    have avoid := noOuter d cross old (band.trans atFloor.symm)
    have mid := ((relay_crossing P cut.loads cut.bond.flat d cross).mp old).resolve_left avoid.1
    have on := mid.resolve_right avoid.2
    exact ⟨on,guarded_middle_floor_removal P r cut.gate on old band⟩
  obtain ⟨_,d,_,g,_,du,gv,_,_,_,pair⟩ := centered_floor_crossings_form_pair P r different
    first second cut.loads cut.bond.flat eCross eo (ek.trans atFloor) centered
  obtain ⟨_,dOld,dBand⟩ := (pair d).mpr (.inl rfl)
  obtain ⟨_,gOld,gBand⟩ := (pair g).mpr (.inr rfl)
  rw [←atFloor] at dBand gBand
  obtain ⟨q,z,a,b,qu,zv,wa,wb,_,qh,zh,low⟩ :=
    relay_center_pair_low_ears P r different sq first second cut.bond du gv dOld gOld dBand gBand
  have uLayer := selected_layer_at_black P r dOld du qu.black
  have vLayer := selected_layer_at_black P r gOld gv zv.black
  have qFinal := source.terminalA q qu
  have zFinal := source.terminalC z zv
  rw [←uLayer,dBand] at qFinal
  rw [←vLayer,gBand] at zFinal
  have qRoot := relay_center_pair_source_prefix P r cut.bond cut.loads (by decide : (0 : ZMod 3) ≠ 1)
    cut.walkA cut.orderA (fun _ h => .inl h)
    (fun h on old band => Classical.not_not.mp (fun cross => (noOuter h cross old band).1 on))
    le_rfl qFinal
  have ordC : cut.vc.reverse.map (relayRank P r c 2) = List.range' 1 (cut.ca.reverse.length+1) := by
    simpa using cut.orderC
  have zRoot := relay_center_pair_source_prefix P r cut.bond cut.loads (by decide : (0 : ZMod 3) ≠ 2)
    (cut.walkC.reverse P r) ordC (fun _ h => .inr (.inr (List.mem_reverse.mp h)))
    (fun h on old band => Classical.not_not.mp (fun cross => (noOuter h cross old band).2 (List.mem_reverse.mp on)))
    le_rfl zFinal
  intro x pure
  by_contra! below
  have contra : cut.bond.shore r ≠ !cut.bond.shore r := by cases cut.bond.shore r <;> decide
  rcases (low x pure below).1 with rfl | rfl
  · exact contra (qRoot.symm.trans (pure q wa.1))
  · exact contra (zRoot.symm.trans (pure z wb.1))

/-- A crossed centered withdrawal flattens the repaired potential
on all three spokes of its original black third saddle. -/
theorem GuardedRelayResidual.centered_crossing_flattens_spokes
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C) (ra : r.val ∈ A)
    {u v w x : Fin n} {p t d : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (saddle : MixedPort P r x d w)
    {e : Edge G} (atX : atVertex x e) (old : selected P r e)
    (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e)) :
    ∀ y ∈ G.neighbors x, cut.F y = cut.bond.band := by
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have root : c r = 0 := by simp [c,classColor,ra]
  obtain ⟨q,third,_⟩ := mixed_centered_old_third P r saddle atX old
  have eOn := relay_bond_centered_removal_on_middle_walk P r proper root saddle cut.walkA cut.walkC atX old
    ((relay_crossing P cut.loads cut.bond.flat e cross).mp old)
  have atBand {z : Fin n} (edge : atVertex z e) : cut.F z = cut.bond.band :=
    edge.elim (fun eq => eq ▸ (cut.bond.flat e cross).1) (fun eq => eq ▸ (cut.bond.flat e cross).2)
  have flat {f : Edge G} (xOn : atVertex x f) : load P cut.F f = 0 := by
    by_cases sel : selected P r f
    · have eq := centered_old_unique P r saddle xOn atX sel old
      subst f
      have values := cut.bond.flat e cross
      simp [load,values.1,values.2]
    have faces : height P r (corner (left G f)) = height P r (corner (right G f)) :=
      (third.flat _ (endpoints_on_face xOn (by simp [sides]))).trans
        (third.flat _ (endpoints_on_face xOn (by simp [sides]))).symm
    have noA : f ∉ cut.ab := fun mem =>
      (cut.walkA.ordered_addition_has_distinct_heights P r (by decide) cut.orderA mem sel) faces
    have noB : f ∉ cut.bt := by
      intro mem
      have eq := local_color_pair_unique P r c proper xOn atX
        (cut.walkB.edge_colors P r mem) (cut.walkB.edge_colors P r eOn)
      exact sel (eq.symm ▸ old)
    have orderC : cut.vc.reverse.map (relayRank P r c 2) = List.range' 1 (cut.ca.reverse.length+1) := by
      simpa using cut.orderC
    have noC : f ∉ cut.ca := fun mem =>
      ((cut.walkC.reverse P r).ordered_addition_has_distinct_heights P r (by decide)
        orderC (List.mem_reverse.mpr mem) sel) faces
    have value := cut.loads f
    unfold initial at value
    rw [height_load,if_neg sel] at value
    simpa [toggle,noA,noB,noC] using value
  intro y xy
  let d := undirected (dartOf G xy)
  have pair : (src G d = x ∧ dst G d = y) ∨ (src G d = y ∧ dst G d = x) := by
    have pairEq : d.val.val = edge x y := edge_pair _
    unfold src dst
    rw [pairEq]
    unfold edge
    split <;> simp
  have f := flat (f := d) (pair.elim (fun eq => .inl eq.1) (fun eq => .inr eq.2))
  have white : P.part y = true := by simp [P.cross _ _ xy,third.black]
  have eq : cut.F x - cut.F y = 0 := by
    rcases pair with ⟨a,b⟩|⟨a,b⟩ <;> simpa [load,a,b,third.black,white] using f
  linarith [atBand atX]

private theorem uncrossed_walk_has_constant_shore
    {c : Face G → ZMod 3} {i j : ZMod 3} {p t : Face G} {vs es}
    (walk : RelayWalk P r c i j p t vs es) (s : Face G → Bool)
    (same : ∀ e ∈ es, s (left G e) = s (right G e)) : s p = s t := by
  induction walk with
  | nil => rfl
  | cons ends _ rest ih =>
    have low := (cross_iff_slots (s := s) ends).not.mp (not_not_intro (same _ (by simp)))
    exact (not_not.mp low).trans (ih (fun e on => same e (by simp [on])))

/-- If a centered first-floor omission stays within its first
old layer, both integer peaks are on the root shore. The nonroot
faces strictly above that layer occupy exactly the shared component. -/
theorem GuardedRelayResidual.centered_first_floor_high_shore
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (atFloor : cut.bond.firstLayer = min (level P r u) (level P r v))
    (noOuter : ∀ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
      selected P r e → oldEdgeLayer P r e = cut.bond.firstLayer → e ∉ cut.ab ∧ e ∉ cut.ca)
    (bounded : ∀ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
      level P r (src G e) ≤ cut.bond.firstLayer ∧ level P r (dst G e) ≤ cut.bond.firstLayer) :
    let k := cut.bond.firstLayer
    let s := cut.bond.shore
    let E (z : Site G) := 6*k+4 < height P r z
    s p = s r ∧ s t = s r ∧
    (∃ g, E (corner g) ∧ s g = !s r) ∧
    ∀ q, E (corner q) → (s q = !s r ↔ Via E (corner q) (center w)) := by
  classical
  dsimp only
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let E (z : Site G) := 6*k+4 < height P r z
  have agree (e : Edge G) (on : e ∈ cut.ab ∨ e ∈ cut.ca) : s (left G e) = s (right G e) := by
    by_contra cross
    have old := (relay_crossing P cut.loads cut.bond.flat e cross).mpr
      (on.imp id (fun b => Or.inr b))
    have lo := cut.bond.first e cross old
    have hi := bounded e cross
    have band : oldEdgeLayer P r e = k := by unfold oldEdgeLayer at *; omega
    exact on.elim (noOuter e cross old band).1 (noOuter e cross old band).2
  have pRoot := (uncrossed_walk_has_constant_shore P r cut.walkA s (fun e on => agree e (.inl on))).symm
  have tRoot := uncrossed_walk_has_constant_shore P r cut.walkC s (fun e on => agree e (.inr on))
  have same : level P r u = level P r v := by
    by_contra ne
    obtain ⟨e,on,cross,old,band⟩ := cut.first_floor_outer_crossing_of_unequal P r
      different ne first second atFloor
    exact on.elim (noOuter e cross old band).1 (noOuter e cross old band).2
  have ord : level P r u ≤ level P r v := same.le
  have uk : level P r u = k := by simp [k,atFloor,same]
  have vk : level P r v = k := same.symm.trans uk
  have hU : height P r (center u) ≤ 6*k+4 := by
    have rad := height_mod P r (center u)
    unfold level at uk
    cases col : P.part u <;> simp [phase,col] at rad <;> omega
  have hV : height P r (center v) ≤ 6*k+4 := by
    have rad := height_mod P r (center v)
    unfold level at vk
    cases col : P.part v <;> simp [phase,col] at rad <;> omega
  have order : height P r (center u) ≤ height P r (center v) ∨
      height P r (center v) ≤ height P r (center u) := le_total _ _
  have cover (x : Site G) (high : E x) :
      Via E x (corner p) ∨ Via E x (corner t) ∨ Via E x (center w) := by
    rcases order with le | le
    · exact (mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none pb tc
        first second different le hU).1 x high
    · have swap : (A ++ C ++ B).Perm G.faces := by
        simpa only [List.append_assoc] using
          ((List.perm_append_comm : (C ++ B).Perm (B ++ C)).append_left A).trans
          (by simpa only [List.append_assoc] using part)
      rcases (mixed_high_regions_after P r swap ac cc bc qa qc qb ra sq none tc pb
          second first different.symm le hV).1 x high with toT|toP|toW
      · exact .inr (.inl toT)
      · exact .inl toP
      · exact .inr (.inr toW)
  have clash : s r ≠ !s r := by cases s r <;> decide
  have highHome {q : Face G} (high : E (corner q)) (opp : s q = !s r) :
      Via E (corner q) (center w) := by
    rcases cover _ high with toP|toT|toW
    · exact (clash (pRoot.symm.trans ((via_strict_of_bounded P r bounded toP).symm.trans opp))).elim
    · exact (clash (tRoot.symm.trans ((via_strict_of_bounded P r bounded toT).symm.trans opp))).elim
    · exact toW
  have wLevel : k < level P r w := by
    have := upper_arm_floor P r (relay_shared_floors P r first second different ord).1
    omega
  have std := cut.centered_first_floor_strict_levels P r part ac bc cc ra sq different first second source atFloor noOuter
  obtain ⟨g,gSide⟩ : ∃ g, s g = !s r := by
    cases h : s r
    · simpa [h,s] using cut.bond.nonempty
    · simpa [h,s] using cut.bond.proper
  obtain ⟨x,_,xs,_⟩ := occupied_strict P cut.bond.flat g (by rw [cut.unit]; norm_num)
  have xp : Strict s (!s r) x := gSide ▸ xs
  obtain ⟨y,white,yp⟩ : ∃ y, P.part y = true ∧ Strict s (!s r) y := by
    cases color : P.part x
    · exact ⟨cut.bond.matching.mate x,by simp [P.cross _ _ (cut.bond.matching.adjacent x),color],
        cut.bond.paired _ x xp⟩
    · exact ⟨x,color,xp⟩
  have yLevel := std y yp
  obtain ⟨L⟩ := link_exists (G := G) y
  have above : ∃ a : Face G, y ∈ a.val ∧ 6*k < height P r (corner a) := by
    rcases yLevel.eq_or_lt with eq | hi
    · by_contra! away
      have peak := flat_white_is_peak P r white eq.symm away
      have unique := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2
      exact (Nat.ne_of_lt wLevel) (eq.trans (congrArg (level P r) (unique y peak)))
    · have bound := lower_relay_corner_height_ge_layer P r (rfl : level P r y = level P r y) (L.incident 0)
      exact ⟨_,L.incident 0,by omega⟩
  obtain ⟨a,ya,ah⟩ := above
  have mod := height_mod P r (corner a)
  simp [phase] at mod
  have aHigh : E (corner a) := by dsimp [E]; omega
  have aSide := yp a ya
  have aHome := highHome aHigh aSide
  refine ⟨pRoot,tRoot,⟨a,aHigh,aSide⟩,fun q high => ⟨highHome high,?_⟩⟩
  intro qHome
  have combined := high_join qHome (via_symm aHome)
  exact (via_strict_of_bounded P r bounded combined).trans aSide

#print axioms GuardedRelayResidual.centered_first_floor_strict_levels
#print axioms GuardedRelayResidual.centered_first_floor_high_shore
#print axioms GuardedRelayResidual.centered_crossing_flattens_spokes

end HeZhang.FacialMap.Sphere.Branch222
