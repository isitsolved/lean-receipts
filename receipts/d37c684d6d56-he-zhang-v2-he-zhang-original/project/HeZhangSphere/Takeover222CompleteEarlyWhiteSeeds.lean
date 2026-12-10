import HeZhangSphere.Takeover222CompleteEarlyWhiteRelabel

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private late_white_plan_corner_eq from HeZhangSphere.Takeover222CompleteLateWhiteInner
open private late_white_seed_third_color late_white_outer_plan_slot from HeZhangSphere.Takeover222CompleteLateWhiteSeeds
open private wedge_is_regular from HeZhangSphere.Takeover222CompleteLateWhiteRim
open private early_white_seed_middle_addition from HeZhangSphere.Takeover222CompleteEarlyWhiteInner
open private old_regular_wedge_edge from HeZhangSphere.Takeover222CompleteOuterRise
open private incident_pair_crossing from HeZhangSphere.Branch222RelayLowerLabels
open private color_on_walk_edge from HeZhangSphere.Branch222FractionalCutGate

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem early_white_bridge_to_common_seed
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    {u v w b x : Fin n} {p t q a g h : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (early : level P r u < level P r v) (peak : CenterPeak P r w)
    (two : TwoThirds P r q b u a) (vg : u ∈ g.val) (vh : u ∈ h.val)
    (hH : height P r (corner h) = 6*(level P r u+1)) (gH : height P r (corner g) = 6*(level P r u+1))
    (g2 : classColor A B g = 2) (h1 : classColor A B h = 1) (gh : g ≠ h)
    (hReg : arity P r h = 1) (wedge : HighWedge P r h x)
    (hp : h ≠ p) (ht : h ≠ t) (hSide : cut.bond.shore h = !cut.bond.shore r)
    {e : Edge G} (on : e ∈ cut.bt) (he : h ∈ sides e) :
    cut.bond.shore g = !cut.bond.shore r ∧
      ∃ d ∈ cut.bt, sides d = {g,h} ∧ ¬selected P r d ∧ atVertex u d := by
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  obtain ⟨_,k,_,qHeight,vHeight⟩ := two_thirds_trace P r two
  have aHeight := two.low.trans qHeight
  have vk : level P r u = k := by unfold level; omega
  have ag : a ≠ g := fun eq => by rw [←eq,aHeight,vk] at gH; omega
  have ah : a ≠ h := fun eq => by rw [←eq,aHeight,vk] at hH; omega
  have a0 := late_white_seed_third_color proper vh vg two.opposite ah ag h1 g2
  have mem := cut.walkB.edges_on P r c 1 2 on he
  obtain ⟨d,dOn,hd,new⟩ := cut.walkB.inner_face_new_edge P r (by decide) mem hp ht
  have atV := early_white_seed_middle_addition P r two peak early hH hReg wedge vh new hd (record d dOn)
  have pick : ∃ f ∈ sides d, f ≠ h := by
    by_cases hl : left G d = h
    · have ne : right G d ≠ h := fun eq => proper d (congrArg c (hl.trans eq.symm))
      exact ⟨right G d,by simp [sides],ne⟩
    · exact ⟨left G d,by simp [sides],hl⟩
  obtain ⟨f,fd,fh⟩ := pick
  have vf := endpoints_on_face atV fd
  have eq : f = g := by
    rcases triangle_faces vg vh two.opposite gh ag.symm ah.symm vf with gg|hh|aa
    · exact gg
    · exact (fh hh).elim
    · rcases color_on_walk_edge P r cut.walkB dOn fd with col|col
      · exact ((by decide : (0 : ZMod 3) ≠ 1) (a0.symm.trans (aa ▸ col))).elim
      · exact ((by decide : (0 : ZMod 3) ≠ 2) (a0.symm.trans (aa ▸ col))).elim
  have ds : sides d = {g,h} := by
    have gd := eq ▸ fd
    have ne : left G d ≠ right G d := fun eq => proper d (congrArg c eq)
    have two : (sides d).card = 2 := by simp [sides,ne]
    have sub : ({g,h} : Finset (Face G)) ⊆ sides d := by intro a ma; aesop
    exact (Finset.eq_of_subset_of_card_le sub (by simpa [gh] using two.le)).symm
  have same : cut.bond.shore g = cut.bond.shore h := Classical.byContradiction fun diff =>
    new ((relay_crossing P cut.loads cut.bond.flat d ((incident_pair_crossing ds).mpr diff)).mpr
      (.inr (.inl dOn)))
  exact ⟨same.trans hSide,d,dOn,ds,new,atV⟩

/-- At the successor crossing, its two withdrawals use the same high
black vertex of the actual exterior seed. Both actual high seeds have
the nonroot label before the exterior seed is cleared. -/
theorem GuardedRelayResidual.early_white_successor_seeds
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (white : P.part u = true)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (outer : RelayNight222OuterStart P r u w p outerP)
    (startT : RelayNight222OuterStart P r v w t outerT)
    (starts : RelayNight222SharedStarts P r (classColor A B) 1 2 u v w innerU innerV)
    (inner : RelayNight222InnerSeed P r u w innerU)
    (atFloor : cut.bond.firstLayer = level P r u) (early : level P r u < level P r v)
    {a : Edge G} (fromSource : a ∈ cut.ab ∨ a ∈ cut.ca)
    (aOld : selected P r a) (aCross : cut.bond.shore (left G a) ≠ cut.bond.shore (right G a))
    (aLayer : oldEdgeLayer P r a = cut.bond.firstLayer)
    {e : Edge G} (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
    (old : selected P r e) (band : oldEdgeLayer P r e = cut.bond.firstLayer+1) :
    let j := level P r u+1
    ∃ (q a g h : Face G) (b x : Fin n) (d f : Edge G),
      TwoThirds P r q b u a ∧
      u ∈ g.val ∧ u ∈ h.val ∧ b ∈ g.val ∧ b ∈ h.val ∧ g ≠ h ∧
      height P r (corner g) = 6*j ∧ height P r (corner h) = 6*j ∧
      cut.bond.shore g = !cut.bond.shore r ∧ cut.bond.shore h = !cut.bond.shore r ∧
      Strand P r g (center w) ∧ Strand P r h (corner p) ∧
      classColor A B g = 2 ∧ classColor A B h = 1 ∧
      RelayNight222SourcePortOnWalk P r source.baseA u h cut.va cut.ab ∧
      arity P r h = 1 ∧ HighWedge P r h x ∧ d ≠ f ∧ h ∈ sides d ∧ h ∈ sides f ∧
      atVertex x d ∧ atVertex x f ∧
      (∀ z ∈ ({d,f} : Finset (Edge G)), selected P r z ∧ oldEdgeLayer P r z = j ∧
        cut.bond.shore (left G z) ≠ cut.bond.shore (right G z)) ∧
      (∀ z : Edge G, selected P r z → oldEdgeLayer P r z = j →
        cut.bond.shore (left G z) ≠ cut.bond.shore (right G z) → z = d ∨ z = f) := by
  classical
  let j := level P r u+1
  let K := 6*level P r u+4
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have r0 : c r = 0 := by simp [c,classColor,ra]
  have p1 : c p = 1 := (main_class_B_iff part).mpr pb
  have t2 : c t = 2 := (main_class_C_iff part).mpr tc
  have diff : c p ≠ c r := by rw [p1,r0]; decide
  have uLow : height P r (center u) ≤ K := by
    have phi := height_mod P r (center u)
    simp [phase,white] at phi
    dsimp [K]; unfold level; omega
  have order : height P r (center u) ≤ height P r (center v) := by unfold level at early; omega
  obtain ⟨_,_,apart,_⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none
    pb tc first second uv order uLow
  obtain ⟨d,f,df,dOn,fOn,slot,both,all⟩ := cut.early_white_successor_outer_pair P r part ac bc cc qa qb qc ra sq none
    uv pb tc first second white source record startT starts inner atFloor early fromSource aOld aCross aLayer
      cross old band
  obtain ⟨dOld,dBand,dCross⟩ := both d (by simp)
  obtain ⟨fOld,fBand,fCross⟩ := both f (by simp)
  obtain ⟨q,a,g,h,b,two,ug,gH,g2,gPlan,uh,bh,bg,gh,hH,hStrand,entry⟩ :=
    cut.early_white_inner_plan P r part ac bc cc qa qb qc ra sq none uv pb tc first second source white inner early
  have h1 := (hStrand.endpoint P r c proper).1.symm.trans p1
  have hPlan : StrandSlots P r h (corner p) outerP := by
    obtain ⟨z,seed,plan⟩ := outer
    have zH := seed.seed_height P r proper diff none
    have uz : u ∈ z.val := by
      cases seed with
      | third _ _ _ _ bad _ _ _ _ => simp [bad.black] at white
      | twoThirds _ _ _ uz _ _ _ _ => exact uz
    have eq := late_white_plan_corner_eq P r two uh ug (gPlan.route P r) hStrand hH gH
      (fun route => apart (via_symm route)) uz (plan.route P r) zH
    exact eq ▸ plan
  obtain ⟨x,wedge,hf,xf⟩ := late_white_outer_plan_slot P r hPlan hH slot
  have hd := cut.first_source_successor_on_seed P r entry h1 dOn dOld dBand
  have hr : h ≠ r := fun eq => diff (p1.trans (h1.symm.trans (congrArg c eq)))
  have hReg := wedge_is_regular P r none hr wedge
  have xd := old_regular_wedge_edge P r hH hReg wedge dOld hd
  have ht : h ≠ t := fun eq => (by decide : (1 : ZMod 3) ≠ 2) (h1.symm.trans ((congrArg c eq).trans t2))
  have hp : h ≠ p := fun eq => Nat.lt_asymm wedge.high
    (zero_arity_centers P r hr (eq.symm ▸ first.integer) x wedge.onFace)
  have atMin := atFloor.trans (min_eq_left early.le).symm
  have lateWhite : level P r v = cut.bond.firstLayer → P.part v = true := by intro eq; omega
  obtain ⟨low,lo,_,_,_,_,_,pair⟩ := cut.white_first_floor_source_pair P r first second atMin (fun _ => white) lateWhite
  obtain ⟨lc,ls,lb⟩ := (pair low).mpr (.inl rfl)
  have hSide := cut.first_source_crossing_seed P r entry atFloor lo ls lb lc
  obtain ⟨gSide,_⟩ := early_white_bridge_to_common_seed P r part ac bc cc cut record
    early second.fractional two ug uh hH gH g2 h1 gh hReg wedge hp ht hSide fOn hf
  exact ⟨q,a,g,h,b,x,d,f,two,ug,uh,bg,bh,gh,gH,hH,gSide,hSide,gPlan.route P r,hStrand,g2,h1,entry,hReg,wedge,df,
    hd,hf,xd,xf,both,all⟩

#print axioms GuardedRelayResidual.early_white_successor_seeds

end HeZhang.FacialMap.Sphere.Branch222
