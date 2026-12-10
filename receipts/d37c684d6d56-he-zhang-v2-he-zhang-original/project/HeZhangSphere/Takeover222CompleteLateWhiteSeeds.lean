import HeZhangSphere.Takeover222CompleteLateWhiteNext
import HeZhangSphere.Takeover222CompleteLateWhiteOuterSource

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private late_white_plan_corner_eq from HeZhangSphere.Takeover222CompleteLateWhiteInner
open private wedge_is_regular late_white_middle_seed_addition from HeZhangSphere.Takeover222CompleteLateWhiteRim
open private old_regular_wedge_edge from HeZhangSphere.Takeover222CompleteOuterRise
open private incident_pair_crossing from HeZhangSphere.Branch222RelayLowerLabels
open private high_peak_partition from HeZhangSphere.Takeover222CompleteHighShore
open private radial_corner_at_other_side from HeZhangSphere.RelayNight222MiddlePortRim
open private two_thirds_higher from HeZhangSphere.Branch222FractionalCutTrace
open private color_on_walk_edge from HeZhangSphere.Branch222FractionalCutGate

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem late_white_seed_third_color {c : Face G → ZMod 3}
    (proper : ∀ e, c (left G e) ≠ c (right G e))
    {v : Fin n} {g h a : Face G} (vg : v ∈ g.val) (vh : v ∈ h.val) (va : v ∈ a.val)
    (ag : a ≠ g) (ah : a ≠ h) (g1 : c g = 1) (h2 : c h = 2) : c a = 0 :=
  (by decide : ∀ x : ZMod 3, x ≠ 1 → x ≠ 2 → x = 0) _
    (fun eq => ag (around_distinct G c proper va vg (eq.trans g1.symm)))
    (fun eq => ah (around_distinct G c proper va vh (eq.trans h2.symm)))

private theorem late_white_outer_plan_slot {h t : Face G} {slot : ℕ → Option (Edge G)}
    (plan : StrandSlots P r h (corner t) slot) {j : ℕ}
    (heightH : height P r (corner h) = 6*j) {e : Edge G} (hit : slot j = some e) :
    ∃ x, HighWedge P r h x ∧ h ∈ sides e ∧ atVertex x e := by
  have idx : height P r (corner h)/6 = j := by omega
  cases plan with
  | peak => simp at hit
  | extend mv old atX onH rest =>
    simp [idx] at hit
    exact ⟨_,mv.start,hit ▸ onH,hit ▸ atX⟩

private theorem late_white_bridge_to_common_seed
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    {u v w b x : Fin n} {p t q a g h : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (early : level P r u < level P r v) (peak : CenterPeak P r w)
    (two : TwoThirds P r q b v a) (vg : v ∈ g.val) (vh : v ∈ h.val)
    (hH : height P r (corner h) = 6*(level P r v+1)) (gH : height P r (corner g) = 6*(level P r v+1))
    (g1 : classColor A B g = 1) (h2 : classColor A B h = 2) (gh : g ≠ h)
    (hReg : arity P r h = 1) (wedge : HighWedge P r h x)
    (hp : h ≠ p) (ht : h ≠ t) (hSide : cut.bond.shore h = !cut.bond.shore r)
    {e : Edge G} (on : e ∈ cut.bt) (he : h ∈ sides e) :
    cut.bond.shore g = !cut.bond.shore r ∧
      ∃ d ∈ cut.bt, sides d = {g,h} ∧ ¬selected P r d ∧ atVertex v d := by
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  obtain ⟨_,k,_,qHeight,vHeight⟩ := two_thirds_trace P r two
  have aHeight := two.low.trans qHeight
  have vk : level P r v = k := by unfold level; omega
  have ag : a ≠ g := fun eq => by rw [←eq,aHeight,vk] at gH; omega
  have ah : a ≠ h := fun eq => by rw [←eq,aHeight,vk] at hH; omega
  have a0 := late_white_seed_third_color proper vg vh two.opposite ag ah g1 h2
  have mem := cut.walkB.edges_on P r c 1 2 on he
  obtain ⟨d,dOn,hd,new⟩ := cut.walkB.inner_face_new_edge P r (by decide) mem hp ht
  have atV := late_white_middle_seed_addition P r two peak early hH hReg wedge vh new hd (record d dOn)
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
theorem GuardedRelayResidual.late_white_successor_seeds
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (white : P.part v = true)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (outer : RelayNight222OuterStart P r v w t outerT) (inner : RelayNight222InnerSeed P r v w innerV)
    (early : level P r u < cut.bond.firstLayer) (late : cut.bond.firstLayer = level P r v)
    (long : level P r v < level P r w)
    {H : ℕ} (past : height P r (center u) ≤ H) (near : H < 6*cut.bond.firstLayer)
    (mother : ∃ z, (z = corner t ∨ z = center w) ∧ ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner q) z)
    {e : Edge G} (cross : cut.bond.shore (left G e) ≠ cut.bond.shore (right G e))
    (old : selected P r e) (band : oldEdgeLayer P r e = level P r v+1) :
    let j := level P r v+1
    ∃ (q a g h : Face G) (b x : Fin n) (d f : Edge G),
      TwoThirds P r q b v a ∧
      v ∈ g.val ∧ v ∈ h.val ∧ b ∈ g.val ∧ b ∈ h.val ∧ g ≠ h ∧
      height P r (corner g) = 6*j ∧ height P r (corner h) = 6*j ∧
      cut.bond.shore g = !cut.bond.shore r ∧ cut.bond.shore h = !cut.bond.shore r ∧
      Strand P r g (center w) ∧ Strand P r h (corner t) ∧
      classColor A B g = 1 ∧ classColor A B h = 2 ∧
      RelayNight222SourcePortOnWalk P r source.baseC v h cut.vc.reverse cut.ca.reverse ∧
      arity P r h = 1 ∧ HighWedge P r h x ∧ d ≠ f ∧ h ∈ sides d ∧ h ∈ sides f ∧
      atVertex x d ∧ atVertex x f ∧
      (∀ z ∈ ({d,f} : Finset (Edge G)), selected P r z ∧ oldEdgeLayer P r z = j ∧
        cut.bond.shore (left G z) ≠ cut.bond.shore (right G z)) ∧
      (∀ z : Edge G, selected P r z → oldEdgeLayer P r z = j →
        cut.bond.shore (left G z) ≠ cut.bond.shore (right G z) → z = d ∨ z = f) := by
  classical
  let j := level P r v+1
  let K := 6*level P r v+4
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have r0 : c r = 0 := by simp [c,classColor,ra]
  have p1 : c p = 1 := (main_class_B_iff part).mpr pb
  have t2 : c t = 2 := (main_class_C_iff part).mpr tc
  have diff : c t ≠ c r := by rw [t2,r0]; decide
  have uLow : height P r (center u) ≤ K := by dsimp [K]; unfold level at early late ⊢; omega
  have vLow : height P r (center v) ≤ K := by
    have phi := height_mod P r (center v)
    simp [phase,white] at phi
    dsimp [K]; unfold level; omega
  obtain ⟨_,_,_,apart⟩ := high_peak_partition P r part ac bc cc qa qb qc ra sq none pb tc first second uv uLow vLow
  obtain ⟨d,f,df,dOn,fOn,slot,both,all⟩ := cut.late_white_successor_outer_pair P r part ac bc cc qa qb qc ra sq none
    uv pb tc first second white source record inner early late long past near mother cross old band
  obtain ⟨dOld,dBand,dCross⟩ := both d (by simp)
  obtain ⟨fOld,fBand,fCross⟩ := both f (by simp)
  obtain ⟨q,a,g,h,b,two,vg,gH,g1,gPlan,vh,bh,bg,gh,hH,hStrand,entry⟩ :=
    cut.white_late_inner_plan P r part ac bc cc qa qb qc ra sq none uv pb tc first second source white
      (inner white) (early.trans_eq late)
  have h2 := (hStrand.endpoint P r c proper).1.symm.trans t2
  have hPlan : StrandSlots P r h (corner t) outerT := by
    obtain ⟨z,seed,plan⟩ := outer
    have zH := seed.seed_height P r proper diff none
    have vz : v ∈ z.val := by
      cases seed with
      | third _ _ _ _ bad _ _ _ _ => simp [bad.black] at white
      | twoThirds _ _ _ vz _ _ _ _ => exact vz
    have eq := late_white_plan_corner_eq P r two vh vg (gPlan.route P r) hStrand hH gH
      (fun route => apart (via_symm route)) vz (plan.route P r) zH
    exact eq ▸ plan
  obtain ⟨x,wedge,hf,xf⟩ := late_white_outer_plan_slot P r hPlan hH slot
  have hd := cut.late_source_successor_on_seed P r entry h2 dOn dOld dBand
  have hr : h ≠ r := fun eq => diff (t2.trans (h2.symm.trans (congrArg c eq)))
  have hReg := wedge_is_regular P r none hr wedge
  have xd := old_regular_wedge_edge P r hH hReg wedge dOld hd
  have hp : h ≠ p := fun eq => (by decide : (2 : ZMod 3) ≠ 1) (h2.symm.trans ((congrArg c eq).trans p1))
  have ht : h ≠ t := fun eq => Nat.lt_asymm wedge.high
    (zero_arity_centers P r hr (eq.symm ▸ second.integer) x wedge.onFace)
  obtain ⟨low,lo,lc,ls,lb⟩ := cut.white_late_has_source_crossing P r part ac bc cc qa qb qc ra sq none
    uv pb tc first second white record early late long past near mother
  have hSide := cut.late_source_crossing_seed P r entry late lo ls lb lc
  obtain ⟨gSide,_⟩ := late_white_bridge_to_common_seed P r part ac bc cc cut record
    (early.trans_eq late) second.fractional two vg vh hH gH g1 h2 gh hReg wedge hp ht hSide fOn hf
  exact ⟨q,a,g,h,b,x,d,f,two,vg,vh,bg,bh,gh,gH,hH,gSide,hSide,gPlan.route P r,hStrand,g1,h2,entry,hReg,wedge,df,
    hd,hf,xd,xf,both,all⟩

#print axioms GuardedRelayResidual.late_white_successor_seeds

end HeZhang.FacialMap.Sphere.Branch222
