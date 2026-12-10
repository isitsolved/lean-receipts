import HeZhangSphere.RelayNight222MiddleFloorWhiteOuter
import HeZhangSphere.Assembly222OriginCompatibility
import HeZhangSphere.Takeover222CompleteLateWhiteInner

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private high_peak_partition from HeZhangSphere.Takeover222CompleteHighShore
open private high_join from HeZhangSphere.Takeover222CompleteHighProvenance
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers
open private third_neighbor_low_flanks from HeZhangSphere.RelayNight222MiddlePortRim
open private two_thirds_higher from HeZhangSphere.Branch222FractionalCutTrace
open private two_thirds_only_high_corners from HeZhangSphere.RelayNight222MiddleFloorPorts
open private white_late_high_face_flanks from HeZhangSphere.Takeover222CompleteLateWhiteRim

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem same_mixed_high_regions
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    {k : ℕ} (uk : level P r u = k) (vk : level P r v = k)
    (white : P.part v = true) :
    let D := fun z : Site G => 6*k+4 < height P r z
    (∀ z, D z → Via D z (corner p) ∨ Via D z (corner t) ∨ Via D z (center w)) ∧
    ¬Via D (corner p) (corner t) ∧ ¬Via D (corner p) (center w) ∧ ¬Via D (corner t) (center w) := by
  have uLow : height P r (center u) ≤ 6*k+4 := by
    have mod := height_mod P r (center u)
    unfold level at uk
    cases col : P.part u <;> simp [phase,col] at mod <;> omega
  have vLow : height P r (center v) ≤ 6*k+4 := by
    have mod := height_mod P r (center v)
    simp [phase,white] at mod
    unfold level at vk
    omega
  exact high_peak_partition P r part ac bc cc qa qb qc ra sq none pb tc first second uv uLow vLow

private theorem same_mixed_third_seed_wedge_high
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t q g : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (third : Third P r q u) {k : ℕ} (uk : level P r u = k) (vk : level P r v = k)
    (anchor : ∀ x ∈ G.neighbors u, level P r x = level P r u → cut.bond.band ≤ cut.F x)
    (gHeight : height P r (corner g) = 6*(k+1))
    (offT : ¬Via (fun z => 6*k+4 < height P r z) (corner g) (corner t))
    {b x : Fin n} (wedge : HighWedge P r g b) (xg : x ∈ g.val) (ux : x ∈ G.neighbors u) :
    cut.bond.band+1 ≤ cut.F b := by
  have xWhite : P.part x = true := by simp [P.cross _ _ ux,third.black]
  have xLevel : level P r x = level P r u := by
    have step := level_step r ux third.black
    have rad := height_of_radius P r xg
    simp [phase,xWhite] at rad
    have lower : k ≤ level P r x := by unfold level; omega
    omega
  have qHeight := (Third.corner_height_eq_layer P r third).trans (congrArg (fun j => 6*j) uk)
  have rise := cut.same_first_narrow_rise P r part ac bc cc qa qb qc ra sq none pb tc first second source
    uk vk gHeight wedge xg xWhite (third_neighbor_low_flanks P r third qHeight gHeight ux)
    (.inr ⟨q,third⟩) (.inl offT)
  linarith [anchor x ux xLevel]

/-- The actual white exterior and shared starts, their recorded slots, and
the live middle addition between the two starts. -/
theorem GuardedRelayResidual.same_mixed_white_seeds
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t seedP h : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (pPort : MixedPortSeed P r u p w seedP) (hPort : MixedPortSeed P r v t w h)
    (entry : RelayNight222SourcePortOnWalk P r source.baseC v h cut.vc.reverse cut.ca.reverse)
    (middle : ∀ e ∈ cut.bt, RelayNight222MiddleBand P r u v w p t e)
    {outerT innerV : ℕ → Option (Edge G)}
    (outer : RelayNight222OuterStart P r v w t outerT) (inner : RelayNight222InnerSeed P r v w innerV)
    {k : ℕ} (uk : level P r u = k) (vk : level P r v = k)
    (white : P.part v = true) (vBound : cut.bond.band ≤ cut.F v) :
    ∃ (q a g : Face G) (b : Fin n) (d : Edge G), TwoThirds P r q b v a ∧
      v ∈ g.val ∧ v ∈ h.val ∧ b ∈ g.val ∧ b ∈ h.val ∧ g ≠ h ∧
      height P r (corner g) = 6*(k+1) ∧ height P r (corner h) = 6*(k+1) ∧
      classColor A B g = 1 ∧ classColor A B h = 2 ∧
      StrandSlots P r g (center w) innerV ∧ StrandSlots P r h (corner t) outerT ∧
      d ∈ cut.bt ∧ sides d = {h,g} ∧ ¬selected P r d ∧ atVertex v d ∧
      (∀ x, HighWedge P r g x → cut.bond.band+1 ≤ cut.F x) ∧
      (∀ x, HighWedge P r h x → cut.F x = cut.F v) := by
  classical
  let c := classColor (G := G) A B
  let D (s : Site G) := 6*k+4 < height P r s
  have proper := classColor_proper part ac bc cc
  have r0 : c r = 0 := by simp [c,classColor,ra]
  have t2 : c t = 2 := (main_class_C_iff part).mpr tc
  have notRoot : c t ≠ c r := by rw [t2,r0]; decide
  obtain ⟨_,noPT,noPW,noTW⟩ := same_mixed_high_regions P r part ac bc cc qa qb qc ra sq none uv pb tc
    first second uk vk white
  have ord := uk.trans_le vk.ge
  have wHigh : k < level P r w := uk ▸ upper_arm_floor P r (relay_shared_floors P r first second uv ord).1
  have unique := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2
  obtain ⟨d,dOn,l,m,ds,dNew,dv,toT,toW⟩ := cut.walkB.white_saddle_added_component_edge P r proper first second
    pPort hPort middle none unique uk vk wHigh white noPT noTW
  cases hPort with
  | third _ _ _ _ bad _ _ _ _ => simp [bad.black] at white
  | @twoThirds b v w q a h g t two hg bh vh bg vg toOut toIn =>
    obtain ⟨_,i,_,qH,vH⟩ := two_thirds_trace P r two
    have ik : i = k := by unfold level at vk; omega
    rw [ik] at qH vH
    have heightOf {f : Face G} (bf : b ∈ f.val) (vf : v ∈ f.val) :
        height P r (corner f) = 6*(k+1) := by
      have rise := (two_thirds_higher P r two bf vf).1
      omega
    have gH := heightOf bg vg
    have hH := heightOf bh vh
    have gW : Via D (corner g) (center w) := strand_above P r toIn (by change 6*k+4 < _; omega)
    have hT : Via D (corner h) (corner t) := strand_above P r toOut (by change 6*k+4 < _; omega)
    have only {s : Face G} (vs : v ∈ s.val) (hi : 6*k < height P r (corner s)) : s = h ∨ s = g :=
      two_thirds_only_high_corners P r two hg bh bg vh vg qH vs hi
    have lEq : l = h := (only (endpoints_on_face dv (by simp [ds]))
      (show 6*k < height P r (corner l) by have := toT.1; dsimp [D] at this; omega)).resolve_right
        (fun eq => noTW (high_join (via_symm toT) (eq.symm ▸ gW)))
    have mEq : m = g := (only (endpoints_on_face dv (by simp [ds]))
      (show 6*k < height P r (corner m) by have := toW.1; dsimp [D] at this; omega)).resolve_left
        (fun eq => noTW (high_join (via_symm (eq.symm ▸ hT)) toW))
    have sidesD : sides d = {h,g} := by simpa only [lEq,mEq] using ds
    have h2 : c h = 2 := (toOut.endpoint P r c proper).1.symm.trans t2
    have q0 : c q = 0 := (fan_root_color P r c proper two.fan).trans r0
    have gq : g ≠ q := fun eq => two.outside (eq ▸ vg)
    have g0 : c g ≠ 0 := fun eq => gq (around_distinct G c proper bg two.fan.2.1 (eq.trans q0.symm))
    have g2 : c g ≠ 2 := fun eq => hg (around_distinct G c proper bh bg (h2.trans eq.symm))
    have g1 : c g = 1 := (by decide : ∀ x : ZMod 3, x ≠ 0 → x ≠ 2 → x = 1) _ g0 g2
    obtain ⟨f,fH,vf,plan⟩ := inner white
    have fW : Via D (corner f) (center w) := strand_above P r (plan.route P r) (by change 6*k+4 < _; omega)
    have fEq := (only vf (by omega)).resolve_left (fun eq => noTW (high_join (via_symm (eq.symm ▸ hT)) fW))
    obtain ⟨z,zPort,zPlan⟩ := outer
    have zH := zPort.seed_height P r proper notRoot none
    have vz : v ∈ z.val := by
      cases zPort with
      | third _ _ _ _ bad _ _ _ _ => simp [bad.black] at white
      | twoThirds _ _ _ vz _ _ _ _ => exact vz
    have zTo : Via D (corner z) (corner t) := strand_above P r (zPlan.route P r) (by change 6*k+4 < _; omega)
    have zEq := (only vz (by omega)).resolve_right (fun eq => noTW (high_join (via_symm zTo) (eq.symm ▸ gW)))
    refine ⟨q,a,g,b,d,two,vg,vh,bg,bh,hg.symm,gH,hH,g1,h2,fEq ▸ plan,zEq ▸ zPlan,
      dOn,sidesD,dNew,dv,?_,?_⟩
    · intro x wedge
      have notT : ¬Via D (corner g) (corner t) := fun route => noTW (high_join (via_symm route) gW)
      have notP : ¬Via D (corner g) (corner p) := fun route => noPW (high_join (via_symm route) gW)
      have gHeight : height P r (corner g) = 6*(level P r v+1) := by omega
      have rise := cut.same_first_narrow_rise P r part ac bc cc qa qb qc ra sq none pb tc first second source
        uk vk gH wedge vg white (white_late_high_face_flanks P r two rfl vg gHeight) (.inl notP) (.inl notT)
      linarith
    · intro x wedge
      have highs : ∀ f ∈ sides d, 6*level P r v < height P r (corner f) := by
        intro f on
        rw [sidesD,Finset.mem_insert,Finset.mem_singleton] at on
        rcases on with rfl|rfl <;> omega
      exact cut.white_other_outer_seed_wedge_value P r sq uv source.stopC source.stopA proper r0
        (.twoThirds two hg bh vh bg vg toOut toIn) entry white dOn dNew dv highs wedge

#print axioms GuardedRelayResidual.same_mixed_white_seeds

end HeZhang.FacialMap.Sphere.Branch222
