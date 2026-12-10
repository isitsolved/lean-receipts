import HeZhangSphere.Takeover222CompleteLateLongTerminal

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private isolated_high_corner StrandSlots.corner_height from HeZhangSphere.Takeover222CompleteOuterTerminal

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- A bounded omission at a white late saddle cannot survive the
two high faces of its actual two-thirds junction. -/
theorem GuardedRelayResidual.no_bounded_white_late_mother_cut
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (white : P.part v = true)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (startT : RelayNight222OuterStart P r v w t outerT)
    (early : level P r u < cut.bond.firstLayer)
    (late : cut.bond.firstLayer = level P r v) (long : level P r v < level P r w)
    {H : ℕ} (past : height P r (center u) ≤ H) (near : H < 6*cut.bond.firstLayer)
    (mother : ∃ z, (z = corner t ∨ z = center w) ∧ ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner q) z)
    (bounded : ∀ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
      level P r (src G e) ≤ cut.bond.firstLayer ∧ level P r (dst G e) ≤ cut.bond.firstLayer) : False := by
  let k := cut.bond.firstLayer
  let K := 6*k+4
  let s := cut.bond.shore
  obtain ⟨tSide,heightT,allHigh⟩ := cut.bounded_long_late_is_outer_cap P r part ac bc cc qa qb qc ra sq none
    noThree uv pb tc first second source record startT early late long past near mother bounded
  have tRoot : t ≠ r := by
    intro eq
    have zero : height P r (corner t) = 0 := eq.symm ▸ root_height P r
    omega
  have low (x : Fin n) (xt : x ∈ t.val) : height P r (center x) ≤ K := by
    have bound := zero_arity_centers P r tRoot second.integer x xt
    have rad := height_of_radius P r xt
    dsimp [K]
    cases color : P.part x <;> simp [phase,color] at rad <;> omega
  obtain ⟨e,on,cutE,eOld,eBand⟩ := cut.white_late_has_source_crossing P r part ac bc cc qa qb qc ra sq none
    uv pb tc first second white record early late long past near mother
  obtain ⟨_,q,z,b,d,two,_,_,_,_,value⟩ := cut.white_late_source_port_value P r part ac bc cc qa qb qc ra sq none
    uv pb tc first second white source early late past near on eOld eBand cutE
  have anchor : P.part v = true → ∃ q t : Face G, ∃ b : Fin n,
        TwoThirds P r q b v t ∧ cut.bond.band < cut.F b := fun _ => ⟨q,z,b,two,by linarith⟩
  obtain ⟨seed,port,plan⟩ := startT
  have proper := classColor_proper part ac bc cc
  have rColor : classColor (G := G) A B r = 0 := by simp [classColor,ra]
  have tColor : classColor A B t = 2 := (main_class_C_iff part).mpr tc
  have diff : classColor A B t ≠ classColor A B r := by rw [tColor,rColor]; decide
  have seedH := port.seed_height P r proper diff none
  have equal : seed = t := by
    have relation := StrandSlots.corner_height P r plan
    exact relation.2 (by omega)
  subst seed
  cases port with
  | third _ _ _ _ third _ _ _ _ => simp [third.black] at white
  | @twoThirds b0 v0 w0 a d0 g h t0 geom gh bg vg bh vh toT toW =>
    obtain ⟨_,j,_,aH,vH⟩ := two_thirds_trace P r geom
    have hHeight : height P r (corner h) = 6*(k+1) := by
      have away : h ≠ a := fun eq => geom.outside (eq ▸ vh)
      have hh := geom.fan.2.2 h bh away
      have hv := vH
      unfold level at late
      omega
    have hSide := cut.late_bounded_high_faces_agree P r sq uv first second early late bounded anchor
      geom.fan.1 bg bh (by omega) (by omega)
    have hOpp : s h = !s r := hSide.symm.trans tSide
    have hToT := allHigh h (by omega) hOpp
    exact gh (isolated_high_corner P r low hToT).symm

#print axioms GuardedRelayResidual.no_bounded_white_late_mother_cut

end HeZhang.FacialMap.Sphere.Branch222
