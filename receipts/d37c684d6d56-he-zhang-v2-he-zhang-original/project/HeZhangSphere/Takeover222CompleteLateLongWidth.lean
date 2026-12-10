import HeZhangSphere.Takeover222CompleteLateTransitions
import HeZhangSphere.Takeover222CompleteLateLongCount

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private third_lost_white_count ringWhite ringBlack ringUpperBlack ringUpperBlack_card_le from HeZhangSphere.RelayNight222MiddleBounded
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers
open private same_black_endpoint from HeZhangSphere.Branch330MainPathSingleton
open private flat_white_is_peak from HeZhangSphere.Takeover222CompleteUpperShore

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

open Classical in
/-- Restoring the last long saddle's first old ring leaves a primal
high shore with boundary zero. The high-face labels need
only agree locally at a transition black vertex. -/
theorem GuardedRelayResidual.bounded_long_late_width
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (early : level P r u < cut.bond.firstLayer)
    (late : cut.bond.firstLayer = level P r v) (long : level P r v < level P r w)
    {H : ℕ} (past : height P r (center u) ≤ H) (near : H < 6*cut.bond.firstLayer)
    (mother : ∃ z, (z = corner t ∨ z = center w) ∧ ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner q) z)
    (bounded : ∀ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
      level P r (src G e) ≤ cut.bond.firstLayer ∧ level P r (dst G e) ≤ cut.bond.firstLayer) :
    boundaryLength (G := G) (fun x => decide
      (cut.bond.firstLayer < level P r x ∧ Strict cut.bond.shore (!cut.bond.shore r) x)) = 0 := by
  classical
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let hit (e : Edge G) := e ∈ cut.ca ∧ selected P r e ∧ oldEdgeLayer P r e = k
  let old := Finset.univ.filter hit
  let blackAt (e : Edge G) := if P.part (src G e) then dst G e else src G e
  let defects := old.image blackAt
  have anchor (white : P.part v = true) : ∃ q t : Face G, ∃ b : Fin n,
      TwoThirds P r q b v t ∧ cut.bond.band < cut.F b := by
    obtain ⟨e,on,cutE,eOld,eBand⟩ := cut.white_late_has_source_crossing P r part ac bc cc qa qb qc ra sq none
      uv pb tc first second white record early late long past near mother
    obtain ⟨_,q,z,b,d,two,_,_,_,_,value⟩ := cut.white_late_source_port_value P r part ac bc cc qa qb qc ra sq none
      uv pb tc first second white source early late past near on eOld eBand cutE
    exact ⟨q,z,b,two,by linarith⟩
  have oldOne : old.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨aOn,aOld,aBand⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨bOn,bOld,bBand⟩ := (Finset.mem_filter.mp hb).2
    exact source.onceC a aOn aOld b bOn bOld (aBand.trans bBand.symm)
  have few : defects.card ≤ 1 := Finset.card_image_le.trans oldOne
  have blackContact {x : Fin n} {e : Edge G} (black : P.part x = false) (atX : atVertex x e) : blackAt e = x := by
    have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
    rcases atX with eq|eq
    · simp [blackAt,eq,black]
    · have col := P.cross _ _ adj
      have bit : P.part (src G e) = true := by cases tag : P.part (src G e) <;> simp_all
      simp [blackAt,bit,eq]
  have blackStrict (x : Fin n) (black : P.part x = false) (lev : level P r x = k)
      (low : ∃ g : Face G, x ∈ g.val ∧ height P r (corner g) = 6*k ∧ s g = !s r)
      (high : ∃ g : Face G, x ∈ g.val ∧ 6*k < height P r (corner g) ∧ s g = !s r) :
      Strict s (!s r) x ∨ x ∈ defects := by
    obtain ⟨g,xg,gh,gs⟩ := low
    obtain ⟨h,xh,hh,hs⟩ := high
    rcases cut.late_bounded_black_transition P r part ac bc cc qa qb qc ra sq none uv pb tc first second
      early late bounded anchor black lev xg xh gh hh gs hs with pure|⟨e,atX,eOld,eCut,eBand⟩
    · exact .inl pure
    · have fromC : e ∈ cut.ca := by
        rcases cut.long_late_floor_crossing_slot P r part ac bc cc qa qb qc ra sq none uv pb tc first second
          record early late long past near mother eCut eOld eBand with center|source|common
        · obtain ⟨q,third,hq⟩ := mixed_centered_old_third P r second.port center eOld
          have eq := same_black_endpoint atX center black third.black
          have low := (third.flat h (eq ▸ xh)).trans hq
          rw [eBand] at low
          omega
        · exact source
        · obtain ⟨a,d,b,z,move,_,_,tag⟩ := common.2.2
          obtain ⟨_,atB,asides⟩ := tag.2.resolve_right (fun eq => eq.1 eOld)
          have eq := same_black_endpoint atX atB black move.start.black
          have low := wedge_corners P r move.start (eq ▸ xh)
          have heightA := selected_at_height P r eOld asides
          change height P r (corner a) = 6*oldEdgeLayer P r e at heightA
          rw [eBand] at heightA
          omega
      exact .inr (Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fromC,eOld,eBand⟩,
        blackContact black atX⟩)
  have unique := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2
  have whiteHigh (x : Fin n) (white : P.part x = true) (lev : level P r x = k) :
      ∃ g : Face G, x ∈ g.val ∧ 6*k < height P r (corner g) := by
    by_contra! absent
    have eq := unique x (flat_white_is_peak P r white lev absent)
    rw [eq] at lev
    omega
  have pureAt (x : Fin n) (pure : Strict s (!s r) x) : k ≤ level P r x :=
    cut.late_floor_no_low_strict P r sq first source early late pure
  have ears : fullEars P r (k+1) = ∅ :=
    no_full_ear_after_both_mixed_saddles P r sq uv first second (by omega)
  have charge := third_lost_white_count P r (s := s) (k := k) defects whiteHigh blackStrict
  change 2*((ringWhite P r s k).card : ℤ) ≤ 2*((ringUpperBlack P r s k).card : ℤ) + (defects.card : ℤ) at charge
  have sub := ringUpperBlack_card_le P r s k
  have loss : (ringWhite P r s k).card ≤ (ringBlack P r s k).card := by omega
  have noneWithoutLow (x : Fin n) (white : P.part x = true) (lev : level P r x = k)
      (pure : Strict s (!s r) x) : ∃ g : Face G, x ∈ g.val ∧ height P r (corner g) = 6*k := by
    by_contra! absent
    have rem := height_mod P r (center x)
    simp [phase,white] at rem
    have on : x ∈ fullEars P r (k+1) := by
      apply (mem_fullEars P r).mpr
      refine ⟨white,by unfold level at lev; omega,?_⟩
      intro g xg
      have lower := lower_relay_corner_height_ge_layer P r lev xg
      have radius := height_of_radius P r xg
      simp [phase,white] at radius
      unfold level at lev
      have neq := absent g xg
      omega
    simp [ears] at on
  let W := plateauWhites P (level P r) s (!s r) k
  let B := Finset.univ.filter (fun x : Fin n => P.part x = false ∧ level P r x = k ∧ Strict s (!s r) x)
  have wLe : W.card ≤ (ringWhite P r s k).card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨white,lev,pure⟩ : P.part x = true ∧ level P r x = k ∧ Strict s (!s r) x := by
      simpa [W,plateauWhites] using hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,white,lev,pure,noneWithoutLow x white lev pure⟩
  have bLe : (ringBlack P r s k).card ≤ B.card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨_,black,lev,pure,_⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,black,lev,pure⟩
  have mass := (upper_relay_plateau_matching P r bounded pureAt cut.bond.matching (cut.bond.paired _)).2
  change 3*W.card = 3*B.card + boundaryLength (G := G) 
    (fun x => decide (k < level P r x ∧ Strict s (!s r) x)) at mass
  change boundaryLength (G := G) (fun x => decide (k < level P r x ∧ Strict s (!s r) x)) = 0
  omega

#print axioms GuardedRelayResidual.bounded_long_late_width

end HeZhang.FacialMap.Sphere.Branch222
