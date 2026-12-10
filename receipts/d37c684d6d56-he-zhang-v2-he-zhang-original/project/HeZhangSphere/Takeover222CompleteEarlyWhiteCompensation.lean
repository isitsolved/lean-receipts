import HeZhangSphere.Takeover222CompleteEarlyWhiteOtherFlank
import HeZhangSphere.Takeover222CompleteLateWhiteCharge

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private lostStrictColor charge_change_by_lost_strict exterior_seed_clear_charge
  from HeZhangSphere.Takeover222CompleteLateWhiteCharge
open private ringLost ringWhite ringBlack from HeZhangSphere.RelayNight222MiddleBounded
open private corner_upper_level from HeZhangSphere.Split222RelayBelowCoarea
open private late_white_seed_white_old_crossing from HeZhangSphere.Takeover222CompleteLateWhiteDefectRim
open private incident_pair_crossing from HeZhangSphere.Branch222RelayLowerLabels
open private black_two_low_corners_selected from HeZhangSphere.Takeover222CompleteLateTransitions
open private selected_layer_at_black from HeZhangSphere.Takeover222CompleteHighProvenance
open private late_white_seed_third_color from HeZhangSphere.Takeover222CompleteLateWhiteSeeds
open private black_endpoint_eq_bandBlack from HeZhangSphere.Takeover222CompleteLateWhiteComponent
open private bandBlack from HeZhangSphere.Sprint222CommonDifferent
open private relay_first_layer_pos from HeZhangSphere.Split222RelayBetween

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem rollback_nonnegative_with_reserve {s : Face G → Bool} {k reserve : ℕ}
    (balanced : (reserve : ℤ) ≤ charge P s (!s r))
    (pureAt : ∀ x, Strict s (!s r) x → k ≤ level P r x)
    (below : ∀ g : Face G, height P r (corner g) < 6*k → s g = s r)
    (loss : (ringWhite P r s k).card ≤ (ringBlack P r s k).card+reserve) :
    let S (g : Face G) := if 6*k < height P r (corner g) then s g else s r
    0 ≤ charge P S (!S r) := by
  classical
  let S (g : Face G) := if 6*k < height P r (corner g) then s g else s r
  have sr : S r = s r := by simp [S,root_height]
  have clash : s r ≠ !s r := by cases s r <;> decide
  let ring (x : Fin n) := ∃ g : Face G, x ∈ g.val ∧ height P r (corner g) = 6*k
  have strictS (x : Fin n) : Strict S (!S r) x ↔ Strict s (!s r) x ∧ ¬ring x := by
    constructor
    · intro mark
      have high (g : Face G) (xg : x ∈ g.val) : 6*k < height P r (corner g) := by
        by_contra h
        exact clash (by simpa [S,h,sr] using mark g xg)
      refine ⟨fun g xg => by simpa [S,high g xg,sr] using mark g xg,?_⟩
      rintro ⟨g,xg,gh⟩
      exact (Nat.ne_of_gt (high g xg)) gh
    · rintro ⟨mark,notRing⟩ g xg
      have high : 6*k < height P r (corner g) := by
        by_contra! le
        rcases le.eq_or_lt with eq | lt
        · exact notRing ⟨g,xg,eq⟩
        · exact clash ((below g lt).symm.trans (mark g xg))
      simp [S,high,sr,mark g xg]
  have lostFor (b : Bool) : lostStrictColor P r s S b =
      Finset.univ.filter (fun x => P.part x = b ∧ level P r x = k ∧ ringLost P r s k x) := by
    ext x
    simp only [lostStrictColor,Finset.mem_filter,Finset.mem_univ,true_and,strictS,ringLost]
    constructor
    · rintro ⟨col,pure,lost⟩
      have on : ring x := Classical.byContradiction fun no => lost ⟨pure,no⟩
      obtain ⟨g,xg,gH⟩ := on
      exact ⟨col,le_antisymm (corner_upper_level P r xg gH.le) (pureAt x pure),pure,g,xg,gH⟩
    · rintro ⟨col,_,pure,g,xg,gH⟩
      exact ⟨col,pure,fun h => h.2 ⟨g,xg,gH⟩⟩
  have eq := charge_change_by_lost_strict P r (fun x pure => ((strictS x).mp pure).1)
  rw [lostFor true,lostFor false] at eq
  change charge P S (!S r) = charge P s (!s r) - ((ringWhite P r s k).card : ℤ) +
    ((ringBlack P r s k).card : ℤ) at eq
  change 0 ≤ charge P S (!S r)
  omega

/-- Clearing the early exterior seed either gains a unit of charge
or removes the continuing source's black endpoint from the high
transition count. -/
theorem GuardedRelayResidual.early_white_successor_compensation
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w b x : Fin n} {p t q a g h : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (atFloor : cut.bond.firstLayer = level P r u) (early : level P r u < level P r v)
    (two : TwoThirds P r q b u a) (ug : u ∈ g.val) (uh : u ∈ h.val)
    (bg : b ∈ g.val) (bh : b ∈ h.val) (gh : g ≠ h)
    (gHeight : height P r (corner g) = 6*(level P r u+1))
    (hHeight : height P r (corner h) = 6*(level P r u+1)) (hStrand : Strand P r h (corner p))
    (g2 : classColor A B g = 2) (h1 : classColor A B h = 1)
    (entry : RelayNight222SourcePortOnWalk P r source.baseA u h cut.va cut.ab)
    (reg : arity P r h = 1) (wedge : HighWedge P r h x) (hSide : cut.bond.shore h = !cut.bond.shore r)
    (fanAbove : cut.bond.band < cut.F b)
    {d f : Edge G} (df : d ≠ f) (hd : h ∈ sides d) (hf : h ∈ sides f)
    (both : ∀ z ∈ ({d,f} : Finset (Edge G)), selected P r z ∧ oldEdgeLayer P r z = level P r u+1 ∧
      cut.bond.shore (left G z) ≠ cut.bond.shore (right G z))
    {eA eC : Edge G} (pair : ∀ e : Edge G, (cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) ∧
        selected P r e ∧ oldEdgeLayer P r e = cut.bond.firstLayer) ↔ e = eA ∨ e = eC)
    (fromA : eA ∈ cut.ab) :
    let k := cut.bond.firstLayer
    let S (q : Face G) := if q = h then cut.bond.shore r else cut.bond.shore q
    0 ≤ charge P S (!S r) ∧ ((1 ≤ charge P S (!S r)) ∨
      (∀ g : Face G, bandBlack P eC ∈ g.val → 6*k < height P r (corner g) → S g = S r)) := by
  classical
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let S (q : Face G) := if q = h then s r else s q
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have sr : S r = s r := by simp [S]
  have clash : s r ≠ !s r := by cases s r <;> decide
  have white : P.part u = true := by simp [P.cross _ _ two.across,two.fan.1]
  have shrink (y : Fin n) (pure : Strict S (!S r) y) : Strict s (!s r) y := by
    intro g yg
    have mark := pure g yg
    by_cases gh : g = h
    · exact (clash (by simpa [S,gh,sr] using mark)).elim
    · simpa [S,gh,sr] using mark
  have lostWhite {y : Fin n} (on : y ∈ lostStrictColor P r s S true) : y = u := by
    obtain ⟨_,white,old,notNew⟩ := Finset.mem_filter.mp on
    have yh : y ∈ h.val := by
      apply Classical.byContradiction
      intro notOn
      apply notNew
      intro g yg
      have gh : g ≠ h := fun eq => notOn (eq ▸ yg)
      have mark : s g = !s r := old g yg
      simpa [S,gh,sr] using mark
    apply Classical.byContradiction
    intro yu
    obtain ⟨e,ye,eCross,_,_⟩ := late_white_seed_white_old_crossing P r two hHeight uh yh white yu
      reg wedge df hd hf both
    have a := old (left G e) (endpoints_on_face ye (by simp [sides]))
    have b := old (right G e) (endpoints_on_face ye (by simp [sides]))
    exact eCross (a.trans b.symm)
  have lostBlack {y : Fin n} (col : P.part y = false) (yh : y ∈ h.val)
      (pure : Strict s (!s r) y) : y ∈ lostStrictColor P r s S false :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,col,pure,fun new => clash (by simpa [S,sr] using new h yh)⟩
  have bLost := lostBlack two.fan.1 bh (hSide ▸ cut.bond.strict_of_off_band P r bh (ne_of_gt fanAbove))
  have chargeDiff := charge_change_by_lost_strict P r shrink
  have balanced : charge P s (!s r) = 0 := cut.bond.balanced _
  have oneBlack : 1 ≤ (lostStrictColor P r s S false).card := Finset.card_pos.mpr ⟨b,bLost⟩
  have oneWhite : (lostStrictColor P r s S true).card ≤ 1 := by
    apply (Finset.card_le_card (t := {u}) (fun y on => Finset.mem_singleton.mpr (lostWhite on))).trans
    simp
  refine ⟨?_,?_⟩
  · change 0 ≤ charge P S (!S r)
    omega
  by_cases uStrict : Strict s (!s r) u
  · obtain ⟨b',l,bb',black,lev,b'h,b'a,b'l,lh,la,aHeight,lHeight⟩ :=
      cut.early_white_successor_second_flank P r part ac bc cc qa qb qc ra sq none uv pb tc first second
        source atFloor early two ug uh bg bh gh gHeight hHeight hStrand reg wedge df hd hf both
    by_cases bStrict : Strict s (!s r) b'
    · left
      have twoBlack : 2 ≤ (lostStrictColor P r s S false).card := by
        have sub : ({b,b'} : Finset (Fin n)) ⊆ lostStrictColor P r s S false := by
          intro y hy
          rw [Finset.mem_insert,Finset.mem_singleton] at hy
          rcases hy with rfl|rfl
          · exact bLost
          · exact lostBlack black b'h bStrict
        simpa [bb'.symm] using Finset.card_le_card sub
      change 1 ≤ charge P S (!S r)
      omega
    · right
      have aSide : s a = !s r := uStrict a two.opposite
      have ah : a ≠ h := fun eq => by rw [eq,hHeight] at aHeight; omega
      have lRoot : s l = s r := by
        apply Classical.byContradiction
        intro notRoot
        have lSide : s l = !s r := (by decide : ∀ a b : Bool, a ≠ b → a = !b) _ _ notRoot
        apply bStrict
        intro f b'f
        rcases triangle_faces b'h b'a b'l ah.symm lh.symm la.symm b'f with rfl|rfl|rfl
        · exact hSide
        · exact aSide
        · exact lSide
      obtain ⟨e,atB,es⟩ := incident_dual_edge b'a b'l la.symm
      have eCross : s (left G e) ≠ s (right G e) :=
        (incident_pair_crossing es).mpr (fun eq => clash (lRoot.symm.trans (eq.symm.trans aSide)))
      have topH : height P r (corner h) = 6*(k+1) := by dsimp [k]; omega
      have old := black_two_low_corners_selected P r part ac bc cc qa qb qc ra sq none pb tc first second
        (relay_first_layer_pos P r cut.bond) black lev b'a b'h b'l la.symm ah lh.symm
        aHeight topH lHeight atB es
      have layer := (selected_layer_at_black P r old atB black).trans lev
      have eqC : e = eC := ((pair e).mp ⟨eCross,old,layer⟩).resolve_left (fun eq => by
        have fromA : e ∈ cut.ab := eq.symm ▸ fromA
        have ⟨h2,_⟩ := cut.early_white_source_high_face_exterior_white P r part ac bc cc ra sq uv second white
          source atFloor early two ug uh bg bh gh g2 entry fromA old layer eCross atB black b'h
          (by rw [topH]; omega)
        exact (by decide : (2 : ZMod 3) ≠ 1) (h2.symm.trans h1))
      have bEq := black_endpoint_eq_bandBlack P atB black
      intro f on fHigh
      have bOn : b' ∈ f.val := bEq.symm ▸ (eqC.symm ▸ on)
      rcases triangle_faces b'h b'a b'l ah.symm lh.symm la.symm bOn with rfl|rfl|rfl
      · simp [S]
      · omega
      · omega
  · left
    have noWhite : lostStrictColor P r s S true = ∅ := by
      apply Finset.eq_empty_of_forall_not_mem
      intro y on
      have eq := lostWhite on
      exact uStrict (eq ▸ (Finset.mem_filter.mp on).2.2.1)
    rw [noWhite,Finset.card_empty] at chargeDiff
    change 1 ≤ charge P S (!S r)
    omega

#print axioms GuardedRelayResidual.early_white_successor_compensation

end HeZhang.FacialMap.Sphere.Branch222
