import HeZhangSphere.RelayNight222MiddleFloorWidth
import HeZhangSphere.RelayNight222MiddleUnequalThird
import HeZhangSphere.RelayNight222MiddleCaps
import HeZhangSphere.RelayNight222MiddleCharge

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330 Disk
open private high_join from HeZhangSphere.Takeover222CompleteHighProvenance
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers
open private flat_white_is_peak from HeZhangSphere.Takeover222CompleteUpperShore
open private no_deep_integer_bounded_bond from HeZhangSphere.Takeover222CompleteUpperBounded
open private cap_rim_only_one_white isolated_high_corner from HeZhangSphere.Takeover222CompleteOuterTerminal
open private peak_corner_levels from HeZhangSphere.Branch330FractionalBondsRollback
open private third_outer_corner_neighbor strand_addition_at_integer_peak integer_cap_white_exits_le_one
  from HeZhangSphere.RelayNight222MiddleCaps
open private color_on_walk_edge from HeZhangSphere.Branch222FractionalCutGate
open private StrandSlots.corner_height from HeZhangSphere.Takeover222CompleteOuterTerminal

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

theorem GuardedRelayResidual.first_third_shallow_outer_rim
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t q : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    (third : Third P r q u)
    (order : level P r u ≤ level P r v)
    (later : level P r u < level P r v ∨ P.part v = true)
    (hp : height P r (corner p) = 6*(level P r u+1)) (offLate : v ∉ p.val)
    (anchor : ∀ x ∈ G.neighbors u, level P r x = level P r u → cut.bond.band ≤ cut.F x) :
    ∃ x ∈ p.val, P.part x = true ∧ cut.bond.band ≤ cut.F x ∧
      ∀ y ∈ p.val, y ≠ x → cut.F y = cut.F x+1 := by
  let k := level P r u
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have pColor : c p = 1 := main_class_B_iff part |>.mpr pb
  have tColor : c t = 2 := main_class_C_iff part |>.mpr tc
  have root : c r = 0 := by simp [c,classColor,ra]
  have pr : p ≠ r := by intro eq; rw [eq,root_height] at hp; omega
  have neq : p ≠ t := fun eq => (by decide : (1 : ZMod 3) ≠ 2)
    (pColor.symm.trans ((congrArg c eq).trans tColor))
  have wHigh : k < level P r w :=
    upper_arm_floor P r (relay_shared_floors P r first second different order).1
  have uHeight : height P r (center u) = 6*k+2 := by
    have rem := height_mod P r (center u)
    simp [phase,third.black] at rem
    dsimp [k]
    unfold level
    omega
  have ordered : height P r (center u) ≤ height P r (center v) := by
    rcases later with high|vWhite
    · unfold level at high
      omega
    · have mod := height_mod P r (center v)
      simp [phase,vWhite] at mod
      unfold level at order
      dsimp [k] at uHeight
      omega
  obtain ⟨_,_,noShared,_⟩ := mixed_high_regions_after P r part ac bc cc qa qb qc ra sq none pb tc
    first second different ordered uHeight.le
  obtain ⟨seedP,seedT,portP,_,_,_,middle,_⟩ := source.ports
  obtain ⟨_,_,_,_,planP,_,_,_,_,_,_,_,_,edgeTrace⟩ := middle.traced
  have startHeight := portP.seed_height P r proper (fun eq =>
    (by decide : (1 : ZMod 3) ≠ 0) (pColor.symm.trans (eq.trans root))) none
  have sameSeed : seedP = p := (StrandSlots.corner_height P r planP).2 (by omega)
  have lev {x : Fin n} (xp : x ∈ p.val) : level P r x = k := by
    have l := peak_corner_levels P r pr first.integer x xp
    omega
  cases portP with
  | @third u w p seedP L i j l ij il jl th xa uOff path arm =>
    have xp : L.nbr j ∈ p.val := sameSeed ▸ xa
    have white : P.part (L.nbr j) = true := by simp [P.cross _ _ (L.adjacent j),third.black]
    refine ⟨L.nbr j,xp,white,anchor _ (L.adjacent j) (lev xp),?_⟩
    apply cap_rim_only_one_white P xp white ?_ (cut.unit p)
    intro e side off
    have fresh : ¬selected P r e := by
      obtain ⟨a,b⟩ := side_contains side
      unfold selected
      rw [lev a,lev b]
      simp
    have up : u ∉ p.val := sameSeed ▸ uOff
    have own {x : Fin n} (on : atVertex x e) (adj : x ∈ G.neighbors u) : False := by
      have xOn := endpoints_on_face on side
      rcases third_outer_corner_neighbor P r L ij il jl th xa uOff arm rfl wHigh xOn up adj
        (lev xOn) (by omega) with ⟨_,same⟩|bad
      · exact off (same ▸ on)
      · exact noShared bad.2
    by_cases hit : e ∈ cut.ab ∨ e ∈ cut.bt ∨ e ∈ cut.ca
    · exfalso
      rcases hit with ab|bc|ca
      · rcases source.outerA e ab with low|⟨_,col|⟨x,adj,on⟩,_⟩|strand
        · have := low p side
          omega
        · simp [third.black] at col
        · exact own on adj
        · have h := (strand_addition_at_integer_peak P r strand fresh side pr first.integer).2
          omega
      · rcases (edgeTrace e bc).2 with (earlyPort|latePort)|⟨_,outer⟩|⟨lateArm,_⟩|common|⟨bridge,_⟩
        · cases earlyPort with
          | third _ _ on adj _ _ _ _ _ _ _ => exact own on adj
          | twoThirds _ _ _ _ _ _ col _ _ _ => simp [third.black] at col
          | selectedAtBase _ _ old _ => exact fresh old
        · cases latePort with
          | third _ _ on _ _ black _ same _ _ _ =>
            have high := later.resolve_right (fun white => Bool.noConfusion (black.symm.trans white))
            have xk := lev (endpoints_on_face on side)
            omega
          | twoThirds _ _ on _ _ _ _ _ _ _ =>
            exact offLate (endpoints_on_face on side)
          | selectedAtBase _ _ old _ => exact fresh old
        · obtain ⟨_,_,route⟩ := outer fresh side
          exact Nat.lt_irrefl _ (sameSeed ▸ route.rise P r)
        · have bad := (strand_addition_at_integer_peak P r lateArm fresh side pr first.integer).1
          exact neq (Site.corner.inj bad.symm)
        · exact Site.noConfusion (strand_addition_at_integer_peak P r common fresh side pr first.integer).1
        · exact (Nat.ne_of_gt wHigh) (lev (endpoints_on_face (bridge.2 fresh) side))
      · rcases color_on_walk_edge P r cut.walkC ca side with h|h
        · exact (by decide : (1 : ZMod 3) ≠ 2) (pColor.symm.trans h)
        · exact (by decide : (1 : ZMod 3) ≠ 0) (pColor.symm.trans h)
    · have loadEq := cut.loads e
      unfold initial at loadEq
      rw [height_load,if_neg fresh] at loadEq
      push_neg at hit
      simpa [toggle,hit.1,hit.2.1,hit.2.2] using loadEq
  | twoThirds two _ _ _ _ _ _ _ =>
    have col := P.cross _ _ two.across
    simp [two.fan.1,third.black] at col

/-- A bounded omission at the earlier third cannot cross the early
source while the later source stays on the root shore. -/
theorem GuardedRelayResidual.no_bounded_unequal_third_first_outer_only
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    (sep : ¬AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x))
    {u v w : Fin n} {p t q : Face G} (different : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t) (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (third : Third P r q u)
    (atFloor : cut.bond.firstLayer = level P r u) (order : level P r u < level P r v)
    {a : Edge G} (aOn : a ∈ cut.ab)
    (aOld : selected P r a) (aCross : cut.bond.shore (left G a) ≠ cut.bond.shore (right G a))
    (aLayer : oldEdgeLayer P r a = cut.bond.firstLayer)
    (noC : ∀ e ∈ cut.ca, selected P r e → oldEdgeLayer P r e = cut.bond.firstLayer →
      cut.bond.shore (left G e) = cut.bond.shore (right G e))
    (bounded : ∀ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
      level P r (src G e) ≤ cut.bond.firstLayer ∧ level P r (dst G e) ≤ cut.bond.firstLayer) : False := by
  classical
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  have floor := atFloor.trans (min_eq_left order.le).symm
  have pureAt := cut.first_saddle_no_strict_low P r part ac bc cc sq different first second source floor
  have fanSafe {f : Face G} {x : Fin n} (fan : Fan P r f x) (lev : level P r x = k)
      (e : Edge G) (on : atVertex x e) : s (left G e) = s (right G e) :=
    cut.unequal_first_third_fan_safe P r part ac bc cc qa qb qc ra sq none different pb tc
      first second source record third atFloor order (.inl aOn) aOld aCross aLayer fan lev e on
  have width := cut.bounded_first_saddle_high_width P r part ac bc cc qa qb qc ra sq none different pb tc
    first second source floor pureAt fanSafe bounded
  have endA : EndedRay P r k := by
    have eq := Third.corner_height_eq_layer P r third
    have h : height P r (corner q)/6 = k := by omega
    exact h ▸ Third.ended_ray P r third
  have ears := relay_night_middle_full_ears_le_one P r sq endA (le_refl k)
  let S (x : Fin n) := decide (k < level P r x ∧ Strict s (!s r) x)
  have narrow : boundaryLength (G := G) S ≤ 3 := by
    have size : boundaryLength (G := G) S ≤ 3*(fullEars P r (k+1)).card := width.2 (.inr (.inl noC))
    omega
  obtain ⟨aSide,cSide⟩ := cut.bounded_first_source_sides P r source bounded
  have pSide : s p = !s r := aSide.mpr ⟨a,aOn,aOld,aLayer,aCross⟩
  have tSide : s t = s r := (by decide : ∀ a b : Bool, a ≠ !b → a = b) _ _
    (fun eq => by obtain ⟨e,on,old,layer,cross⟩ := cSide.mp eq; exact cross (noC e on old layer))
  have hp : height P r (corner p) = 6*(k+1) := by
    obtain ⟨g,gh,strand⟩ := first.integerArm
    have gh' := gh.trans (congrArg (fun j => 6*(j+1)) atFloor.symm)
    have high := (via_symm (strand_above P r strand (show 6*(k+1)-1 < height P r (corner g) by omega))).1
    change 6*(k+1)-1 < height P r (corner p) at high
    have mod := height_mod P r (corner p)
    simp [phase] at mod
    apply Nat.le_antisymm ?_ (by omega)
    apply Nat.le_of_not_gt
    intro counter
    exact no_deep_integer_bounded_bond P r cut.bond bounded (by omega) pSide narrow noThree
  have pr : p ≠ r := by intro eq; rw [eq,root_height] at hp; omega
  have family := (cut.bounded_unequal_first_high_regions P r part ac bc cc qa qb qc ra sq none different
    pb tc first second atFloor order bounded).1
  have point (g : Face G) (high : 6*k < height P r (corner g)) (nonroot : s g = !s r) : g = p := by
    rcases family g high with ⟨toP,_⟩|⟨_,eq⟩
    · apply isolated_high_corner P r ?_ toP
      intro x xp
      have below := zero_arity_centers P r pr first.integer x xp
      have radius := height_of_radius P r xp
      cases col : P.part x <;> simp [phase,col] at radius <;> omega
    · have same := eq.trans tSide
      exact ((by decide : ∀ b : Bool, b ≠ !b) _ (same.symm.trans nonroot)).elim
  have whiteOn (x : Fin n) (white : P.part x = true) (strict : Strict s (!s r) x) : x ∈ p.val := by
    by_cases high : k < level P r x
    · obtain ⟨L⟩ := link_exists (G := G) x
      have radius := height_of_radius P r (L.incident 0)
      simp [phase,white] at radius
      have hi := high
      unfold level at hi
      exact point _ (by omega) (strict _ (L.incident 0)) ▸ L.incident 0
    · have lev : level P r x = k := le_antisymm (Nat.le_of_not_gt high) (pureAt x strict)
      have unique := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2
      have hW : k < level P r w :=
        (atFloor.trans_lt order).trans_le (fractional_arm_height P r second.fractionalArm)
      obtain ⟨g,xg,hi⟩ : ∃ g : Face G, x ∈ g.val ∧ 6*k < height P r (corner g) := by
        apply Classical.byContradiction
        intro absent
        have flat (g : Face G) (xg : x ∈ g.val) : height P r (corner g) ≤ 6*k :=
          Nat.le_of_not_gt (fun h => absent ⟨g,xg,h⟩)
        exact (Nat.ne_of_gt hW) (unique x (flat_white_is_peak P r white lev flat) ▸ lev)
      exact point g hi (strict g xg) ▸ xg
  have anchor := cut.unequal_first_third_port_lower_bound P r part ac bc cc ra sq different source
    third atFloor order (.inl aOn) aOld aCross aLayer
  have offLate : v ∉ p.val := by
    intro vp
    have eq := peak_corner_levels P r pr first.integer v vp
    omega
  obtain ⟨x,xp,white,xLow,rim⟩ := cut.first_third_shallow_outer_rim P r part ac bc cc qa qb qc
    ra sq none different pb tc first second source third order.le (.inl order)
    (hp.trans (congrArg (fun j => 6*(j+1)) atFloor)) offLate anchor
  let W := (crossings (G := G) (pureShore s (!s r))).filter (fun d => P.part d.val.1)
  let C := (crossings (G := G) (pureShore s (!s r))).filter (fun d => P.part d.val.1 ∧ d.val.1 ∈ p.val)
  have few : C.card ≤ 1 := integer_cap_white_exits_le_one P r cut.bond cut.binary pSide xp xLow rim
  have contain : W ⊆ C := by
    intro d mem
    obtain ⟨edge,white⟩ := Finset.mem_filter.mp mem
    have strict : Strict s (!s r) d.val.1 := of_decide_eq_true (mem_crossings.mp edge).1
    exact Finset.mem_filter.mpr ⟨edge,white,whiteOn _ white strict⟩
  have upper := Finset.card_le_card contain
  have lower : 3 ≤ W.card := cut.bond.strict_white_exit_count_ge_three P r part ac bc cc sq sep noThree cut.unit
  omega

#print axioms GuardedRelayResidual.no_bounded_unequal_third_first_outer_only

end HeZhang.FacialMap.Sphere.Branch222
