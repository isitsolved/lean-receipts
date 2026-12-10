import HeZhangSphere.Takeover222CompleteSharedTerminal
import HeZhangSphere.Branch222FractionalCutTipValue
import HeZhangSphere.Branch600Short

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Seam Branch600 Branch330
open private via_end from HeZhangSphere.Branch330FractionalBondsPeaks
open private high_peak_partition from HeZhangSphere.Takeover222CompleteHighShore
open private high_join edge_has_nonroot_face from HeZhangSphere.Takeover222CompleteHighProvenance
open private GuardedRelayResidual.outer_slot_or_source_at from HeZhangSphere.Takeover222CompleteNoOuterSpan
open private strand_addition_destination added_bridge_destination from HeZhangSphere.Takeover222CompleteOuterRise
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers
open private along_rim_vertex_removed white_neighbor_value from HeZhangSphere.Branch222FractionalCutTipValue
open private dartVal dartVal_load from HeZhangSphere.Branch600Rim
open private fourth_impossible from HeZhangSphere.FoldTrace

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem StrandSlots.corner_height {a p : Face G} {slot : ℕ → Option (Edge G)}
    (plan : StrandSlots P r a (corner p) slot) :
    height P r (corner a) ≤ height P r (corner p) ∧
      (height P r (corner a) = height P r (corner p) → a = p) := by
  generalize eq : corner p = dest at plan
  induction plan with
  | peak => cases eq; exact ⟨le_rfl,fun _ => rfl⟩
  | blackEnd | whiteEnd => cases eq
  | extend move old atB on rest ih =>
    have hi := (ih eq).1
    have rise := move.rise
    exact ⟨by omega,fun h => by omega⟩

private theorem StrandSlots.last_outer_move {seed p : Face G} {slot : ℕ → Option (Edge G)}
    (plan : StrandSlots P r seed (corner p) slot) {k : ℕ} {e : Edge G}
    (heightP : height P r (corner p) = 6*(k+1)) (hit : slot k = some e) :
    ∃ (a : Face G) (b z : Fin n), Inward P r a p b z ∧ atVertex b e ∧ OuterTipRoute P r seed p z := by
  generalize eq : corner p = dest at plan
  induction plan with
  | peak | blackEnd | whiteEnd => simp at hit
  | @extend q t b z dest slot d move old atB on rest ih =>
    subst dest
    by_cases h : k = height P r (corner q)/6
    · have dEq : d = e := Option.some.inj (by simpa [h] using hit)
      have mod := height_mod P r (corner q)
      simp [phase] at mod
      have rise := move.rise
      have tip := (rest.corner_height P r).2 (by omega)
      exact ⟨q,b,z,tip ▸ move,dEq ▸ atB,.last (tip ▸ move)⟩
    · obtain ⟨a,c,x,last,ce,route⟩ := ih (by simpa [h] using hit) rfl
      exact ⟨a,c,x,last,ce,.earlier move route⟩

private theorem isolated_high_corner {p g : Face G} {H : ℕ}
    (allLow : ∀ x ∈ p.val, height P r (center x) ≤ H)
    (path : Via (fun z => H < height P r z) (corner g) (corner p)) : g = p := by
  have rev := (via_symm path).2
  have fixed {z} (path : Relation.ReflTransGen
      (fun a b => Spoke a b ∧ H < height P r a ∧ H < height P r b) (corner p) z) : z = corner p := by
    induction path with
    | refl => rfl
    | tail prior step ih =>
      obtain ⟨edge,_,hy⟩ := step
      rw [ih] at edge
      cases edge with
      | out xp => exact (not_lt_of_ge (allLow _ xp) hy).elim
  exact Site.corner.inj (fixed rev)

theorem RelayBond.strict_of_off_band {A B C : List (List (Fin n))}
    {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {floor : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor) {x : Fin n} {g : Face G}
    (xg : x ∈ g.val) (off : F x ≠ bond.band) :
    Strict bond.shore (bond.shore g) x := by
  classical
  let mask (v : Fin n) := if F v = bond.band then 0 else 1
  have atBand : BoundaryAt bond.shore mask 0 := fun e h => by
    have flat := bond.flat e h
    simp [mask,flat.1,flat.2]
  exact strict_off_level atBand (x := x) (by simp [mask,off]) xg

private theorem cap_rim_only_one_white {F : Fin n → ℚ} {p : Face G} {z : Fin n}
    (zp : z ∈ p.val) (white : P.part z = true)
    (only : ∀ e : Edge G, p ∈ sides e → ¬atVertex z e → load P F e = 0)
    (unit : occupancyQ P F p = 1) :
    ∀ x ∈ p.val, x ≠ z → F x = F z+1 := by
  have act := List.mem_toFinset.mp p.property
  obtain ⟨b,_,_,tb,_⟩ := two_neighbors act zp
  have bp := (touch_ends tb).2
  have black : P.part b = false := by simp [P.cross _ _ (touch_adj act tb),white]
  have bCertain : F b = F z+1 := by
    apply occupied_rim_polar_difference P bp zp black white _ unit
    intro d dm _ _ za zb
    have face := (faceOf_eq G (d := d)).mpr dm
    apply only (undirected d) (by rw [←face,dart_sides]; simp)
    change ¬(src G (undirected d) = z ∨ dst G (undirected d) = z)
    unfold src dst
    rw [edge_pair]
    unfold edge
    split <;> simp [za,zb]
  intro x xp xz
  have bz : b ≠ z := fun h => by simp [h,white] at black
  let U (v : Fin n) := F v = F z+1
  refine (along_rim_vertex_removed p zp bp xp bz xz U ?_).mp bCertain
  intro u v touch uz vz
  let d := dartOf G (touch_adj act touch)
  have on : p ∈ sides (undirected d) := by
    rw [dart_sides]
    rcases touch with lr|rl
    · simp [(faceOf_eq G (d := d)).mpr lr]
    · simp [(faceOf_eq G (d := reverseDart G d)).mpr rl]
  have notAt : ¬atVertex z (undirected d) := by
    change ¬(src G (undirected d) = z ∨ dst G (undirected d) = z)
    unfold src dst
    rw [edge_pair]
    unfold edge
    split <;> simp [d,dartOf,uz,vz]
  have flat := only _ on notAt
  rw [←dartVal_load] at flat
  change (if P.part u then F v-F u else F u-F v) = 0 at flat
  have same : F u = F v := by split at flat <;> linarith
  simp [U,same]

/-- If all strict whites belong to a marked cap and all but one
of its vertices are above the bond, they cannot supply a cut. -/
theorem RelayBond.no_one_white_cap_of_rim_hi {A B C : List (List (Fin n))}
    {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {floor : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor)
    (bin : Binary P F) (unit : ∀ g, occupancyQ P F g = 1)
    {p : Face G} {z : Fin n} (pSide : bond.shore p = !bond.shore r)
    (zp : z ∈ p.val) (others : ∀ x ∈ p.val, x ≠ z → bond.band < F x)
    (whites : ∀ x, P.part x = true → Strict bond.shore (!bond.shore r) x → x ∈ p.val) :
    False := by
  classical
  let s := bond.shore
  let S := pureShore s (!s r)
  let D := crossings (G := G) S
  let W := D.filter (fun d => P.part d.val.1)
  have whiteExit (d : Dart G) (hit : d ∈ W) : d.val.1 = z := by
    obtain ⟨on,col⟩ := Finset.mem_filter.mp hit
    obtain ⟨yes,no⟩ := mem_crossings.mp on
    have xPure : Strict s (!s r) d.val.1 := of_decide_eq_true yes
    have nd : ¬ Strict s (!s r) d.val.2 := by
      intro pure
      exact Bool.noConfusion ((decide_eq_true pure : S d.val.2 = true).symm.trans no)
    obtain ⟨g,_,_,xg,yg,_,_⟩ := edge_faces (adjacent G d)
    have vy : F d.val.2 = bond.band := by
      by_contra off
      exact nd ((xPure g xg) ▸ bond.strict_of_off_band P r yg off)
    have le := (white_neighbor_value P bin col (adjacent G d)).1
    by_contra different
    linarith [others _ (whites _ col xPure) different]
  obtain ⟨a,b,ab',ta,tb⟩ := two_neighbors (List.mem_toFinset.mp p.property) zp
  have pureA : S a = true := by
    have za : a ≠ z := unequal G (dartOf G (touch_adj (List.mem_toFinset.mp p.property) ta)) |>.symm
    have va := others a (touch_ends ta).2 za
    exact decide_eq_true (pSide ▸ bond.strict_of_off_band P r (touch_ends ta).2 (by linarith))
  have pureB : S b = true := by
    have zb : b ≠ z := unequal G (dartOf G (touch_adj (List.mem_toFinset.mp p.property) tb)) |>.symm
    have vb := others b (touch_ends tb).2 zb
    exact decide_eq_true (pSide ▸ bond.strict_of_off_band P r (touch_ends tb).2 (by linarith))
  have few : W.card ≤ 1 := Finset.card_le_one.mpr (fun d hd e he => by
    have dZ := whiteExit d hd
    have eZ := whiteExit e he
    have dNo := (mem_crossings.mp (Finset.mem_filter.mp hd).1).2
    have eNo := (mem_crossings.mp (Finset.mem_filter.mp he).1).2
    have dAdj := dZ ▸ adjacent G d
    have eAdj := eZ ▸ adjacent G e
    have da : d.val.2 ≠ a := by rintro h; rw [h,pureA] at dNo; contradiction
    have db : d.val.2 ≠ b := by rintro h; rw [h,pureB] at dNo; contradiction
    have ea : e.val.2 ≠ a := by rintro h; rw [h,pureA] at eNo; contradiction
    have eb : e.val.2 ≠ b := by rintro h; rw [h,pureB] at eNo; contradiction
    have same : d.val.2 = e.val.2 := fourth_impossible (Nat.le_of_eq (G.cubic z))
      (touch_adj (List.mem_toFinset.mp p.property) ta) (touch_adj (List.mem_toFinset.mp p.property) tb)
      dAdj eAdj ab' da.symm ea.symm db.symm eb.symm
    exact Subtype.ext (Prod.ext (dZ.trans eZ.symm) same))
  have mass := three_times_mass P S
  have zero : (∑ v : Fin n, if S v then spin P v else 0) = 0 := by
    rw [show (∑ v : Fin n, if S v then spin P v else 0) = -charge P s (!s r) from ?_,
      bond.balanced _,neg_zero]
    unfold charge
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases proper : Strict s (!s r) v <;> cases col : P.part v <;> simp [S,pureShore,proper,spin,col]
  rw [zero,mul_zero,←Finset.sum_filter] at mass
  change 0 = ∑ d ∈ D, spin P d.val.1 at mass
  have val (d : Dart G) : spin P d.val.1 = 1 - 2*(if P.part d.val.1 then 1 else 0) := by
    cases c : P.part d.val.1 <;> simp [spin,c]
  simp_rw [val] at mass
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_boole] at mass
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at mass
  change 0 = (D.card : ℤ) - 2*(W.card : ℤ) at mass
  obtain ⟨x,xr,_,_⟩ := occupied_strict P bond.flat r (by rw [unit]; norm_num)
  have out : S x = false := by
    by_contra! on
    have yes : S x = true := Bool.eq_true_of_not_eq_false on
    have eq := (show Strict s (!s r) x from of_decide_eq_true yes) r xr
    cases c : s r <;> simp [c] at eq
  have width : 3 ≤ D.card := at_least_three_crossings S ⟨a,pureA⟩ ⟨x,out⟩
  omega

private theorem RelayBond.no_one_white_cap {A B C : List (List (Fin n))}
    {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {floor : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor)
    (bin : Binary P F) (unit : ∀ g, occupancyQ P F g = 1)
    {p : Face G} {z : Fin n} (pSide : bond.shore p = !bond.shore r)
    (zp : z ∈ p.val) (others : ∀ x ∈ p.val, x ≠ z → F x = bond.band+1)
    (whites : ∀ x, P.part x = true → Strict bond.shore (!bond.shore r) x → x ∈ p.val) :
    False :=
  bond.no_one_white_cap_of_rim_hi P r bin unit pSide zp
    (fun x xp xz => by linarith [others x xp xz]) whites

private theorem GuardedRelayResidual.first_outer_slot
    {A B C : List (List (Fin n))} {u v w : Fin n} {p t : Face G}
    (cut : GuardedRelayResidual P r A B C u v w p t)
    {slot : ℕ → Option (Edge G)} {srcs : List (Edge G)}
    (once : OneRemovalPerLayer P r srcs)
    (cover : ∀ e, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) → selected P r e →
      e ∈ srcs ∨ WithdrawalAtLayer P r slot e) :
    ∃ e, slot cut.bond.firstLayer = some e ∧ blackEndpointValue P cut.F e = cut.bond.band := by
  let s := cut.bond.shore
  have view {e : Edge G} (h : s (tail P e) ≠ s (head P e)) : s (left G e) ≠ s (right G e) := by
    cases col : P.part (src G e) <;> simpa [tail,head,col,ne_comm] using h
  obtain ⟨a,at',ah,ao,al,_⟩ := cut.bond.firstCrossings true
  obtain ⟨b,bt,bh,bo,bl,_⟩ := cut.bond.firstCrossings false
  have ab : a ≠ b := by rintro rfl; simp [at'] at bt
  have ax := view (e := a) (by simp [s,at',ah])
  have bx := view (e := b) (by simp [s,bt,bh])
  have val {e : Edge G} (cross : s (left G e) ≠ s (right G e)) :
      blackEndpointValue P cut.F e = cut.bond.band := by
    obtain ⟨a,b⟩ := cut.bond.flat e cross
    simp [blackEndpointValue,a,b]
  rcases cover a ax ao with aa|aSlot
  · rcases cover b bx bo with bb|bSlot
    · exact (ab (once a aa ao b bb bo (al.trans bl.symm))).elim
    · exact ⟨b,bl ▸ bSlot bo,val bx⟩
  · exact ⟨a,al ▸ aSlot ao,val ax⟩

/-- At a separated terminal integer cap the two actual walks add
the rim edges at one white centroid. A matched shore there would have
at most one outgoing edge from a white vertex. -/
theorem GuardedRelayResidual.no_bounded_outer_terminal_at
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t m : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (uv : u ≠ v)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (record : FullRelayRecord P r cut)
    {H : ℕ} (pastU : height P r (center u) ≤ H) (pastV : height P r (center v) ≤ H)
    (near : H < 6*cut.bond.firstLayer)
    (joined : ∀ a b, cut.bond.shore a = !cut.bond.shore r → cut.bond.shore b = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner a) (corner b))
    (above : max (level P r u) (level P r v) < cut.bond.firstLayer)
    (peak : m = p ∨ m = t) (terminal : height P r (corner m) = 6*(cut.bond.firstLayer+1))
    (component : ∀ g, cut.bond.shore g = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner g) (corner m))
    (bounded : ∀ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
      level P r (src G e) ≤ cut.bond.firstLayer ∧ level P r (dst G e) ≤ cut.bond.firstLayer) :
    False := by
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let D (z : Site G) := H < height P r z
  let high (z : Site G) := 6*k+4 < height P r z
  have kPos : 0 < k := by omega
  have hr : m ≠ r := by rintro rfl; rw [root_height] at terminal; omega
  have zero : arity P r m = 0 := peak.elim (fun e => e.symm ▸ first.integer) (fun e => e.symm ▸ second.integer)
  have cornerLow (x : Fin n) (xm : x ∈ m.val) : height P r (center x) ≤ 6*k+4 := by
    have below := zero_arity_centers P r hr zero x xm
    have radius := height_of_radius P r xm
    cases color : P.part x <;> simp [phase,color] at radius <;> omega
  have centerLevel (x : Fin n) (xm : x ∈ m.val) : level P r x = k := by
    have low := cornerLow x xm
    have rad := height_of_radius P r xm
    unfold level
    cases color : P.part x <;> simp [phase,color] at rad <;> omega
  obtain ⟨_,pt,pw,tw⟩ := high_peak_partition P r part ac bc cc qa qb qc ra sq none pb tc first second uv pastU pastV
  have noShared : ¬Via D (corner m) (center w) :=
    peak.elim (fun e => e.symm ▸ pw) (fun e => e.symm ▸ tw)
  have highU : height P r (center u) ≤ 6*k+4 := by omega
  have highV : height P r (center v) ≤ 6*k+4 := by omega
  obtain ⟨cover,_,_,_⟩ := high_peak_partition P r part ac bc cc qa qb qc ra sq none
    pb tc first second uv highU highV
  have lowRoute {x y : Site G} (p : Via high x y) : Via D x y := by
    have lower (z : Site G) (hz : high z) : D z := by dsimp [high,D] at *; omega
    exact ⟨lower _ p.1,p.2.mono (fun _ _ e => ⟨e.1,lower _ e.2.1,lower _ e.2.2⟩)⟩
  have rises (g : Face G) (gHigh : 6*k < height P r (corner g)) (toM : Via D (corner g) (corner m)) :
      Via high (corner g) (corner m) := by
    have rem := height_mod P r (corner g)
    simp [phase] at rem
    have hg : high (corner g) := by dsimp [high]; omega
    rcases cover _ hg with toP|toT|toW
    · rcases peak with rfl|rfl
      · exact toP
      · exact (pt (high_join (via_symm (lowRoute toP)) toM)).elim
    · rcases peak with rfl|rfl
      · exact (pt (high_join (via_symm toM) (lowRoute toT))).elim
      · exact toT
    · exact (noShared (high_join (via_symm toM) (lowRoute toW))).elim
  have uniqueHigh (g : Face G) (gHigh : 6*k < height P r (corner g)) (gn : s g = !s r) : g = m :=
    isolated_high_corner P r cornerLow (rises g gHigh (component g gn))
  have ears : fullEars P r k = ∅ := by
    have h := no_full_ear_after_both_mixed_saddles P r sq uv first second (k := k-1) (by omega)
    rwa [show k-1+1 = k by omega] at h
  have uniquePeak := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2
  obtain ⟨mSide,whiteHigh⟩ := cut.bond.bounded_integer_peak_white_supply_at P r cut.unit ears near bounded
    component (fun path => noShared (via_symm path)) uniquePeak (by omega) rises
  have whiteOnly (x : Fin n) (white : P.part x = true) (strict : Strict s (!s r) x) : x ∈ m.val := by
    have atLeast := cut.bond.nonroot_strict_level_of_no_ear P r ears strict
    obtain ⟨L⟩ := link_exists (G := G) x
    by_cases highX : k < level P r x
    · have ph := lower_relay_corner_height_ge_layer P r (rfl : level P r x = level P r x) (L.incident 0)
      have eq := uniqueHigh _ (by omega) (strict _ (L.incident 0))
      have := centerLevel x (eq ▸ L.incident 0)
      omega
    · obtain ⟨g,xg,gHigh,gn⟩ := whiteHigh x white (by omega) ⟨_,L.incident 0,strict _ (L.incident 0)⟩
      exact uniqueHigh g gHigh gn ▸ xg
  obtain ⟨seedP,seedT,sourceP,sourceT,middle⟩ := record.caps.sourced
  obtain ⟨slotP,slotT,slotU,slotV,planP,planT,_,_,_,_,_,_,_,edges⟩ := middle.traced
  have componentJoin {e : Edge G} (cross : s (left G e) ≠ s (right G e))
      {a b : Site G}
      (toA : ∀ g, s g = !s r → Via D (corner g) a)
      (toB : ∀ g, s g = !s r → Via D (corner g) b) : Via D a b := by
    obtain ⟨g,_,gn⟩ := edge_has_nonroot_face r cross
    exact high_join (via_symm (toA g gn)) (toB g gn)
  have classify {e : Edge G} (cross : s (left G e) ≠ s (right G e)) (old : selected P r e) :=
    GuardedRelayResidual.outer_slot_or_source_at P r first.fractional cut
      (fun e he => (edges e he).1) pastU pastV near joined cross old
  have anchor : ∃ seed : Face G, ∃ z : Fin n, z ∈ m.val ∧ P.part z = true ∧ cut.F z = cut.bond.band ∧
      OuterTipRoute P r seed m z ∧
      ∀ e : Edge G, ¬selected P r e → m ∈ sides e →
        (e ∈ cut.ab ∨ e ∈ cut.bt ∨ e ∈ cut.ca) → TerminalEdgeFrom P r seed m e := by
    have earlier {v' : Fin n} (bound : level P r v' ≤ max (level P r u) (level P r v)) :
        6*(level P r v'+1) < height P r (corner m) := by omega
    have tooLow {e : Edge G} (side : m ∈ sides e)
        (ports : SaddleSidePort P r u w e ∨ SaddleSidePort P r v w e) : False := by
      rcases ports with lo|lo
      · exact (not_le_of_gt (earlier (le_max_left ..)) (lo.height_bound P r m side))
      · exact (not_le_of_gt (earlier (le_max_right ..)) (lo.height_bound P r m side))
    have endpoint {e : Edge G} {dest : Site G} (side : m ∈ sides e) (new : ¬selected P r e)
        (arm : StrandTraceEdge P r 0 dest e) : Via D (corner m) dest :=
      strand_addition_destination P r new arm side (by omega : 6*(k+1) ≤ height P r (corner m)) (by omega)
    have bridge {e : Edge G} (side : m ∈ sides e) (new : ¬selected P r e)
        (tag : SharedBridgeAllTrace P r w e) : False :=
      noShared (added_bridge_destination P r first.fractional tag.1 side
        (by omega : 6*(k+1) ≤ height P r (corner m)) (by omega : H < 6*k))
    rcases peak with rfl|rfl
    · have chosen (e : Edge G) (cross : s (left G e) ≠ s (right G e)) (old : selected P r e) :
          e ∈ cut.ab ∨ WithdrawalAtLayer P r slotP e := by
        rcases classify cross old with pSide|tSide|shared
        · exact pSide.2
        · exact (pt (componentJoin cross component tSide.1)).elim
        · exact (pw (componentJoin cross component shared)).elim
      obtain ⟨e,hit,value⟩ := cut.first_outer_slot P r (cut.walkA.ordered_one_removal P r cut.orderA) chosen
      obtain ⟨a,b,z,move,be,route⟩ := planP.last_outer_move P r terminal hit
      have flat := cut.outer_center_flat P r part ac bc cc pb tc (.inl rfl) move (.peak first.integer)
      have vb := blackEndpointValue_at P be move.start.black (F := cut.F)
      refine ⟨seedP,z,move.target,move.white,by linarith,route,?_⟩
      intro d new side on _ side'
      rcases on with fromA|fromB|fromC
      · exact (sourceP d fromA).2 (earlier (le_max_left ..)) new side'
      · rcases (edges d fromB).2 with low|own|other|shared|atW
        · exact (tooLow side low).elim
        · exact own.2 new side'
        · exact (pt (endpoint side new other.1)).elim
        · exact (pw (endpoint side new shared)).elim
        · exact (bridge side new atW.1).elim
      · rcases (sourceT d fromC).1 with low|arm
        · exact (not_le_of_gt (earlier (le_max_right ..)) (low m side)).elim
        · exact (pt (endpoint side new arm)).elim
    · have order : cut.vc.reverse.map (relayRank P r (classColor A B) 2) =
          List.range' 1 (cut.ca.reverse.length+1) := by simpa using cut.orderC
      have once : OneRemovalPerLayer P r cut.ca := by
        simpa [OneRemovalPerLayer] using (cut.walkC.reverse P r).ordered_one_removal P r order
      have chosen (e : Edge G) (cross : s (left G e) ≠ s (right G e)) (old : selected P r e) :
          e ∈ cut.ca ∨ WithdrawalAtLayer P r slotT e := by
        rcases classify cross old with pSide|tSide|shared
        · exact (pt (componentJoin cross pSide.1 component)).elim
        · exact tSide.2
        · exact (tw (componentJoin cross component shared)).elim
      obtain ⟨e,hit,value⟩ := cut.first_outer_slot P r once chosen
      obtain ⟨a,b,z,move,be,route⟩ := planT.last_outer_move P r terminal hit
      have flat := cut.outer_center_flat P r part ac bc cc pb tc (.inr rfl) move (.peak second.integer)
      have vb := blackEndpointValue_at P be move.start.black (F := cut.F)
      refine ⟨seedT,z,move.target,move.white,by linarith,route,?_⟩
      intro d new side on _ side'
      rcases on with fromA|fromB|fromC
      · rcases (sourceP d fromA).1 with low|arm
        · exact (not_le_of_gt (earlier (le_max_left ..)) (low m side)).elim
        · exact (pt (via_symm (endpoint side new arm))).elim
      · rcases (edges d fromB).2 with low|other|own|shared|atW
        · exact (tooLow side low).elim
        · exact (pt (via_symm (endpoint side new other.1))).elim
        · exact own.2 new side'
        · exact (tw (endpoint side new shared)).elim
        · exact (bridge side new atW.1).elim
      · exact (sourceT d fromC).2 (earlier (le_max_right ..)) new side'
  obtain ⟨seed,z,zp,zWhite,zVal,zRoute,added⟩ := anchor
  have only (e : Edge G) (side : m ∈ sides e) (off : ¬atVertex z e) : load P cut.F e = 0 := by
    obtain ⟨srcOn,dstOn⟩ := side_contains side
    have new : ¬selected P r e := by simp [selected,centerLevel _ srcOn,centerLevel _ dstOn]
    have no : ¬(e ∈ cut.ab ∨ e ∈ cut.bt ∨ e ∈ cut.ca) := by
      intro on
      obtain ⟨x,xe,route⟩ := added e new side on new side
      exact off ((route.unique P r none zRoute) ▸ xe)
    have load := cut.loads e
    unfold initial at load
    rw [height_load,if_neg new] at load
    have nA : e ∉ cut.ab := fun h => no (.inl h)
    have nB : e ∉ cut.bt := fun h => no (.inr (.inl h))
    have nC : e ∉ cut.ca := fun h => no (.inr (.inr h))
    simpa [toggle,nA,nB,nC] using load
  have other := cap_rim_only_one_white P zp zWhite only (cut.unit m)
  exact cut.bond.no_one_white_cap P r cut.binary cut.unit mSide zp (by simpa [zVal] using other) whiteOnly

theorem GuardedRelayResidual.no_bounded_outer_terminal
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t m : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (uv : u ≠ v)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (record : FullRelayRecord P r cut)
    (pastU : height P r (center u) ≤ 6*cut.bond.firstLayer-3)
    (pastV : height P r (center v) ≤ 6*cut.bond.firstLayer-3)
    (above : max (level P r u) (level P r v) < cut.bond.firstLayer)
    (peak : m = p ∨ m = t) (terminal : height P r (corner m) = 6*(cut.bond.firstLayer+1))
    (component : ∀ g, cut.bond.shore g = !cut.bond.shore r →
      Via (fun z => 6*cut.bond.firstLayer-3 < height P r z) (corner g) (corner m))
    (bounded : ∀ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
      level P r (src G e) ≤ cut.bond.firstLayer ∧ level P r (dst G e) ≤ cut.bond.firstLayer) :
    False := by
  exact cut.no_bounded_outer_terminal_at P r part ac bc cc qa qb qc ra sq none pb tc first second uv
    record pastU pastV (by omega) (fun _ _ a b =>
      cut.bond.nonroot_corners_joined_near_first P r (by omega) a b)
    above peak terminal component bounded

#print axioms GuardedRelayResidual.no_bounded_outer_terminal

end HeZhang.FacialMap.Sphere.Branch222
