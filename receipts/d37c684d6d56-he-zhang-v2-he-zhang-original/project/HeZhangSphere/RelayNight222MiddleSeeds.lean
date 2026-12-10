import HeZhangSphere.Takeover222CompleteMiddlePorts

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private high_white_wedge_saddle strand_not_high_white two_thirds_higher from HeZhangSphere.Branch222FractionalCutTrace
open private remaining_color from HeZhangSphere.Branch222FractionalCutAbove
open private recorded_strand from HeZhangSphere.Takeover222CompleteMiddlePorts

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The common strand starts at the actual outside corner of the
saddle, or terminates at the short white port. -/
inductive RelayNight222InnerStart (v w : Fin n) (slot : ℕ → Option (Edge G)) (front : Face G) : Prop where
  | short : slot = (fun _ => none) → w ∈ G.neighbors v → RelayNight222InnerStart v w slot front
  | third {g : Face G} {x : Fin n} : height P r (corner g) = 6*(level P r v+1) →
      x ∈ g.val → x ∈ G.neighbors v → StrandSlots P r g (center w) slot →
      StrandFront P r front (center w) →
      (level P r w = level P r v+1 → front = g) → RelayNight222InnerStart v w slot front
  | twoThirds {g : Face G} : height P r (corner g) = 6*(level P r v+1) →
      P.part v = true → v ∈ g.val → StrandSlots P r g (center w) slot → RelayNight222InnerStart v w slot front

private theorem first_strand_center_wedge {q : Face G} {w : Fin n} (path : Strand P r q (center w)) :
    ∃ b, HighWedge P r q b := by
  cases path with
  | blackEnd wedge _ => exact ⟨_,wedge⟩
  | whiteEnd wedge _ _ => exact ⟨_,wedge⟩
  | extend move _ => exact ⟨_,move.start⟩

private theorem third_inner_start_height {v w : Fin n} {tip : Face G}
    (L : Link (G := G) v) {a d : Fin 3} (h : Third P r (L.face a) v)
    (ad : a ≠ d) (xt : L.nbr d ∈ tip.val) (arm : Strand P r tip (center w))
    (none : saddles P r = ∅) : height P r (corner tip) = 6*(level P r v+1) := by
  obtain ⟨b,wedge⟩ := first_strand_center_wedge P r arm
  have white : P.part (L.nbr d) = true := by simp [P.cross _ _ (L.adjacent d),h.black]
  have centerH := (third_side_high P r h ((L.touches a d).mpr ad)).2
  have levelH := (third_base_levels P r L a h).1
  have radius := height_of_radius P r xt
  have tipMod := height_mod P r (corner tip)
  have baseMod := height_mod P r (corner (L.face a))
  simp [phase,white] at radius tipMod baseMod
  have notHigh : ¬height P r (corner tip) < height P r (center (L.nbr d)) := by
    intro high
    have member : tip ∈ saddles P r :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,high_white_wedge_saddle P r xt white high wedge⟩
    simp [none] at member
  omega

/-- The actual side distinguishes the local saddle edge from the
two ordinary strands, whose first corner is strictly above the saddle. -/
def RelayNight222SideBand (v w : Fin n) (p : Face G) (e : Edge G) : Prop :=
  SaddleSidePort P r v w e ∨ StrandTraceEdge P r (6*(level P r v+1)) (corner p) e ∨
    StrandTraceEdge P r (6*(level P r v+1)) (center w) e

private theorem recorded_outer_strand_with_floor {c : Face G → ZMod 3}
    (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) {q p : Face G} (tag : c q = j)
    (a : Strand P r q (corner p)) {v w : Fin n} {guard : Prop} {gate : Edge G → Prop}
    (floor : 6*(level P r v+1) ≤ height P r (corner q)) :
    ∃ outer : ℕ → Option (Edge G), StrandSlots P r q (corner p) outer ∧
      RecordedRelayPath P r (level P r v) guard gate
        (fun e => ∀ inner, SideRelaySeededTrace P r v w q p outer inner e ∧
          RelayNight222SideBand P r v w p e) c i j q p := by
  obtain ⟨t,outer,_,path,front,plan,_⟩ :=
    recorded_strand P r proper ij tag a (show 6*level P r v ≤ height P r (corner q) by omega)
      (fun _ : guard => by omega) (gate := gate)
  change t = p at front
  subst t
  refine ⟨outer,plan,path.mono_trace P r (fun e hit _ => ?_)⟩
  obtain ⟨g,h,b,x,move,lo,rest,record⟩ := hit.1
  have trace : StrandTraceEdge P r 0 (corner p) e := ⟨g,h,b,x,move,Nat.zero_le _,rest,record⟩
  exact ⟨⟨fun _ => .inl ⟨trace,hit.2.1⟩,.inr (.inl ⟨trace,hit.2.2 p rfl⟩)⟩,
    .inr (.inl ⟨g,h,b,x,move,floor.trans lo,rest,record⟩)⟩

private theorem recorded_common_strand_with_front {c : Face G → ZMod 3}
    (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) {q p seed : Face G} (tag : c q = j) {v w : Fin n}
    (a : Strand P r q (center w)) {k : ℕ} {guard : Prop} {gate : Edge G → Prop}
    (lo : 6*k ≤ height P r (corner q)) (higher : guard → 6*k < height P r (corner q))
    (outer : ℕ → Option (Edge G)) (floor : 6*(level P r v+1) ≤ height P r (corner q)) :
    ∃ t, ∃ inner : ℕ → Option (Edge G), c t = j ∧
      RecordedRelayPath P r k guard gate (fun e => SideRelaySeededTrace P r v w seed p outer inner e ∧
        RelayNight222SideBand P r v w p e) c i j q t ∧
      PeakPort P r c i t w ∧ StrandSlots P r q (center w) inner ∧ SharedArmTerminal P r inner t w ∧
      StrandFront P r t (center w) ∧ height P r (corner q) ≤ height P r (corner t) ∧
      (height P r (corner q) = height P r (corner t) → q = t) := by
  obtain ⟨t,slot,color,path,front,plan,lo',eq',last⟩ := strand_traced_front_planned P r proper ij tag a
  have colored : RecordedRelayPath P r k guard gate (fun e => SideRelaySeededTrace P r v w seed p outer slot e ∧
      RelayNight222SideBand P r v w p e) c i j q t := by
    refine ⟨lo,path.mono ?_⟩
    intro x y step
    obtain ⟨e,side,phase,on,tag⟩ := step
    have weakened : StrandTraceEdge P r 0 (center w) e := by
      obtain ⟨a,b,x,y,mv,_,rest,edge⟩ := on
      exact ⟨a,b,x,y,mv,Nat.zero_le _,rest,edge⟩
    refine ⟨e,side,phase,fun g side => lo.trans (on.height_bound P r side),?_,
      ⟨(fun _ => .inr (.inl ⟨weakened,tag.1⟩)),.inr (.inr weakened)⟩,?_⟩
    · intro guard
      exact .inr ⟨x,by simp [side],(higher guard).trans_le (on.height_bound P r (by simp [side]))⟩
    · obtain ⟨a,b,x,y,move,lower,rest,edge⟩ := on
      exact .inr (.inr ⟨a,b,x,y,move,floor.trans lower,rest,edge⟩)
  rcases front with f | f
  · obtain ⟨wedge,peak⟩ := f
    exact ⟨t,slot,color,colored,.black wedge peak,plan,⟨last,fun _ => ⟨w,wedge,(fun _ => rfl),
      fun white => (by simp [wedge.black] at white)⟩⟩,.inl ⟨wedge,peak⟩,lo',eq'⟩
  · obtain ⟨b,wedge,adj,peak⟩ := f
    have out := white_end_outside P r wedge adj peak
    exact ⟨t,slot,color,colored,.white wedge.black adj wedge.onFace out peak (fun g bg wg _ =>
      white_end_leg P r wedge adj out bg (fun eq => out (eq.symm ▸ wg))),plan,
      ⟨last,fun _ => ⟨b,wedge,(fun black => by have := P.cross _ _ adj; simp [wedge.black,black] at this),fun _ => ⟨adj,out⟩⟩⟩,
      .inr ⟨b,wedge,adj,peak⟩,lo',eq'⟩

private theorem strand_front_below_center {q : Face G} {w : Fin n} (front : StrandFront P r q (center w)) :
    height P r (corner q) < height P r (center w) := by
  rcases front with ⟨wedge,_⟩ | ⟨b,wedge,adj,peak⟩
  · exact wedge.high
  · exact wedge.high.trans (peak.2 _ (G.symmetric _ _ adj))

/-- A white saddle's actual common strand begins in a high face
incident to that saddle. The plan uses the same slots as the middle walk. -/
def RelayNight222InnerSeed (v w : Fin n) (slot : ℕ → Option (Edge G)) : Prop :=
  P.part v = true → ∃ g : Face G, height P r (corner g) = 6*(level P r v+1) ∧
    v ∈ g.val ∧ StrandSlots P r g (center w) slot

theorem mixed_port_recorded_with_inner_seed {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) (ir : i ≠ c r) (jr : j ≠ c r)
    {v w : Fin n} {p seed : Face G} (pi : c p = i) (peak : CenterPeak P r w)
    (m : MixedPortSeed P r v p w seed) (noSaddles : saddles P r = ∅)
    {guard : Prop} {allowed : Edge G → Prop}
    (clear : guard → level P r v < level P r w ∧ ∀ x, CenterPeak P r x → x = w)
    (bottom : ∀ e, atVertex v e → selected P r e → allowed e) :
    ∃ q, ∃ outer inner : ℕ → Option (Edge G), c q = j ∧
      RecordedRelayPath P r (level P r v) guard allowed
        (fun e => SideRelaySeededTrace P r v w seed p outer inner e ∧ RelayNight222SideBand P r v w p e) c i j p q ∧
      PeakPort P r c i q w ∧ StrandSlots P r seed (corner p) outer ∧
      (inner = (fun _ => none) ∨ ∃ g, StrandSlots P r g (center w) inner) ∧
      SharedArmTerminal P r inner q w ∧ RelayNight222InnerStart P r v w inner q ∧
      RelayNight222InnerSeed P r v w inner := by
  cases m with
  | @third v w p g L a b d ab ad bd h xi xout ap shared =>
    have gi := (ap.endpoint P r c proper).1.symm.trans pi
    have hd (l : Fin 3) : 6*level P r v ≤ height P r (corner (L.face l)) := by
      have kv := (third_base_levels P r L a h).1
      rw [h.flat _ (L.incident l)]
      omega
    have above {t : Face G} {l : Fin 3} (al : a ≠ l) (xt : L.nbr l ∈ t.val) :
        6*level P r v ≤ height P r (corner t) := by
      have lev := (third_side_high P r h ((L.touches a l).mpr al)).2
      have rad := height_of_radius P r xt
      have white : P.part (L.nbr l) = true := by simp [P.cross _ _ (L.adjacent l),h.black]
      simp [phase,white] at rad
      have base := hd a
      omega
    have strictTip {z : Face G} {l : Fin 3} (al : a ≠ l) (xz : L.nbr l ∈ z.val) (bz : v ∉ z.val) :
        guard → 6*level P r v < height P r (corner z) := by
      intro clearHyp
      rcases third_entrance P r h ((L.touches a l).mpr al) with top|⟨z',xz',bz',rise,_⟩
      · have yw := (clear clearHyp).2 _ top
        have wh := (third_side_high P r h ((L.touches a l).mpr al)).2
        rw [yw] at wh
        have kw := (clear clearHyp).1
        have kv := (third_base_levels P r L a h).1
        have md := height_mod P r (corner (L.face a))
        simp [phase] at md
        change level P r v < height P r (center w)/6 at kw
        rw [wh,kv] at kw
        omega
      · have same : z = z' :=
          Classical.byContradiction (fun ne => bz
            (other_corners_shared (G.symmetric _ _ (L.adjacent l)) xz' bz' xz ne))
        rw [same,rise]
        exact (hd a).trans_lt (Nat.lt_add_of_pos_right (by decide))
    have exactBase (l : Fin 3) : height P r (corner (L.face l)) = 6*level P r v := by
      have kv := (third_base_levels P r L a h).1
      have md := height_mod P r (corner (L.face a))
      simp [phase] at md
      rw [h.flat _ (L.incident l)]
      omega
    have port {e : Edge G} {t : Face G} {l m : Fin 3} (al : a ≠ l) (lm : l ≠ m)
        (xt : L.nbr l ∈ t.val) (off : v ∉ t.val) (side : sides e = {t,L.face m})
        (new : ¬selected P r e) (high : (saddles P r = ∅ ∧ (∀ x, CenterPeak P r x → x = w) ∧
          level P r v < level P r w) → height P r (corner t) = 6*(level P r v+1)) :
        SaddleSidePort P r v w e := by
      have ne : t ≠ L.face m := fun eq => off (eq ▸ L.incident m)
      obtain ⟨d,atX,ds⟩ := incident_dual_edge xt ((neighbor_on_corner L m l).mpr lm.symm) ne
      have on : atVertex (L.nbr l) e := (sides_injective (ds.trans side.symm)) ▸ atX
      have white : P.part (L.nbr l) = true := by simp [P.cross _ _ (L.adjacent l),h.black]
      obtain ⟨hv,ht⟩ := third_side_high P r h ((L.touches a l).mpr al)
      have rad := height_of_radius P r xt
      simp [phase,white] at rad
      have base := exactBase a
      exact .third side new on (L.adjacent l) off h.black white (by unfold level; omega)
        (exactBase m) (by omega) high
    have outerExact (no : saddles P r = ∅) : height P r (corner seed) = 6*(level P r v+1) := by
      have white : P.part (L.nbr b) = true := by simp [P.cross _ _ (L.adjacent b),h.black]
      have ht := (third_side_high P r h ((L.touches a b).mpr ab)).2
      have rad := height_of_radius P r xi
      simp [phase,white] at rad
      have base := exactBase a
      have bound := strand_not_high_white P r ap (gi ▸ ir) no xi white
      omega
    obtain ⟨outer,plan,ascending⟩ := recorded_outer_strand_with_floor P r proper ij.symm gi ap
      (outerExact noSaddles).ge (guard := guard) (v := v) (w := w) (gate := allowed)
    have path := ascending.reverse P r
    have ak := third_base_color P r h c proper
    have same := tip_color L c proper xi xout
    have ai := same.symm.trans gi
    have sep {x y : Fin 3} (ne : x ≠ y) : c (L.face x) ≠ c (L.face y) :=
      fun e => ne (L.faces (around_distinct G c proper (L.incident x) (L.incident y) e))
    have dj := remaining_color i j (c r) (c (L.face d)) ij ir jr (ai ▸ sep bd.symm) (ak ▸ sep ad.symm)
    obtain ⟨e,es,en⟩ := third_short_relay_port P r L ab bd h xi xout
    obtain ⟨base,bs,bo⟩ := third_relay_base P r L ab ad bd h
    have lower := path.tail P r es (.inl ⟨gi,dj,en⟩) (hd d)
      (fun h => .inr ⟨seed,by simp [es],strictTip ab xi xout h⟩) (fun _ => ⟨⟨fun old => (en old).elim,.inl (port ab bd xi xout es en (fun h => outerExact h.1))⟩,
        .inl (port ab bd xi xout es en (fun h => outerExact h.1))⟩)
    cases shared with
    | short eq =>
      subst w
      refine ⟨L.face d,outer,(fun _ => none),dj,lower.mono_trace P r (fun _ h => h _),.white h.black (L.adjacent d) (L.incident d)
        (fun h => (neighbor_on_corner L d d).mp h rfl) peak ?_,plan,.inl rfl,⟨by simp [LastStrandApproach],
          fun h => by obtain ⟨_,_,impossible⟩ := h; simp at impossible⟩,.short rfl (L.adjacent d),?_⟩
      · intro u bu _ ui
        have eq := around_distinct G c proper bu (L.incident b) (ui.trans ai.symm)
        subst u
        exact ⟨base,by simpa [Finset.pair_comm] using bs,bo⟩
      · intro white
        simp [h.black] at white
    | @long t xt out arm =>
      have tj := (tip_color L c proper xt out).trans dj
      obtain ⟨f,fs,fn⟩ := third_short_relay_port P r L ad bd.symm h xt out
      have fs' : sides f = {L.face b,t} := by simpa [Finset.pair_comm] using fs
      have innerExact (unique : ∀ x, CenterPeak P r x → x = w)
          (higher : level P r v < level P r w) : height P r (corner t) = 6*(level P r v+1) := by
        rcases third_entrance P r h ((L.touches a d).mpr ad) with peakD|⟨t',xt',out',rise,_⟩
        · have eq := unique _ peakD
          obtain ⟨hv,ht⟩ := third_side_high P r h ((L.touches a d).mpr ad)
          rw [exactBase a] at hv
          rw [exactBase a,eq] at ht
          unfold level at higher
          omega
        · have same : t = t' := Classical.byContradiction (fun ne => out
              (other_corners_shared (G.symmetric _ _ (L.adjacent d)) xt' out' xt ne))
          rw [same,rise,exactBase]
          omega
      have bs' : sides base = {L.face d,L.face b} := by simpa [Finset.pair_comm] using bs
      have contact : atVertex v base := by
        obtain ⟨e,hit,esame⟩ := incident_dual_edge (L.incident b) (L.incident d)
          (fun eq => bd (L.faces eq))
        exact (sides_injective (esame.trans bs.symm)) ▸ hit
      have basePort : SaddleSidePort P r v w base :=
        .selectedAtBase contact h.black bo (fun g ge => by
          rw [bs',Finset.mem_insert,Finset.mem_singleton] at ge
          rcases ge with rfl|rfl
          · exact exactBase d
          · exact exactBase b)
      have innerPort := port ad bd.symm xt out fs fn (fun h => innerExact h.2.1 h.2.2)
      have whole := (lower.tail P r bs' (.inr ⟨dj,ai,bo⟩) (hd b)
        (fun _ => .inl (bottom _ contact bo))
        (fun _ => ⟨⟨fun _ => .inr (.inr ⟨contact,h.black⟩),.inl basePort⟩,.inl basePort⟩)).tail P r
        fs' (.inl ⟨ai,tj,fn⟩) (above ad xt)
        (fun h => .inr ⟨t,by simp [fs'],strictTip ad xt out h⟩)
        (fun _ => ⟨⟨fun old => (fn old).elim,.inl innerPort⟩,.inl innerPort⟩)
      have firstHeight := third_inner_start_height P r L h ad xt arm noSaddles
      obtain ⟨q,inner,qj,up,last,innerPlan,terminal,front,loTip,eqTip⟩ := recorded_common_strand_with_front P r proper ij tj arm (above ad xt)
        (strictTip ad xt out) outer firstHeight.ge (v := v) (p := p) (seed := seed) (gate := allowed)
      refine ⟨q,outer,inner,qj,(whole.mono_trace P r (fun _ h => h inner)).trans P r up,last,plan,.inr ⟨_,innerPlan⟩,
        terminal,.third firstHeight xt (L.adjacent d) innerPlan front ?_,?_⟩
      · intro atW
        have hi := strand_front_below_center P r front
        have mod := height_mod P r (corner q)
        simp [phase] at mod
        rw [←atW] at firstHeight
        exact (eqTip (by unfold level at firstHeight; omega)).symm
      · intro white
        simp [h.black] at white
  | @twoThirds b v w s t g d p h gd bg vg bd vd ap arm =>
    have gi := (ap.endpoint P r c proper).1.symm.trans pi
    have above {a : Face G} (ba : b ∈ a.val) (va : v ∈ a.val) : 6*level P r v < height P r (corner a) := by
      have ne : a ≠ s := fun eq => h.outside (eq ▸ va)
      have gh := h.fan.2.2 a ba ne
      have br := height_of_radius P r h.fan.2.1
      have bh := fan_black_high P r h.fan b h.fan.2.1 h.fan.1
      have gap := centroid_gap r h.across h.fan.1
      simp [phase,h.fan.1] at br
      unfold level
      omega
    have shapeHeight {g : Face G} (ba : b ∈ g.val) (va : v ∈ g.val) :
        height P r (corner g) = 6*(level P r v+1) := by
      have ne : g ≠ s := fun eq => h.outside (eq ▸ va)
      have up := h.fan.2.2 g ba ne
      obtain ⟨_,j,_,base,lev⟩ := two_thirds_trace P r h
      unfold level
      omega
    obtain ⟨outer,plan,ascending⟩ := recorded_outer_strand_with_floor P r proper ij.symm gi ap
      (shapeHeight bg vg).ge (guard := guard) (v := v) (w := w) (gate := allowed)
    have path := ascending.reverse P r
    have sr := fan_root_color P r c proper h.fan
    have ds : s ≠ d := fun eq => h.outside (eq.symm ▸ vd)
    have di : c d ≠ i := fun eq => gd (around_distinct G c proper bg bd (gi.trans eq.symm))
    have dr : c d ≠ c r := fun eq => ds (around_distinct G c proper h.fan.2.1 bd (sr.trans eq.symm))
    have dj := remaining_color _ _ _ _ ij ir jr di dr
    obtain ⟨e,es,en⟩ := two_thirds_relay_port P r h gd bg vg bd vd
    obtain ⟨q,inner,qj,up,last,innerPlan,terminal,front,loTip,eqTip⟩ := recorded_common_strand_with_front P r proper ij (guard := guard) dj arm
      (above bd vd).le (fun _ => above bd vd) outer (shapeHeight bd vd).ge (v := v) (p := p) (seed := seed) (gate := allowed)
    have bridgePort : SaddleSidePort P r v w e := by
      obtain ⟨dv,atV,sv⟩ := incident_dual_edge vg vd gd
      obtain ⟨db,atB,sb⟩ := incident_dual_edge bg bd gd
      have vb : P.part v = true := by simp [P.cross _ _ h.across,h.fan.1]
      have gh {a : Face G} (ba : b ∈ a.val) (va : v ∈ a.val) :
          height P r (corner a) = 6*(level P r v+1) := by
        have ne : a ≠ s := fun eq => h.outside (eq ▸ va)
        have hh := h.fan.2.2 a ba ne
        obtain ⟨_,j,_,base,lev⟩ := two_thirds_trace P r h
        unfold level
        omega
      have levels : level P r b = level P r v := by
        obtain ⟨_,j,_,base,lev⟩ := two_thirds_trace P r h
        have nr := height_of_radius P r h.fan.2.1
        have rb := fan_black_high P r h.fan b h.fan.2.1 h.fan.1
        simp [phase,h.fan.1] at nr
        unfold level
        omega
      exact .twoThirds es en ((sides_injective (sv.trans es.symm)) ▸ atV)
        ((sides_injective (sb.trans es.symm)) ▸ atB) h.across h.fan.1 vb levels (gh bg vg) (gh bd vd)
    have entered := path.tail P r es (.inl ⟨gi,dj,en⟩) (above bd vd).le
      (fun _ => .inr ⟨d,by simp [es],above bd vd⟩) (fun _ => ⟨⟨fun old => (en old).elim,.inl bridgePort⟩,.inl bridgePort⟩)
    have firstHeight : height P r (corner d) = 6*(level P r v+1) := by
      have step := (two_thirds_higher P r h bd vd).1
      obtain ⟨_,j,_,base,lev⟩ := two_thirds_trace P r h
      unfold level
      omega
    exact ⟨q,outer,inner,qj,(entered.mono_trace P r (fun _ h => h inner)).trans P r up,last,plan,.inr ⟨_,innerPlan⟩,
      terminal,.twoThirds firstHeight (by simp [P.cross _ _ h.across,h.fan.1]) vd innerPlan,
      fun _ => ⟨d,firstHeight,vd,innerPlan⟩⟩


theorem mixed_port_recorded_with_both_starts {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) (ir : i ≠ c r) (jr : j ≠ c r)
    {v w : Fin n} {p seed : Face G} (pi : c p = i) (peak : CenterPeak P r w)
    (m : MixedPortSeed P r v p w seed) (noSaddles : saddles P r = ∅)
    {guard : Prop} {allowed : Edge G → Prop}
    (clear : guard → level P r v < level P r w ∧ ∀ x, CenterPeak P r x → x = w)
    (bottom : ∀ e, atVertex v e → selected P r e → allowed e) :
    ∃ q, ∃ outer inner : ℕ → Option (Edge G), c q = j ∧
      RecordedRelayPath P r (level P r v) guard allowed
        (fun e => SideRelaySeededTrace P r v w seed p outer inner e ∧ RelayNight222SideBand P r v w p e) c i j p q ∧
      PeakPort P r c i q w ∧ StrandSlots P r seed (corner p) outer ∧
      (inner = (fun _ => none) ∨ ∃ g, StrandSlots P r g (center w) inner) ∧
      SharedArmTerminal P r inner q w ∧ RelayNight222InnerStart P r v w inner q := by
  obtain ⟨q,outer,inner,color,path,port,outPlan,inPlan,last,start,_⟩ :=
    mixed_port_recorded_with_inner_seed P r proper ij ir jr pi peak m noSaddles clear bottom
  exact ⟨q,outer,inner,color,path,port,outPlan,inPlan,last,start⟩

#print axioms mixed_port_recorded_with_inner_seed
#print axioms mixed_port_recorded_with_both_starts

end HeZhang.FacialMap.Sphere.Branch222
