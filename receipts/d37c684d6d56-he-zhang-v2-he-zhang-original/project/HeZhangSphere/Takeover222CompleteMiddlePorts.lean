import HeZhangSphere.Takeover222CompleteMiddleTrace

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Branch600 Branch330
open private remaining_color from HeZhangSphere.Branch222FractionalCutAbove
open private strand_not_high_white from HeZhangSphere.Branch222FractionalCutTrace

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- A guarded path whose retained edges satisfy a geometric trace
predicate in addition to the old height and gate conditions. -/
def RecordedRelayEdge (k : ℕ) (guard : Prop) (gate trace : Edge G → Prop) (e : Edge G) : Prop :=
  (∀ g ∈ sides e, 6*k ≤ height P r (corner g)) ∧
  (guard → RelayGateAbove P r k gate e) ∧ trace e

def RecordedRelayPath (k : ℕ) (guard : Prop) (gate trace : Edge G → Prop)
    (c : Face G → ZMod 3) (i j : ZMod 3) (x y : Face G) : Prop :=
  (6*k ≤ height P r (corner x)) ∧
    TracedRelayPath P r (RecordedRelayEdge P r k guard gate trace) c i j x y

theorem RecordedRelayPath.last {k guard gate trace c i j x y}
    (a : RecordedRelayPath P r k guard gate trace c i j x y) :
    6*k ≤ height P r (corner y) := by
  rcases a with ⟨first,path⟩
  cases path with
  | refl => exact first
  | tail _ step =>
    obtain ⟨e,ends,_,h,_,_⟩ := step
    exact h _ (by simp [ends])

theorem RecordedRelayPath.reverse {k guard gate trace c i j x y}
    (a : RecordedRelayPath P r k guard gate trace c i j x y) :
    RecordedRelayPath P r k guard gate trace c j i y x :=
  ⟨a.last P r,a.2.reverse P r⟩

theorem RecordedRelayPath.trans {k guard gate trace c i j x y z}
    (a : RecordedRelayPath P r k guard gate trace c i j x y)
    (b : RecordedRelayPath P r k guard gate trace c i j y z) :
    RecordedRelayPath P r k guard gate trace c i j x z :=
  ⟨a.1,a.2.trans b.2⟩

theorem RecordedRelayPath.tail {k guard gate trace c i j x y z}
    (a : RecordedRelayPath P r k guard gate trace c i j x y)
    {e : Edge G} (side : sides e = {y,z})
    (tag : (c y = i ∧ c z = j ∧ ¬selected P r e) ∨ (c y = j ∧ c z = i ∧ selected P r e))
    (top : 6*k ≤ height P r (corner z)) (allowed : guard → RelayGateAbove P r k gate e)
    (on : trace e) :
    RecordedRelayPath P r k guard gate trace c i j x z := by
  refine ⟨a.1,a.2.tail ⟨e,side,tag,?_,allowed,on⟩⟩
  intro g hg
  rw [side,Finset.mem_insert,Finset.mem_singleton] at hg
  rcases hg with rfl|rfl
  · exact a.last P r
  · exact top

theorem RecordedRelayPath.mono_trace {k guard gate trace trace' c i j x y}
    (a : RecordedRelayPath P r k guard gate trace c i j x y)
    (mono : ∀ e, trace e → trace' e) : RecordedRelayPath P r k guard gate trace' c i j x y :=
  ⟨a.1,a.2.mono (fun _ _ ⟨e,side,tag,lo,ok,on⟩ => ⟨e,side,tag,lo,ok,mono e on⟩)⟩

private theorem recorded_strand {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) {q : Face G} {dest : Site G} (tag : c q = j)
    (a : Strand P r q dest) {k : ℕ} {guard : Prop} {gate : Edge G → Prop}
    (start : 6*k ≤ height P r (corner q)) (clear : guard → 6*k < height P r (corner q)) :
    ∃ p, ∃ slot : ℕ → Option (Edge G), c p = j ∧
      RecordedRelayPath P r k guard gate
        (fun e => StrandTraceEdge P r (height P r (corner q)) dest e ∧
          WithdrawalAtLayer P r slot e ∧ StrandTipTrace P r q dest e) c i j q p ∧ StrandFront P r p dest ∧ StrandSlots P r q dest slot ∧ LastStrandApproach P r slot p := by
  obtain ⟨t,slot,color,path,front,plan,_,_,last⟩ := strand_traced_front_planned P r proper ij tag a
  refine ⟨t,slot,color,⟨start,path.mono ?_⟩,front,plan,last⟩
  intro x y step
  obtain ⟨e,side,h,on,record⟩ := step
  refine ⟨e,side,h,fun g gMem => start.trans (on.height_bound P r gMem),?_,on,record⟩
  exact fun grd => .inr ⟨x,by simp [side],(clear grd).trans_le (on.height_bound P r (by simp [side]))⟩

/-- A selected edge on a saddle-to-peak side is on one of its two
genuine inward strands or incident to the saddle. -/
def SideRelayTrace (v w : Fin n) (p : Face G) (outer inner : ℕ → Option (Edge G)) (e : Edge G) : Prop :=
  selected P r e →
    (StrandTraceEdge P r 0 (corner p) e ∧ WithdrawalAtLayer P r outer e) ∨
    (StrandTraceEdge P r 0 (center w) e ∧ WithdrawalAtLayer P r inner e) ∨
    (atVertex v e ∧ P.part v = false)

/-- Every side edge lies near the saddle or on one of the two
recorded strands, including the newly added edges. -/
def SideRelayAllTrace (v w : Fin n) (p : Face G) (outer inner : ℕ → Option (Edge G)) (e : Edge G) : Prop :=
  SideRelayTrace P r v w p outer inner e ∧
    ((∀ g ∈ sides e, height P r (corner g) ≤ 6*(level P r v+1)) ∨
      StrandTraceEdge P r 0 (corner p) e ∨ StrandTraceEdge P r 0 (center w) e)

/-- The saddle entrance keeps the actual incident vertex and both corners. -/
inductive SaddleSidePort (v w : Fin n) (e : Edge G) : Prop where
  | third {a b : Face G} {x : Fin n} (side : sides e = {a,b})
      (new : ¬selected P r e) (atX : atVertex x e) (adj : x ∈ G.neighbors v)
      (off : v ∉ a.val) (black : P.part v = false) (white : P.part x = true)
      (same : level P r x = level P r v)
      (base : height P r (corner b) = 6*level P r v)
      (tip : height P r (corner a) = 6*level P r v ∨
        height P r (corner a) = 6*(level P r v+1))
      (exactTip : (saddles P r = ∅ ∧ (∀ x, CenterPeak P r x → x = w) ∧
        level P r v < level P r w) → height P r (corner a) = 6*(level P r v+1))
  | twoThirds {a b : Face G} {x : Fin n} (side : sides e = {a,b})
      (new : ¬selected P r e) (atV : atVertex v e) (atX : atVertex x e)
      (adj : v ∈ G.neighbors x) (black : P.part x = false) (white : P.part v = true)
      (same : level P r x = level P r v)
      (aHeight : height P r (corner a) = 6*(level P r v+1))
      (bHeight : height P r (corner b) = 6*(level P r v+1))
  | selectedAtBase (on : atVertex v e) (black : P.part v = false) (old : selected P r e)
      (base : ∀ g ∈ sides e, height P r (corner g) = 6*level P r v)

def SideRelayDetailedTrace (v w : Fin n) (p : Face G)
    (outer inner : ℕ → Option (Edge G)) (e : Edge G) : Prop :=
  SideRelayTrace P r v w p outer inner e ∧
    (SaddleSidePort P r v w e ∨ StrandTraceEdge P r 0 (corner p) e ∨
      StrandTraceEdge P r 0 (center w) e)

/-- The outer branch records the same initial corner as the source walk. -/
def SideRelaySeededTrace (v w : Fin n) (seed p : Face G)
    (outer inner : ℕ → Option (Edge G)) (e : Edge G) : Prop :=
  SideRelayTrace P r v w p outer inner e ∧
    (SaddleSidePort P r v w e ∨
      (StrandTraceEdge P r 0 (corner p) e ∧ TerminalEdgeFrom P r seed p e) ∨
      StrandTraceEdge P r 0 (center w) e)

theorem SideRelaySeededTrace.details {v w : Fin n} {seed p : Face G}
    {outer inner : ℕ → Option (Edge G)} {e : Edge G}
    (h : SideRelaySeededTrace P r v w seed p outer inner e) :
    SideRelayDetailedTrace P r v w p outer inner e :=
  ⟨h.1,h.2.imp id (Or.imp And.left id)⟩

private theorem both_sides_bounded {e : Edge G} {a b : Face G} {k : ℕ}
    (s : sides e = {a,b}) (ha : height P r (corner a) ≤ k) (hb : height P r (corner b) ≤ k) :
    ∀ g ∈ sides e, height P r (corner g) ≤ k := by
  intro g on
  rw [s,Finset.mem_insert,Finset.mem_singleton] at on
  exact on.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb)

theorem SaddleSidePort.height_bound {v w : Fin n} {e : Edge G}
    (port : SaddleSidePort P r v w e) :
    ∀ g ∈ sides e, height P r (corner g) ≤ 6*(level P r v+1) := by
  cases port with
  | third side _ _ _ _ _ _ _ base tip _ =>
    exact both_sides_bounded P r side (tip.elim (fun h => by omega) (fun h => by omega)) (by omega)
  | twoThirds side _ _ _ _ _ _ _ a b => exact both_sides_bounded P r side a.le b.le
  | selectedAtBase _ _ _ base => exact fun g ge => by have := base g ge; omega

theorem SideRelayDetailedTrace.bounds {v w : Fin n} {p : Face G}
    {outer inner : ℕ → Option (Edge G)} {e : Edge G}
    (h : SideRelayDetailedTrace P r v w p outer inner e) :
    SideRelayAllTrace P r v w p outer inner e :=
  ⟨h.1,h.2.imp (SaddleSidePort.height_bound P r) id⟩

private theorem StrandTraceEdge.forget_lower {L : ℕ} {dest : Site G} {e : Edge G}
    (edge : StrandTraceEdge P r L dest e) : StrandTraceEdge P r 0 dest e := by
  obtain ⟨q,t,b,w,mv,_,path,on⟩ := edge
  exact ⟨q,t,b,w,mv,Nat.zero_le _,path,on⟩

private theorem recorded_outer_strand {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) {q p : Face G} (tag : c q = j) (a : Strand P r q (corner p))
    {v w : Fin n} {k : ℕ} {guard : Prop} {gate : Edge G → Prop}
    (lo : 6*k ≤ height P r (corner q)) (higher : guard → 6*k < height P r (corner q)) :
    ∃ outer : ℕ → Option (Edge G), StrandSlots P r q (corner p) outer ∧
      RecordedRelayPath P r k guard gate (fun e => ∀ inner, SideRelaySeededTrace P r v w q p outer inner e) c i j q p := by
  obtain ⟨t,outer,_,path,front,plan,_⟩ := recorded_strand P r proper ij tag a lo higher (gate := gate)
  change t = p at front
  subst t
  exact ⟨outer,plan,path.mono_trace P r (fun _ h _ => ⟨fun _ => .inl ⟨h.1.forget_lower P r,h.2.1⟩,.inr (.inl ⟨h.1.forget_lower P r,h.2.2 p rfl⟩)⟩)⟩

/-- On a nonempty shared arm, the last withdrawal reaches the corner
of the actual terminal port. A white terminal is outside that corner. -/
structure SharedArmTerminal (slot : ℕ → Option (Edge G)) (front : Face G) (w : Fin n) : Prop where
  approach : LastStrandApproach P r slot front
  wedge_of_nonempty : (∃ j e, slot j = some e) →
    ∃ b, HighWedge P r front b ∧
      (P.part w = false → b = w) ∧
      (P.part w = true → w ∈ G.neighbors b ∧ w ∉ front.val)

private theorem recorded_common_strand {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) {q p seed : Face G} (tag : c q = j) {v w : Fin n}
    (a : Strand P r q (center w)) {k : ℕ} {guard : Prop} {gate : Edge G → Prop}
    (lo : 6*k ≤ height P r (corner q)) (higher : guard → 6*k < height P r (corner q))
    (outer : ℕ → Option (Edge G)) :
    ∃ t, ∃ inner : ℕ → Option (Edge G), c t = j ∧
      RecordedRelayPath P r k guard gate (SideRelaySeededTrace P r v w seed p outer inner) c i j q t ∧
      PeakPort P r c i t w ∧ StrandSlots P r q (center w) inner ∧ SharedArmTerminal P r inner t w := by
  obtain ⟨t,inner,color,path,front,plan,last⟩ := recorded_strand P r proper ij tag a lo higher (gate := gate)
  have colored := path.mono_trace P r (trace' := SideRelaySeededTrace P r v w seed p outer inner)
    (fun _ h => ⟨fun _ => .inr (.inl ⟨h.1.forget_lower P r,h.2.1⟩),.inr (.inr (h.1.forget_lower P r))⟩)
  rcases front with ⟨wedge,peak⟩|⟨b,wedge,adj,peak⟩
  · exact ⟨t,inner,color,colored,.black wedge peak,plan,⟨last,fun _ => ⟨w,wedge,(fun _ => rfl),
      fun white => (by simp [wedge.black] at white)⟩⟩⟩
  · have out := white_end_outside P r wedge adj peak
    exact ⟨t,inner,color,colored,.white wedge.black adj wedge.onFace out peak (fun g bg wg _ =>
      white_end_leg P r wedge adj out bg (fun eq => out (eq.symm ▸ wg))),plan,
        ⟨last,fun _ => ⟨b,wedge,(fun black => by have := P.cross _ _ adj; simp [wedge.black,black] at this),fun _ => ⟨adj,out⟩⟩⟩⟩

theorem mixed_port_recorded_seeded {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) (ir : i ≠ c r) (jr : j ≠ c r)
    {v w : Fin n} {p seed : Face G} (pi : c p = i) (peak : CenterPeak P r w)
    (m : MixedPortSeed P r v p w seed)
    (k : ℕ) (bound : k ≤ level P r v) {guard : Prop} {allowed : Edge G → Prop}
    (clear : guard → k < level P r w ∧ ∀ x, CenterPeak P r x → x = w)
    (bottom : ∀ e, atVertex v e → selected P r e → allowed e) :
    ∃ q, ∃ outer inner : ℕ → Option (Edge G), c q = j ∧
      RecordedRelayPath P r k guard allowed (SideRelaySeededTrace P r v w seed p outer inner) c i j p q ∧
      PeakPort P r c i q w ∧ StrandSlots P r seed (corner p) outer ∧
      (inner = (fun _ => none) ∨ ∃ g, StrandSlots P r g (center w) inner) ∧
      SharedArmTerminal P r inner q w := by
  cases m with
  | @third v w p g L a b d ab ad bd h xi xout ap shared =>
    have gi := (ap.endpoint P r c proper).1.symm.trans pi
    have hd (l : Fin 3) : 6*k ≤ height P r (corner (L.face l)) := by
      have kv := (third_base_levels P r L a h).1
      rw [h.flat _ (L.incident l)]
      omega
    have above {t : Face G} {l : Fin 3} (al : a ≠ l) (xt : L.nbr l ∈ t.val) :
        6*k ≤ height P r (corner t) := by
      have lev := (third_side_high P r h ((L.touches a l).mpr al)).2
      have rad := height_of_radius P r xt
      have white : P.part (L.nbr l) = true := by simp [P.cross _ _ (L.adjacent l),h.black]
      simp [phase,white] at rad
      have base := hd a
      omega
    have strictTip {z : Face G} {l : Fin 3} (al : a ≠ l) (xz : L.nbr l ∈ z.val) (bz : v ∉ z.val) :
        guard → 6*k < height P r (corner z) := by
      intro clearHyp
      by_cases lower : k < level P r v
      · have vw := third_side_high P r h ((L.touches a l).mpr al)
        have rad := height_of_radius P r xz
        have white : P.part (L.nbr l) = true := by simp [P.cross _ _ (L.adjacent l),h.black]
        have kv := (third_base_levels P r L a h).1
        have mod := height_mod P r (corner (L.face a))
        simp [phase,white] at rad mod
        omega
      · rcases third_entrance P r h ((L.touches a l).mpr al) with top|⟨z',xz',bz',rise,_⟩
        · have yw := (clear clearHyp).2 _ top
          have wh := (third_side_high P r h ((L.touches a l).mpr al)).2
          rw [yw] at wh
          have kw := (clear clearHyp).1
          have kv := (third_base_levels P r L a h).1
          have md := height_mod P r (corner (L.face a))
          simp [phase] at md
          unfold level at kw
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
    obtain ⟨outer,plan,ascending⟩ := recorded_outer_strand P r proper ij.symm gi ap (above ab xi)
      (strictTip ab xi xout) (v := v) (w := w) (gate := allowed)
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
      (fun h => .inr ⟨seed,by simp [es],strictTip ab xi xout h⟩) (fun _ => ⟨fun old => (en old).elim,.inl (port ab bd xi xout es en (fun h => outerExact h.1))⟩)
    cases shared with
    | short eq =>
      subst w
      refine ⟨L.face d,outer,(fun _ => none),dj,lower.mono_trace P r (fun _ h => h _),.white h.black (L.adjacent d) (L.incident d)
        (fun h => (neighbor_on_corner L d d).mp h rfl) peak ?_,plan,.inl rfl,⟨by simp [LastStrandApproach],
          fun h => by obtain ⟨_,_,impossible⟩ := h; simp at impossible⟩⟩
      intro u bu _ ui
      have eq := around_distinct G c proper bu (L.incident b) (ui.trans ai.symm)
      subst u
      exact ⟨base,by simpa [Finset.pair_comm] using bs,bo⟩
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
      have whole := (lower.tail P r bs' (.inr ⟨dj,ai,bo⟩) (hd b) (fun _ => .inl (bottom _ contact bo)) (fun _ => ⟨fun _ => .inr (.inr ⟨contact,h.black⟩),
        .inl (.selectedAtBase contact h.black bo (fun g ge => by
          rw [bs',Finset.mem_insert,Finset.mem_singleton] at ge
          rcases ge with rfl|rfl
          · exact exactBase d
          · exact exactBase b))⟩)).tail P r
        fs' (.inl ⟨ai,tj,fn⟩) (above ad xt) (fun h => .inr ⟨t,by simp [fs'],strictTip ad xt out h⟩) (fun _ => ⟨fun old => (fn old).elim,.inl (port ad bd.symm xt out fs fn (fun h => innerExact h.2.1 h.2.2))⟩)
      obtain ⟨q,inner,qj,up,last,innerPlan,terminal⟩ := recorded_common_strand P r proper ij tj arm (above ad xt)
        (strictTip ad xt out) outer (v := v) (p := p) (seed := seed) (gate := allowed)
      exact ⟨q,outer,inner,qj,(whole.mono_trace P r (fun _ h => h inner)).trans P r up,last,plan,.inr ⟨_,innerPlan⟩,terminal⟩
  | @twoThirds b v w s t g d p h gd bg vg bd vd ap arm =>
    have gi := (ap.endpoint P r c proper).1.symm.trans pi
    have above {a : Face G} (ba : b ∈ a.val) (va : v ∈ a.val) : 6*k < height P r (corner a) := by
      have ne : a ≠ s := fun eq => h.outside (eq ▸ va)
      have gh := h.fan.2.2 a ba ne
      have br := height_of_radius P r h.fan.2.1
      have bh := fan_black_high P r h.fan b h.fan.2.1 h.fan.1
      have gap := centroid_gap r h.across h.fan.1
      simp [phase,h.fan.1] at br
      unfold level at bound
      omega
    obtain ⟨outer,plan,ascending⟩ := recorded_outer_strand P r proper ij.symm gi ap (above bg vg).le
      (fun _ => above bg vg) (guard := guard) (v := v) (w := w) (gate := allowed)
    have path := ascending.reverse P r
    have sr := fan_root_color P r c proper h.fan
    have ds : s ≠ d := fun eq => h.outside (eq.symm ▸ vd)
    have di : c d ≠ i := fun eq => gd (around_distinct G c proper bg bd (gi.trans eq.symm))
    have dr : c d ≠ c r := fun eq => ds (around_distinct G c proper h.fan.2.1 bd (sr.trans eq.symm))
    have dj := remaining_color _ _ _ _ ij ir jr di dr
    obtain ⟨e,es,en⟩ := two_thirds_relay_port P r h gd bg vg bd vd
    obtain ⟨q,inner,qj,up,last,innerPlan,terminal⟩ := recorded_common_strand P r proper ij (guard := guard) dj arm
      (above bd vd).le (fun _ => above bd vd) outer (v := v) (p := p) (seed := seed) (gate := allowed)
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
      (fun _ => .inr ⟨d,by simp [es],above bd vd⟩) (fun _ => ⟨fun old => (en old).elim,.inl bridgePort⟩)
    exact ⟨q,outer,inner,qj,(entered.mono_trace P r (fun _ h => h inner)).trans P r up,last,plan,.inr ⟨_,innerPlan⟩,terminal⟩

theorem mixed_port_recorded_detailed {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) (ir : i ≠ c r) (jr : j ≠ c r)
    {v w : Fin n} {p : Face G} (pi : c p = i) (peak : CenterPeak P r w)
    (m : MixedPort P r v p w)
    (k : ℕ) (bound : k ≤ level P r v) {guard : Prop} {allowed : Edge G → Prop}
    (clear : guard → k < level P r w ∧ ∀ x, CenterPeak P r x → x = w)
    (bottom : ∀ e, atVertex v e → selected P r e → allowed e) :
    ∃ q, ∃ outer inner : ℕ → Option (Edge G), c q = j ∧
      RecordedRelayPath P r k guard allowed (SideRelayDetailedTrace P r v w p outer inner) c i j p q ∧
      PeakPort P r c i q w ∧ (∃ g, StrandSlots P r g (corner p) outer) ∧
      (inner = (fun _ => none) ∨ ∃ g, StrandSlots P r g (center w) inner) ∧
      SharedArmTerminal P r inner q w := by
  obtain ⟨seed,out⟩ := m.outer_seed P r
  obtain ⟨q,outer,inner,color,path,port,outerPlan,innerPlan,terminal⟩ :=
    mixed_port_recorded_seeded P r proper ij ir jr pi peak out k bound clear bottom
  exact ⟨q,outer,inner,color,path.mono_trace P r (fun _ h => h.details P r),port,⟨seed,outerPlan⟩,innerPlan,terminal⟩

theorem mixed_port_recorded_all {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) (ir : i ≠ c r) (jr : j ≠ c r)
    {v w : Fin n} {p : Face G} (pi : c p = i) (peak : CenterPeak P r w) (m : MixedPort P r v p w)
    (k : ℕ) (bound : k ≤ level P r v) {guard : Prop} {allowed : Edge G → Prop}
    (clear : guard → k < level P r w ∧ ∀ x, CenterPeak P r x → x = w)
    (bottom : ∀ e, atVertex v e → selected P r e → allowed e) :
    ∃ q, ∃ outer inner : ℕ → Option (Edge G), c q = j ∧
      RecordedRelayPath P r k guard allowed (SideRelayAllTrace P r v w p outer inner) c i j p q ∧
      PeakPort P r c i q w ∧ (∃ g, StrandSlots P r g (corner p) outer) ∧
      (inner = (fun _ => none) ∨ ∃ g, StrandSlots P r g (center w) inner) ∧
      SharedArmTerminal P r inner q w:= by
  obtain ⟨q,outer,inner,color,path,port,outerPlan,innerPlan,terminal⟩ :=
    mixed_port_recorded_detailed P r proper ij ir jr pi peak m k bound clear bottom
  exact ⟨q,outer,inner,color,path.mono_trace P r (fun _ h => h.bounds P r),port,outerPlan,innerPlan,terminal⟩

theorem mixed_port_recorded {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) (ir : i ≠ c r) (jr : j ≠ c r)
    {v w : Fin n} {p : Face G} (pi : c p = i) (peak : CenterPeak P r w) (m : MixedPort P r v p w)
    (k : ℕ) (bound : k ≤ level P r v) {guard : Prop} {allowed : Edge G → Prop}
    (clear : guard → k < level P r w ∧ ∀ x, CenterPeak P r x → x = w)
    (bottom : ∀ e, atVertex v e → selected P r e → allowed e) :
    ∃ q, ∃ outer inner : ℕ → Option (Edge G), c q = j ∧
      RecordedRelayPath P r k guard allowed (SideRelayTrace P r v w p outer inner) c i j p q ∧
      PeakPort P r c i q w := by
  obtain ⟨q,outer,inner,color,path,port,_,_,_⟩ := mixed_port_recorded_all P r proper ij ir jr pi peak m k bound clear bottom
  exact ⟨q,outer,inner,color,path.mono_trace P r (fun _ h => h.1),port⟩

/-- A bridge edge borders a face incident to the shared peak. -/
def SharedBridgeTrace (w : Fin n) (e : Edge G) : Prop :=
  ∃ g ∈ sides e, w ∈ g.val

/-- Provenance of every old selected edge on the middle walk. -/
def MiddleRelayTrace (u v w : Fin n) (p t : Face G) (e : Edge G) : Prop :=
  selected P r e → StrandTraceEdge P r 0 (corner p) e ∨ StrandTraceEdge P r 0 (corner t) e ∨
    StrandTraceEdge P r 0 (center w) e ∨ (atVertex u e ∧ P.part u = false) ∨
      (atVertex v e ∧ P.part v = false) ∨ SharedBridgeTrace w e

/-- The actual middle walk records one selected slot per layer on each
of its four strands. -/
def MiddleWithdrawalTraceWith (u v w : Fin n) (p t : Face G)
    (outerP outerT innerU innerV : ℕ → Option (Edge G)) (bridge : Edge G → Prop) (e : Edge G) : Prop :=
  selected P r e →
    (StrandTraceEdge P r 0 (corner p) e ∧ WithdrawalAtLayer P r outerP e) ∨
    (StrandTraceEdge P r 0 (corner t) e ∧ WithdrawalAtLayer P r outerT e) ∨
    (StrandTraceEdge P r 0 (center w) e ∧
      (WithdrawalAtLayer P r innerU e ∨ WithdrawalAtLayer P r innerV e)) ∨
    (atVertex u e ∧ P.part u = false) ∨ (atVertex v e ∧ P.part v = false) ∨ bridge e

abbrev MiddleWithdrawalTrace (u v w : Fin n) (p t : Face G)
    (outerP outerT innerU innerV : ℕ → Option (Edge G)) :=
  MiddleWithdrawalTraceWith P r u v w p t outerP outerT innerU innerV (SharedBridgeTrace w)

theorem MiddleWithdrawalTraceWith.mono {u v w : Fin n} {p t : Face G}
    {outerP outerT innerU innerV : ℕ → Option (Edge G)} {e : Edge G}
    {a b : Edge G → Prop}
    (record : MiddleWithdrawalTraceWith P r u v w p t outerP outerT innerU innerV a e)
    (h : a e → b e) : MiddleWithdrawalTraceWith P r u v w p t outerP outerT innerU innerV b e := by
  intro old
  rcases record old with hp|ht|hw|hu|hv|bridge
  · exact .inl hp
  · exact .inr (.inl ht)
  · exact .inr (.inr (.inl hw))
  · exact .inr (.inr (.inr (.inl hu)))
  · exact .inr (.inr (.inr (.inr (.inl hv))))
  · exact .inr (.inr (.inr (.inr (.inr (h bridge)))))

theorem MiddleWithdrawalTrace.provenance {u v w : Fin n} {p t : Face G}
    {outerP outerT innerU innerV : ℕ → Option (Edge G)} {e : Edge G}
    (record : MiddleWithdrawalTrace P r u v w p t outerP outerT innerU innerV e) :
    MiddleRelayTrace P r u v w p t e := by
  intro old
  rcases record old with hp|ht|hw|hu|hv|bridge
  · exact .inl hp.1
  · exact .inr (.inl ht.1)
  · exact .inr (.inr (.inl hw.1))
  · exact .inr (.inr (.inr (.inl hu)))
  · exact .inr (.inr (.inr (.inr (.inl hv))))
  · exact .inr (.inr (.inr (.inr (.inr bridge))))

def SharedBridgeAllTrace (w : Fin n) (e : Edge G) : Prop :=
  SharedBridgeTrace w e ∧ (¬selected P r e → atVertex w e)

/-- The black bridge passes through the peak itself. The white bridge
withdraws at the terminal corner of its arriving or departing strand. -/
def SharedBridgePorts (q t : Face G) (w : Fin n) (e : Edge G) : Prop :=
  SharedBridgeAllTrace P r w e ∧
    (selected P r e → (P.part w = false ∧ atVertex w e) ∨
      (P.part w = true ∧ (q ∈ sides e ∨ t ∈ sides e))) ∧
    (¬selected P r e → P.part w = true)

/-- The geometric source of every edge in the middle walk. -/
def MiddleAllTrace (u v w : Fin n) (p t : Face G) (e : Edge G) : Prop :=
  (∀ g ∈ sides e, height P r (corner g) ≤ 6*(max (level P r u) (level P r v)+1)) ∨
    StrandTraceEdge P r 0 (corner p) e ∨ StrandTraceEdge P r 0 (corner t) e ∨
    StrandTraceEdge P r 0 (center w) e ∨ SharedBridgeAllTrace P r w e

/-- A middle-walk addition on either outer strand retains the same
seed as the ordered source walk to that peak. -/
def MiddleAllTraceSeeded (u v w : Fin n) (seedP seedT p t : Face G) (e : Edge G) : Prop :=
  (SaddleSidePort P r u w e ∨ SaddleSidePort P r v w e) ∨
    (StrandTraceEdge P r 0 (corner p) e ∧ TerminalEdgeFrom P r seedP p e) ∨
    (StrandTraceEdge P r 0 (corner t) e ∧ TerminalEdgeFrom P r seedT t e) ∨
    StrandTraceEdge P r 0 (center w) e ∨
    (SharedBridgeAllTrace P r w e ∧ (¬selected P r e → P.part w = true))

theorem MiddleAllTraceSeeded.forget {u v w : Fin n} {seedP seedT p t : Face G} {e : Edge G}
    (h : MiddleAllTraceSeeded P r u v w seedP seedT p t e) : MiddleAllTrace P r u v w p t e := by
  apply h.imp _ (Or.imp And.left (Or.imp And.left (Or.imp id And.left)))
  intro port g ge
  rcases port with pu|pv
  · have width := pu.height_bound P r g ge
    have le := le_max_left (level P r u) (level P r v)
    omega
  · have width := pv.height_bound P r g ge
    have le := le_max_right (level P r u) (level P r v)
    omega

theorem SaddleSidePort.same_level {v w : Fin n} {e : Edge G}
    (port : SaddleSidePort P r v w e) (new : ¬selected P r e) :
    level P r (src G e) = level P r v ∧ level P r (dst G e) = level P r v := by
  have eq : level P r (src G e) = level P r (dst G e) := Classical.not_not.mp new
  cases port with
  | third _ _ on _ _ _ _ same _ _ _ =>
    rcases on with h|h
    · rw [h] at eq ⊢
      exact ⟨same,eq.symm.trans same⟩
    · rw [h] at eq ⊢
      exact ⟨eq.trans same,same⟩
  | twoThirds _ _ on _ _ _ _ _ _ _ =>
    rcases on with h|h
    · exact ⟨congrArg (level P r) h,eq.symm.trans (congrArg (level P r) h)⟩
    · exact ⟨eq.trans (congrArg (level P r) h),congrArg (level P r) h⟩
  | selectedAtBase _ _ old _ => exact (new old).elim

private theorem recorded_peak_bridge_all {k : ℕ} {c : Face G → ZMod 3}
    (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) {q t : Face G} {w : Fin n} (qj : c q = j) (ti : c t = i)
    (a : PeakPort P r c i q w) (b : PeakPort P r c j t w)
    (lo : 6*k ≤ height P r (corner q)) (hi : 6*k ≤ height P r (corner t))
    {guard : Prop} {allowed : Edge G → Prop} (clear : guard → k < level P r w) :
    RecordedRelayPath P r k guard allowed (SharedBridgePorts P r q t w) c i j q t := by
  have qt : q ≠ t := fun e => ij (ti.symm.trans ((congrArg c e).symm.trans qj))
  have white {v : Fin n} (vB : P.part v = false) (adj : w ∈ G.neighbors v) : P.part w = true := by
    simp [P.cross _ _ adj,vB]
  cases a with
  | black qa peak =>
    cases b with
    | black tb _ =>
      obtain ⟨e,es,old⟩ := black_peak_relay P r qa tb peak qt
      have higher (h : guard) : 6*k < height P r (corner q) := by
        have rad := height_of_radius P r qa.onFace
        have b := qa.high
        have wl := clear h
        unfold level at wl
        simp [phase,qa.black] at rad
        omega
      let atQ : RecordedRelayPath P r k guard allowed (SharedBridgePorts P r q t w) c i j q q := ⟨lo,.refl⟩
      exact atQ.tail P r es (.inr ⟨qj,ti,old⟩) hi (fun h => .inr ⟨q,by simp [es],higher h⟩)
        ⟨⟨⟨q,by simp [es],qa.onFace⟩,fun no => (no old).elim⟩,fun _ =>
         .inl ⟨qa.black,by
           obtain ⟨d,wd,ds⟩ := incident_dual_edge qa.onFace tb.onFace qt
           exact (sides_injective (ds.trans es.symm)) ▸ wd⟩,fun no => (no old).elim⟩
    | white black adj _ _ _ _ =>
      have h := white black adj
      simp [qa.black] at h
  | @white x xb xw xq wq peak oldQ =>
    cases b with
    | black ht _ =>
      have h := white xb xw
      simp [ht.black] at h
    | @white y yb yw yt wt _ oldT =>
      obtain ⟨L⟩ := link_exists (G := G) w
      obtain ⟨a,rfl⟩ := L.neighbors x (G.symmetric _ _ xw)
      obtain ⟨b,rfl⟩ := L.neighbors y (G.symmetric _ _ yw)
      have aj : c (L.face a) = j := (tip_color L c proper xq wq).symm.trans qj
      have bi : c (L.face b) = i := (tip_color L c proper yt wt).symm.trans ti
      have ab : a ≠ b := fun h => ij (bi.symm.trans (h ▸ aj))
      obtain ⟨e,es,ep⟩ := oldQ (L.face b) ((neighbor_on_corner L b a).mpr ab.symm) (L.incident b) bi
      obtain ⟨f,fs,fp⟩ := oldT (L.face a) ((neighbor_on_corner L a b).mpr ab) (L.incident a) aj
      obtain ⟨d,wd,ds⟩ := incident_dual_edge (L.incident b) (L.incident a) (fun eq => ab (L.faces eq).symm)
      obtain ⟨z,wz,_,sel⟩ := edge_at P r wd
      have zb : P.part z = false := by simp [P.cross _ _ wz,white xb xw]
      have gap := centroid_gap r (G.symmetric _ _ wz) zb
      have modz := height_mod P r (center z)
      have zw := peak.2 z wz
      simp [phase,zb] at modz
      have unused : ¬selected P r d := fun yes => by
        have diff := sel.mp yes
        unfold level at diff
        omega
      have on (e : Edge G) (old : selected P r e) {x y : Face G} (ports : sides e = {x,y}) :
          height P r (corner x) = height P r (corner y) :=
        (selected_at_height P r old (by simp [ports])).trans (selected_at_height P r old (by simp [ports])).symm
      have htB : 6*k ≤ height P r (corner (L.face b)) := by rw [←on e ep es]; exact lo
      have htA : 6*k ≤ height P r (corner (L.face a)) := by rw [←on f fp fs]; exact hi
      have upper (l : Fin 3) (h : guard) : 6*k < height P r (corner (L.face l)) := by
        have rad := height_of_radius P r (L.incident l)
        have mod := height_mod P r (corner (L.face l))
        have wl := clear h
        have high := peak.1 _ (L.incident l)
        simp [phase,white xb xw] at rad mod
        unfold level at wl
        omega
      let atQ : RecordedRelayPath P r k guard allowed (SharedBridgePorts P r q t w) c i j q q := ⟨lo,.refl⟩
      have start := atQ.tail P r es (.inr ⟨qj,bi,ep⟩) htB
        (fun h => .inr ⟨L.face b,by simp [es],upper b h⟩) ⟨⟨⟨L.face b,by simp [es],L.incident b⟩,fun no => (no ep).elim⟩,
         fun _ => .inr ⟨white xb xw,.inl (by simp [es])⟩,fun no => (no ep).elim⟩
      have fs' : sides f = {L.face a,t} := by simpa [Finset.pair_comm] using fs
      exact (start.tail P r ds (.inl ⟨bi,aj,unused⟩) htA
        (fun h => .inr ⟨L.face b,by simp [ds],upper b h⟩) ⟨⟨⟨L.face b,by simp [ds],L.incident b⟩,fun _ => wd⟩,
         fun old => (unused old).elim,fun _ => white xb xw⟩).tail P r
        fs' (.inr ⟨aj,ti,fp⟩) hi (fun h => .inr ⟨L.face a,by simp [fs'],upper a h⟩)
        ⟨⟨⟨L.face a,by simp [fs'],L.incident a⟩,fun no => (no fp).elim⟩,
         fun _ => .inr ⟨white xb xw,.inr (by simp [fs'])⟩,fun no => (no fp).elim⟩

private theorem recorded_peak_bridge {k : ℕ} {c : Face G → ZMod 3}
    (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) {q t : Face G} {w : Fin n} (qj : c q = j) (ti : c t = i)
    (a : PeakPort P r c i q w) (b : PeakPort P r c j t w)
    (lo : 6*k ≤ height P r (corner q)) (hi : 6*k ≤ height P r (corner t))
    {guard : Prop} {allowed : Edge G → Prop} (clear : guard → k < level P r w) :
    RecordedRelayPath P r k guard allowed (SharedBridgeTrace w) c i j q t := by
  exact (recorded_peak_bridge_all P r proper ij qj ti a b lo hi clear).mono_trace P r (fun _ h => h.1.1)

private theorem recorded_walk_faces {c : Face G → ZMod 3} {i j : ZMod 3}
    {x y : Face G} {vs : List (Face G)} {es : List (Edge G)}
    (walk : RelayWalk P r c i j x y vs es) {k : ℕ}
    (start : 6*k ≤ height P r (corner x))
    (edges : ∀ e ∈ es, ∀ g ∈ sides e, 6*k ≤ height P r (corner g)) :
    ∀ g ∈ vs, 6*k ≤ height P r (corner g) := by
  induction walk with
  | nil x => simpa using start
  | @cons x z y vs es e side tag rest ih =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl|later
    · exact start
    · exact ih (edges e (by simp) z (by simp [side]))
        (fun d hd => edges d (List.mem_cons_of_mem _ hd)) g later

/-- Middle-walk withdrawals retain their exact indexed strands and bridge ports. -/
structure MiddleRoute (u v w : Fin n) (p t : Face G) (es : List (Edge G)) : Prop where
  oriented : ∃ outerP outerT innerU innerV : ℕ → Option (Edge G),
    (∃ g, StrandSlots P r g (corner p) outerP) ∧
    (∃ g, StrandSlots P r g (corner t) outerT) ∧
    (innerU = (fun _ => none) ∨ ∃ g, StrandSlots P r g (center w) innerU) ∧
    (innerV = (fun _ => none) ∨ ∃ g, StrandSlots P r g (center w) innerV) ∧
    ∃ q s, SharedArmTerminal P r innerU q w ∧ SharedArmTerminal P r innerV s w ∧
      ∀ e ∈ es, MiddleWithdrawalTraceWith P r u v w p t outerP outerT innerU innerV
        (SharedBridgePorts P r q s w) e ∧ MiddleAllTrace P r u v w p t e

theorem MiddleRoute.withdrawals {u v w : Fin n} {p t : Face G} {es : List (Edge G)}
    (route : MiddleRoute P r u v w p t es) :
    ∃ outerP outerT innerU innerV : ℕ → Option (Edge G),
      (∃ g, StrandSlots P r g (corner p) outerP) ∧
      (∃ g, StrandSlots P r g (corner t) outerT) ∧
      (innerU = (fun _ => none) ∨ ∃ g, StrandSlots P r g (center w) innerU) ∧
      (innerV = (fun _ => none) ∨ ∃ g, StrandSlots P r g (center w) innerV) ∧
      ∀ e ∈ es, MiddleWithdrawalTrace P r u v w p t outerP outerT innerU innerV e ∧
        MiddleAllTrace P r u v w p t e := by
  obtain ⟨a,b,c,d,ap,bp,cp,dp,q,s,aq,as,on⟩ := route.oriented
  exact ⟨a,b,c,d,ap,bp,cp,dp,fun e he => ⟨(on e he).1.mono P r (fun h => h.1.1),(on e he).2⟩⟩

/-- The outer slots and addition trace belong to the same middle walk. -/
structure MiddleCaps (c : Face G → ZMod 3) (u v w : Fin n) (seedP seedT p t : Face G) (es : List (Edge G)) : Prop where
  traced : ∃ outerP outerT innerU innerV : ℕ → Option (Edge G),
    StrandSlots P r seedP (corner p) outerP ∧ StrandSlots P r seedT (corner t) outerT ∧
    ∃ q s, c q ≠ c s ∧ c q ≠ c r ∧ c s ≠ c r ∧
      SharedArmTerminal P r innerU q w ∧ SharedArmTerminal P r innerV s w ∧
      ∀ e ∈ es, MiddleWithdrawalTrace P r u v w p t outerP outerT innerU innerV e ∧
        MiddleAllTraceSeeded P r u v w seedP seedT p t e

/-- The actual simple middle walk keeps its old height and saddle
guards, together with the provenance of each selected edge. -/
theorem recorded_mid_walk_seeded {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) (ir : i ≠ c r) (jr : j ≠ c r)
    {u v w : Fin n} {p t seedP seedT : Face G} (pi : c p = i) (tj : c t = j)
    (b : MixedExit P r u p w) (d : MixedExit P r v t w)
    (pSeed : MixedPortSeed P r u p w seedP) (tSeed : MixedPortSeed P r v t w seedT) :
    ∃ vs es, RelayWalk P r c i j p t vs es ∧ vs.Nodup ∧
      (∀ g ∈ vs, 6*min (level P r u) (level P r v) ≤ height P r (corner g)) ∧
      (∀ e ∈ es, selected P r e → min (level P r u) (level P r v) ≤
        max (level P r (src G e)) (level P r (dst G e))) ∧
      (min (level P r u) (level P r v) < level P r w → (∀ x, CenterPeak P r x → x = w) →
        ∀ e ∈ es, RelayGateAbove P r (min (level P r u) (level P r v))
          (fun e => selected P r e ∧ (atVertex u e ∨ atVertex v e)) e) ∧
      MiddleRoute P r u v w p t es ∧ MiddleCaps P r c u v w seedP seedT p t es := by
  let k := min (level P r u) (level P r v)
  let guard := k < level P r w ∧ ∀ x, CenterPeak P r x → x = w
  let allowed (e : Edge G) := selected P r e ∧ (atVertex u e ∨ atVertex v e)
  obtain ⟨q,outerP,innerU,qj,fromB,first,pPlan,innerA,terminalA⟩ := mixed_port_recorded_seeded P r proper ij ir jr pi b.fractional pSeed k (min_le_left ..)
    (guard := guard) (allowed := allowed) id (fun _ atU old => ⟨old,.inl atU⟩)
  obtain ⟨s,outerT,innerV,si,fromC,last,tPlan,innerB,terminalB⟩ := mixed_port_recorded_seeded P r proper ij.symm jr ir tj d.fractional tSeed k (min_le_right ..)
    (guard := guard) (allowed := allowed) id (fun _ atV old => ⟨old,.inr atV⟩)
  have bridge := recorded_peak_bridge_all P r proper ij qj si first last (fromB.last P r) (fromC.last P r)
    (allowed := allowed) (fun h : guard => h.1)
  let trace (e : Edge G) := MiddleWithdrawalTraceWith P r u v w p t outerP outerT innerU innerV
    (SharedBridgePorts P r q s w) e ∧
    MiddleAllTraceSeeded P r u v w seedP seedT p t e
  have a := fromB.mono_trace P r (trace' := trace) (fun e tag => by
    refine ⟨?_,?_⟩
    · intro old
      rcases tag.1 old with h|h|h
      · exact .inl h
      · exact .inr (.inr (.inl ⟨h.1,.inl h.2⟩))
      · exact .inr (.inr (.inr (.inl h)))
    · rcases tag.2 with port|pSide|wSide
      · exact .inl (.inl port)
      · exact .inr (.inl pSide)
      · exact .inr (.inr (.inr (.inl wSide))))
  have z := fromC.mono_trace P r (trace' := trace) (fun e tag => by
    refine ⟨?_,?_⟩
    · intro old
      rcases tag.1 old with h|h|h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl ⟨h.1,.inr h.2⟩))
      · exact .inr (.inr (.inr (.inr (.inl h))))
    · rcases tag.2 with port|tSide|wSide
      · exact .inl (.inr port)
      · exact .inr (.inr (.inl tSide))
      · exact .inr (.inr (.inr (.inl wSide))))
  have mid := bridge.mono_trace P r (trace' := trace) (fun e tag =>
    ⟨fun _ => .inr (.inr (.inr (.inr (.inr tag)))),.inr (.inr (.inr (.inr ⟨tag.1,tag.2.2⟩)))⟩)
  have all := a.trans P r (mid.trans P r (z.reverse P r))
  obtain ⟨vs,es,walk,nd,edges⟩ := all.2.simple_walk P r
  refine ⟨vs,es,walk,nd,recorded_walk_faces P r walk all.1 (fun e mem => (edges e mem).1),
    ?_,fun high unique e he => (edges e he).2.1 ⟨high,unique⟩,?_,?_⟩
  · intro e he old
    have lhs : left G e ∈ sides e := by simp [sides]
    have h := (edges e he).1 _ lhs
    rw [selected_at_height P r old lhs] at h
    change k ≤ oldEdgeLayer P r e
    change 6*k ≤ 6*oldEdgeLayer P r e at h
    omega
  · refine ⟨⟨outerP,outerT,innerU,innerV,⟨_,pPlan⟩,⟨_,tPlan⟩,innerA,innerB,q,s,terminalA,terminalB,?_⟩⟩
    intro e he
    exact ⟨(edges e he).2.2.1,((edges e he).2.2.2).forget P r⟩
  · refine ⟨⟨outerP,outerT,innerU,innerV,pPlan,tPlan,q,s,?_,?_,?_,terminalA,terminalB,?_⟩⟩
    · simpa [qj,si] using ij.symm
    · simpa [qj] using jr
    · simpa [si] using ir
    · intro e he
      exact ⟨(edges e he).2.2.1.mono P r (fun tag => tag.1.1),(edges e he).2.2.2⟩

theorem recorded_mid_walk_all {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) (ir : i ≠ c r) (jr : j ≠ c r)
    {u v w : Fin n} {p t : Face G} (pi : c p = i) (tj : c t = j)
    (b : MixedExit P r u p w) (d : MixedExit P r v t w) :
    ∃ vs es, RelayWalk P r c i j p t vs es ∧ vs.Nodup ∧
      (∀ g ∈ vs, 6*min (level P r u) (level P r v) ≤ height P r (corner g)) ∧
      (∀ e ∈ es, selected P r e → min (level P r u) (level P r v) ≤
        max (level P r (src G e)) (level P r (dst G e))) ∧
      (min (level P r u) (level P r v) < level P r w → (∀ x, CenterPeak P r x → x = w) →
        ∀ e ∈ es, RelayGateAbove P r (min (level P r u) (level P r v))
          (fun e => selected P r e ∧ (atVertex u e ∨ atVertex v e)) e) ∧
      MiddleRoute P r u v w p t es := by
  obtain ⟨_,seedP⟩ := b.port.outer_seed P r
  obtain ⟨_,seedT⟩ := d.port.outer_seed P r
  obtain ⟨vs,es,walk,nd,high,bands,gate,route,_⟩ :=
    recorded_mid_walk_seeded P r proper ij ir jr pi tj b d seedP seedT
  exact ⟨vs,es,walk,nd,high,bands,gate,route⟩

theorem recorded_mid_walk {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) (ir : i ≠ c r) (jr : j ≠ c r)
    {u v w : Fin n} {p t : Face G} (pi : c p = i) (tj : c t = j)
    (b : MixedExit P r u p w) (d : MixedExit P r v t w) :
    ∃ vs es, RelayWalk P r c i j p t vs es ∧ vs.Nodup ∧
      (∀ g ∈ vs, 6*min (level P r u) (level P r v) ≤ height P r (corner g)) ∧
      (∀ e ∈ es, selected P r e → min (level P r u) (level P r v) ≤
        max (level P r (src G e)) (level P r (dst G e))) ∧
      (min (level P r u) (level P r v) < level P r w → (∀ x, CenterPeak P r x → x = w) →
        ∀ e ∈ es, RelayGateAbove P r (min (level P r u) (level P r v))
          (fun e => selected P r e ∧ (atVertex u e ∨ atVertex v e)) e) ∧
      (∃ outerP outerT innerU innerV : ℕ → Option (Edge G),
        ∀ e ∈ es, MiddleWithdrawalTrace P r u v w p t outerP outerT innerU innerV e) := by
  obtain ⟨vs,es,w,nd,high,low,guard,route⟩ :=
    recorded_mid_walk_all P r proper ij ir jr pi tj b d
  obtain ⟨outerP,outerT,innerU,innerV,_,_,_,_,trace⟩ := route.withdrawals P r
  exact ⟨vs,es,w,nd,high,low,guard,outerP,outerT,innerU,innerV,fun e on => (trace e on).1⟩

#print axioms mixed_port_recorded_seeded
#print axioms mixed_port_recorded_detailed
#print axioms mixed_port_recorded_all
#print axioms mixed_port_recorded
#print axioms recorded_mid_walk

end HeZhang.FacialMap.Sphere.Branch222
