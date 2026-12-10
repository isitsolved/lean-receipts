import HeZhangSphere.RelayNight222MiddleSeeds

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Branch600 Branch330
open private strand_not_high_white two_thirds_higher from HeZhangSphere.Branch222FractionalCutTrace
open private recorded_peak_bridge_all recorded_walk_faces both_sides_bounded from HeZhangSphere.Takeover222CompleteMiddlePorts

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Retain the original floor and the strict component of the
saddle-to-peak side before merging the two paths. -/
def RelayNight222SideLayers (v w : Fin n) (p : Face G) (e : Edge G) : Prop :=
  (∀ g ∈ sides e, 6*level P r v ≤ height P r (corner g)) ∧
  (level P r v < level P r w → (∀ x, CenterPeak P r x → x = w) →
    RelayGateAbove P r (level P r v) (fun e => selected P r e ∧ atVertex v e) e) ∧
  ∀ H, H+2 < 6*level P r v → ∀ g ∈ sides e,
    Via (fun z => H < height P r z) (corner g) (corner p)

private theorem recorded_step_above {j H : ℕ} (clear : H+2 < 6*j)
    {a b : Face G} {e : Edge G} (side : sides e = {a,b})
    (heights : ∀ g ∈ sides e, 6*j ≤ height P r (corner g)) :
    Via (fun z => H < height P r z) (corner a) (corner b) := by
  have aOn : a ∈ sides e := by simp [side]
  have bOn : b ∈ sides e := by simp [side]
  have ah := heights a aOn
  have bh := heights b bOn
  obtain ⟨x,wa,wb,white⟩ : ∃ x, x ∈ a.val ∧ x ∈ b.val ∧ P.part x = true := by
    obtain ⟨la,ra⟩ := side_contains aOn
    obtain ⟨lb,rb⟩ := side_contains bOn
    have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
    cases color : P.part (src G e)
    · exact ⟨_,ra,rb,by simp [P.cross _ _ adj,color]⟩
    · exact ⟨_,la,lb,color⟩
  have radius := height_of_radius P r wa
  simp [phase,white] at radius
  have mh : H < height P r (center x) := by omega
  have alo : H < height P r (corner a) := by omega
  exact ⟨alo,(Relation.ReflTransGen.single ⟨Spoke.out wa,alo,mh⟩).tail
    ⟨Spoke.back wb,mh,by omega⟩⟩

private theorem recorded_side_retains_floor
    {k : ℕ} {v w : Fin n} (low : k ≤ level P r v)
    {allowed trace : Edge G → Prop} {c : Face G → ZMod 3} {i j : ZMod 3} {x y : Face G}
    (path : RecordedRelayPath P r (level P r v)
      (level P r v < level P r w ∧ ∀ x, CenterPeak P r x → x = w)
      (fun e => selected P r e ∧ atVertex v e) trace c i j x y)
    (allow : ∀ e, selected P r e ∧ atVertex v e → allowed e) :
    RecordedRelayPath P r k (k < level P r w ∧ ∀ x, CenterPeak P r x → x = w) allowed
      (fun e => trace e ∧ RelayNight222SideLayers P r v w x e) c i j x y := by
  obtain ⟨start,walk⟩ := path
  refine ⟨(Nat.mul_le_mul_left 6 low).trans start,?_⟩
  suffices TracedRelayPath P r
      (RecordedRelayEdge P r k (k < level P r w ∧ ∀ x, CenterPeak P r x → x = w)
        allowed (fun e => trace e ∧ RelayNight222SideLayers P r v w x e)) c i j x y ∧
      ∀ H, H+2 < 6*level P r v → Via (fun z => H < height P r z) (corner x) (corner y) by
    exact this.1
  induction walk with
  | refl => exact ⟨.refl,fun H clear => ⟨by omega,.refl⟩⟩
  | @tail a b _ step ih =>
    obtain ⟨e,ends,tag,high,gate,mem⟩ := step
    have link (H : ℕ) (clear : H+2 < 6*level P r v) :
        Via (fun z => H < height P r z) (corner x) (corner b) := by
      have pre := ih.2 H clear
      exact ⟨pre.1,pre.2.trans (recorded_step_above P r clear ends high).2⟩
    refine ⟨ih.1.tail ⟨e,ends,tag,fun g on => (Nat.mul_le_mul_left 6 low).trans (high g on),?_,
      mem,high,(fun hi unique => gate ⟨hi,unique⟩),?_⟩,link⟩
    · intro enabled
      rcases low.eq_or_lt with same | lower
      · rcases gate ⟨same ▸ enabled.1,enabled.2⟩ with centered | higher
        · exact .inl (allow e centered)
        · exact .inr (same.symm ▸ higher)
      · exact .inr ⟨a,by simp [ends],(Nat.mul_lt_mul_of_pos_left lower (by decide)).trans_le (high a (by simp [ends]))⟩
    · intro H clear g on
      rw [ends,Finset.mem_insert,Finset.mem_singleton] at on
      rcases on with rfl|rfl
      · exact via_symm (ih.2 H clear)
      · exact via_symm (link H clear)

/-- A white-peak bridge withdrawal uses the black vertex of its
actual terminal port, outside the rim of the white peak. -/
def RelayNight222WhiteBridge (w : Fin n) (e : Edge G) : Prop :=
  P.part w = true → selected P r e →
    ∃ x, P.part x = false ∧ w ∈ G.neighbors x ∧ atVertex x e ∧
      ∃ g ∈ sides e, x ∈ g.val ∧ w ∉ g.val

private theorem white_bridge_port_contact
    {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) {q : Face G} (qj : c q = j)
    {w : Fin n} (port : PeakPort P r c i q w)
    {e : Edge G} (white : P.part w = true) (qOn : q ∈ sides e)
    (peakSide : SharedBridgeTrace w e)
    (colors : ∀ g ∈ sides e, c g = i ∨ c g = j) :
    ∃ x, P.part x = false ∧ w ∈ G.neighbors x ∧ atVertex x e ∧
      ∃ g ∈ sides e, x ∈ g.val ∧ w ∉ g.val := by
  cases port with
  | black wedge _ => simp [wedge.black] at white
  | @white x black xw xq off _ _ =>
    obtain ⟨h,hOn,wh⟩ := peakSide
    have qh : q ≠ h := fun eq => off (eq.symm ▸ wh)
    have sep : c q ≠ c h := fun eq => qh (around_distinct G c proper
      (side_contains qOn).1 (side_contains hOn).1 eq)
    have hi : c h = i := (colors h hOn).resolve_right (fun h => sep (qj.trans h.symm))
    obtain ⟨a,b,ab,xa,wa,xb,wb⟩ := edge_faces xw
    have ac : c a ≠ c q := fun eq => off ((around_distinct G c proper xa xq eq) ▸ wa)
    have bc : c b ≠ c q := fun eq => off ((around_distinct G c proper xb xq eq) ▸ wb)
    have ab' : c a ≠ c b := fun eq => ab (around_distinct G c proper xa xb eq)
    have colors3 : ∀ a b i j : ZMod 3, i ≠ j → a ≠ j → b ≠ j → a ≠ b → a = i ∨ b = i := by decide
    have xh : x ∈ h.val := by
      rcases colors3 _ _ _ _ ij (qj ▸ ac) (qj ▸ bc) ab' with ai|bi
      · exact (around_distinct G c proper wa wh (ai.trans hi.symm)) ▸ xa
      · exact (around_distinct G c proper wb wh (bi.trans hi.symm)) ▸ xb
    obtain ⟨f,atF,fs⟩ := incident_dual_edge xq xh qh
    have sides' : sides e = {q,h} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro g hg
        simp only [Finset.mem_insert,Finset.mem_singleton] at hg
        exact hg.elim (fun eq => eq.symm ▸ qOn) (fun eq => eq.symm ▸ hOn)
      · exact (Finset.card_insert_le _ _).trans (by simp [qh])
    exact ⟨x,black,xw,(sides_injective (fs.trans sides'.symm)) ▸ atF,q,qOn,xq,off⟩

private theorem bridge_white_contact
    {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) {q s : Face G} (qj : c q = j) (si : c s = i)
    {w : Fin n} (first : PeakPort P r c i q w) (last : PeakPort P r c j s w)
    {e : Edge G} (tag : SharedBridgePorts P r q s w e)
    (colors : ∀ g ∈ sides e, c g = i ∨ c g = j) : RelayNight222WhiteBridge P r w e := by
  intro white old
  rcases tag.2.1 old with ⟨black,_⟩ | ⟨_,qOn|sOn⟩
  · simp [black] at white
  · exact white_bridge_port_contact P r proper ij qj first white qOn tag.1.1 colors
  · exact white_bridge_port_contact P r proper ij.symm si last white sOn tag.1.1
      (fun g on => (colors g on).symm)

/-- The actual middle walk records the contributing side of each old
withdrawal, together with its original integer floor and the slot of
its retained strand move. -/
def RelayNight222MiddleWithdrawalsWith (u v w : Fin n) (p t : Face G)
    (outerP outerT innerU innerV : ℕ → Option (Edge G)) (bridge : Edge G → Prop) (e : Edge G) : Prop :=
  selected P r e →
    ((StrandTraceEdge P r 0 (corner p) e ∧ WithdrawalAtLayer P r outerP e) ∧ RelayNight222SideLayers P r u w p e) ∨
    ((StrandTraceEdge P r 0 (corner t) e ∧ WithdrawalAtLayer P r outerT e) ∧ RelayNight222SideLayers P r v w t e) ∨
    ((StrandTraceEdge P r 0 (center w) e ∧ WithdrawalAtLayer P r innerU e) ∧ RelayNight222SideLayers P r u w p e) ∨
    ((StrandTraceEdge P r 0 (center w) e ∧ WithdrawalAtLayer P r innerV e) ∧ RelayNight222SideLayers P r v w t e) ∨
    (atVertex u e ∧ P.part u = false) ∨ (atVertex v e ∧ P.part v = false) ∨ bridge e

theorem SaddleSidePort.middle_side_bound {v w : Fin n} {e : Edge G}
    (localPort : SaddleSidePort P r v w e) : ∀ g ∈ sides e,
      height P r (corner g) ≤ 6*(level P r v+1) := by
  cases localPort with
  | third side _ _ _ _ _ _ _ base tip _ =>
    exact both_sides_bounded P r side (tip.elim (fun h => by omega) (fun h => by omega)) (by omega)
  | twoThirds side _ _ _ _ _ _ _ a b =>
    exact both_sides_bounded P r side a.le b.le
  | selectedAtBase _ _ _ base => exact fun g ge => by have := base g ge; omega

/-- For an added edge, retain its own side entrance bounds or the
shared peak bridge. -/
def RelayNight222MiddleAdditions (u v w : Fin n) (p t : Face G) (e : Edge G) : Prop :=
  (RelayNight222SideLayers P r u w p e ∧
    (SaddleSidePort P r u w e ∨
      StrandTraceEdge P r 0 (corner p) e ∨ StrandTraceEdge P r 0 (center w) e)) ∨
  (RelayNight222SideLayers P r v w t e ∧
    (SaddleSidePort P r v w e ∨
      StrandTraceEdge P r 0 (corner t) e ∨ StrandTraceEdge P r 0 (center w) e)) ∨
  SharedBridgeAllTrace P r w e

def RelayNight222MiddleTraceWith (u v w : Fin n) (p t : Face G)
    (outerP outerT innerU innerV : ℕ → Option (Edge G)) (bridge : Edge G → Prop) (e : Edge G) : Prop :=
  RelayNight222MiddleWithdrawalsWith P r u v w p t outerP outerT innerU innerV bridge e ∧
  RelayNight222MiddleAdditions P r u v w p t e

abbrev RelayNight222MiddleTrace (u v w : Fin n) (p t : Face G)
    (outerP outerT innerU innerV : ℕ → Option (Edge G)) :=
  RelayNight222MiddleTraceWith P r u v w p t outerP outerT innerU innerV (fun e => SharedBridgeTrace w e ∧ RelayNight222WhiteBridge P r w e ∧
    (P.part w = false → selected P r e → atVertex w e))

theorem RelayNight222MiddleTraceWith.withdrawals {u v w : Fin n} {p t : Face G}
    {outerP outerT innerU innerV : ℕ → Option (Edge G)} {bridge : Edge G → Prop} {e : Edge G}
    (record : RelayNight222MiddleTraceWith P r u v w p t outerP outerT innerU innerV bridge e) :
    MiddleWithdrawalTraceWith P r u v w p t outerP outerT innerU innerV bridge e := by
  intro old
  rcases record.1 old with hp|ht|hu|hv|cu|cv|atBridge
  · exact .inl hp.1
  · exact .inr (.inl ht.1)
  · exact .inr (.inr (.inl ⟨hu.1.1,.inl hu.1.2⟩))
  · exact .inr (.inr (.inl ⟨hv.1.1,.inr hv.1.2⟩))
  · exact .inr (.inr (.inr (.inl cu)))
  · exact .inr (.inr (.inr (.inr (.inl cv))))
  · exact .inr (.inr (.inr (.inr (.inr atBridge))))

private theorem RelayNight222MiddleTraceWith.allEdges {u v w : Fin n} {p t : Face G}
    {outerP outerT innerU innerV : ℕ → Option (Edge G)} {bridge : Edge G → Prop} {e : Edge G}
    (record : RelayNight222MiddleTraceWith P r u v w p t outerP outerT innerU innerV bridge e) :
    MiddleAllTrace P r u v w p t e := by
  rcases record.2 with ⟨_,bounded|strand|shared⟩ | ⟨_,bounded|strand|shared⟩ |bridge
  · exact .inl (fun g side => (bounded.middle_side_bound P r g side).trans (by have := le_max_left (level P r u) (level P r v); omega))
  · exact .inr (.inl strand)
  · exact .inr (.inr (.inr (.inl shared)))
  · exact .inl (fun g side => (bounded.middle_side_bound P r g side).trans (by have := le_max_right (level P r u) (level P r v); omega))
  · exact .inr (.inr (.inl strand))
  · exact .inr (.inr (.inr (.inl shared)))
  · exact .inr (.inr (.inr (.inr bridge)))

private theorem RelayNight222MiddleTraceWith.forgetPorts {u v w : Fin n} {p t q s : Face G}
    {outerP outerT innerU innerV : ℕ → Option (Edge G)} {e : Edge G}
    (record : RelayNight222MiddleTraceWith P r u v w p t outerP outerT innerU innerV
      (fun e => SharedBridgePorts P r q s w e ∧ RelayNight222WhiteBridge P r w e) e) :
    RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e := by
  refine ⟨fun old => ?_,record.2⟩
  rcases record.1 old with hp|ht|hu|hv|cu|cv|bridge
  · exact .inl hp
  · exact .inr (.inl ht)
  · exact .inr (.inr (.inl hu))
  · exact .inr (.inr (.inr (.inl hv)))
  · exact .inr (.inr (.inr (.inr (.inl cu))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl cv)))))
  · refine .inr (.inr (.inr (.inr (.inr (.inr ⟨bridge.1.1.1,bridge.2,?_⟩)))))
    intro black old
    rcases bridge.1.2.1 old with hit|white
    · exact hit.2
    · simp [black] at white

/-- The recorded exterior strand starts at the actual outer corner
of the same mixed saddle port. -/
def RelayNight222OuterStart (v w : Fin n) (p : Face G) (slot : ℕ → Option (Edge G)) : Prop :=
  ∃ q, MixedPortSeed P r v p w q ∧ StrandSlots P r q (corner p) slot

theorem RelayNight222OuterStart.plan {v w : Fin n} {p : Face G} {slot : ℕ → Option (Edge G)}
    (start : RelayNight222OuterStart P r v w p slot) :
    ∃ q, StrandSlots P r q (corner p) slot := by
  obtain ⟨q,_,plan⟩ := start
  exact ⟨q,plan⟩

theorem StrandSlots.recorded_layer_ge_start
    {g : Face G} {dest : Site G} {slot : ℕ → Option (Edge G)}
    (plan : StrandSlots P r g dest slot) {j : ℕ} {e : Edge G} (hit : slot j = some e) :
    height P r (corner g)/6 ≤ j := by
  induction plan with
  | peak | blackEnd | whiteEnd => simp at hit
  | @extend g h b x dest slot d mv old atB atG rest ih =>
    have rise := mv.rise
    by_cases atStart : j = height P r (corner g)/6
    · omega
    · have nextHit : slot j = some e := by simpa [atStart] using hit
      have := ih nextHit
      omega

theorem MixedPortSeed.seed_height
    {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {v w : Fin n} {p g : Face G} (notRoot : c p ≠ c r) (none : saddles P r = ∅)
    (seed : MixedPortSeed P r v p w g) : height P r (corner g) = 6*(level P r v+1) := by
  cases seed with
  | @third v w p g L a b d ab ad bd h xi xout path shared =>
    have white : P.part (L.nbr b) = true := by simp [P.cross _ _ (L.adjacent b),h.black]
    have cg := (path.endpoint P r c proper).1
    have niv := strand_not_high_white P r path (cg ▸ notRoot) none xi white
    have xh := (third_side_high P r h ((L.touches a b).mpr ab)).2
    have vh := (third_base_levels P r L a h).1
    have diam := height_of_radius P r xi
    have remA := height_mod P r (corner (L.face a))
    have remG := height_mod P r (corner g)
    simp [phase,white] at diam remA remG
    omega
  | @twoThirds b v w q t g h p two _ bg vg _ _ route downstream =>
    have first := (two_thirds_higher P r two bg vg).1
    obtain ⟨_,j,_,qh,vh⟩ := two_thirds_trace P r two
    unfold level
    omega

/-- The first recorded old withdrawal on either exterior strand is
above its own saddle floor. -/
theorem RelayNight222OuterStart.slot_strictly_above_floor
    {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {v w : Fin n} {p : Face G} (notRoot : c p ≠ c r) (none : saddles P r = ∅)
    {slot : ℕ → Option (Edge G)} (start : RelayNight222OuterStart P r v w p slot)
    {j : ℕ} {e : Edge G} (hit : slot j = some e) : level P r v < j := by
  obtain ⟨g,seed,plan⟩ := start
  have h := seed.seed_height P r proper notRoot none
  have bound := plan.recorded_layer_ge_start P r hit
  omega

def RelayNight222SharedStarts (c : Face G → ZMod 3) (i j : ZMod 3)
    (u v w : Fin n) (innerU innerV : ℕ → Option (Edge G)) : Prop :=
  ∃ q t : Face G, c q = j ∧ c t = i ∧ RelayNight222InnerStart P r u w innerU q ∧
    RelayNight222InnerStart P r v w innerV t

/-- Low middle edges are actual saddle ports. The other edges
carry their original strand above that port or the common bridge. -/
def RelayNight222MiddleBand (u v w : Fin n) (p t : Face G) (e : Edge G) : Prop :=
  RelayNight222SideBand P r u w p e ∨ RelayNight222SideBand P r v w t e ∨ SharedBridgeAllTrace P r w e

theorem recorded_mid_walk_with_inner_seeds {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) (ir : i ≠ c r) (jr : j ≠ c r)
    {u v w : Fin n} {p t seedP seedT : Face G} (pi : c p = i) (tj : c t = j)
    (b : MixedExit P r u p w) (d : MixedExit P r v t w) (none : saddles P r = ∅)
    (seededP : MixedPortSeed P r u p w seedP) (seededT : MixedPortSeed P r v t w seedT) :
    ∃ vs es, RelayWalk P r c i j p t vs es ∧ vs.Nodup ∧
      (∀ g ∈ vs, 6*min (level P r u) (level P r v) ≤ height P r (corner g)) ∧
      (∀ e ∈ es, selected P r e → min (level P r u) (level P r v) ≤ oldEdgeLayer P r e) ∧
      (min (level P r u) (level P r v) < level P r w → (∀ x, CenterPeak P r x → x = w) →
        ∀ e ∈ es, RelayGateAbove P r (min (level P r u) (level P r v))
          (fun e => selected P r e ∧ (atVertex u e ∨ atVertex v e)) e) ∧
      MiddleRoute P r u v w p t es ∧ MiddleCaps P r c u v w seedP seedT p t es ∧
      (∀ e ∈ es, RelayNight222MiddleBand P r u v w p t e) ∧
      (∃ outerP outerT innerU innerV : ℕ → Option (Edge G),
        (∀ e ∈ es, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e) ∧
        RelayNight222OuterStart P r u w p outerP ∧ RelayNight222OuterStart P r v w t outerT ∧
        RelayNight222SharedStarts P r c i j u v w innerU innerV ∧
        RelayNight222InnerSeed P r u w innerU ∧ RelayNight222InnerSeed P r v w innerV) := by
  let k := min (level P r u) (level P r v)
  let guard := k < level P r w ∧ ∀ x, CenterPeak P r x → x = w
  let allowed (e : Edge G) := selected P r e ∧ (atVertex u e ∨ atVertex v e)
  obtain ⟨q,outerP,innerU,qj,fromB,first,planP,innerPlanU,lastU,startU,seedU⟩ :=
    mixed_port_recorded_with_inner_seed P r proper ij ir jr pi b.fractional seededP none
      (guard := level P r u < level P r w ∧ ∀ x, CenterPeak P r x → x = w)
      (allowed := fun e => selected P r e ∧ atVertex u e) id
      (fun _ atU old => ⟨old,atU⟩)
  obtain ⟨s,outerT,innerV,si,fromC,last,planT,innerPlanV,lastV,startV,seedV⟩ :=
    mixed_port_recorded_with_inner_seed P r proper ij.symm jr ir tj d.fractional seededT none
      (guard := level P r v < level P r w ∧ ∀ x, CenterPeak P r x → x = w)
      (allowed := fun e => selected P r e ∧ atVertex v e) id
      (fun _ atV old => ⟨old,atV⟩)
  have leftPath := recorded_side_retains_floor P r (min_le_left (level P r u) (level P r v)) fromB
    (allowed := allowed) (fun _ on => ⟨on.1,.inl on.2⟩)
  have rightPath := recorded_side_retains_floor P r (min_le_right (level P r u) (level P r v)) fromC
    (allowed := allowed) (fun _ on => ⟨on.1,.inr on.2⟩)
  have bridge := recorded_peak_bridge_all P r proper ij qj si first last (leftPath.last P r) (rightPath.last P r)
    (allowed := allowed) (fun h : guard => h.1)
  let trace (e : Edge G) := RelayNight222MiddleTraceWith P r u v w p t outerP outerT innerU innerV
    (fun e => SharedBridgePorts P r q s w e ∧ RelayNight222WhiteBridge P r w e) e ∧
    MiddleAllTraceSeeded P r u v w seedP seedT p t e ∧ RelayNight222MiddleBand P r u v w p t e
  have a := leftPath.mono_trace P r (trace' := trace) (fun e tag => by
    refine ⟨⟨?_,.inl ⟨tag.2,(tag.1.1.details P r).2⟩⟩,?_,.inl tag.1.2⟩
    · intro old
      rcases tag.1.1.1 old with ext|inner|saddle
      · exact .inl ⟨ext,tag.2⟩
      · exact .inr (.inr (.inl ⟨inner,tag.2⟩))
      · exact .inr (.inr (.inr (.inr (.inl saddle))))
    · rcases tag.1.1.2 with port|pSide|wSide
      · exact .inl (.inl port)
      · exact .inr (.inl pSide)
      · exact .inr (.inr (.inr (.inl wSide))))
  have z := rightPath.mono_trace P r (trace' := trace) (fun e tag => by
    refine ⟨⟨?_,.inr (.inl ⟨tag.2,(tag.1.1.details P r).2⟩)⟩,?_,.inr (.inl tag.1.2)⟩
    · intro old
      rcases tag.1.1.1 old with ext|inner|saddle
      · exact .inr (.inl ⟨ext,tag.2⟩)
      · exact .inr (.inr (.inr (.inl ⟨inner,tag.2⟩)))
      · exact .inr (.inr (.inr (.inr (.inr (.inl saddle)))))
    · rcases tag.1.1.2 with port|tSide|wSide
      · exact .inl (.inr port)
      · exact .inr (.inr (.inl tSide))
      · exact .inr (.inr (.inr (.inl wSide))))
  have mid : RecordedRelayPath P r k guard allowed trace c i j q s := by
    refine ⟨bridge.1,bridge.2.mono ?_⟩
    intro a b step
    obtain ⟨e,side,phase,high,gate,tag⟩ := step
    have faces (g : Face G) (on : g ∈ sides e) : c g = i ∨ c g = j := by
      rw [side,Finset.mem_insert,Finset.mem_singleton] at on
      rcases on with rfl|rfl <;> rcases phase with h|h
      · exact .inl h.1
      · exact .inr h.1
      · exact .inr h.2.1
      · exact .inl h.2.1
    have contact := bridge_white_contact P r proper ij qj si first last tag faces
    exact ⟨e,side,phase,high,gate,⟨fun _ => .inr (.inr (.inr (.inr (.inr (.inr ⟨tag,contact⟩))))),.inr (.inr tag.1)⟩,
      .inr (.inr (.inr (.inr ⟨tag.1,tag.2.2⟩))),.inr (.inr tag.1)⟩
  have all := a.trans P r (mid.trans P r (z.reverse P r))
  obtain ⟨vs,es,walk,nd,edges⟩ := all.2.simple_walk P r
  refine ⟨vs,es,walk,nd,recorded_walk_faces P r walk all.1 (fun e mem => (edges e mem).1),
    ?_,fun high unique e he => (edges e he).2.1 ⟨high,unique⟩,
    ⟨⟨outerP,outerT,innerU,innerV,⟨seedP,planP⟩,⟨seedT,planT⟩,innerPlanU,innerPlanV,q,s,lastU,lastV,
      fun e he => ⟨((edges e he).2.2.1.withdrawals P r).mono P r And.left,(edges e he).2.2.2.1.forget P r⟩⟩⟩,
    ⟨⟨outerP,outerT,innerU,innerV,planP,planT,q,s,
      (fun h => ij (si.symm.trans (h.symm.trans qj))),qj ▸ jr,si ▸ ir,lastU,lastV,
      fun e he => ⟨((edges e he).2.2.1.withdrawals P r).mono P r (fun b => b.1.1.1),(edges e he).2.2.2.1⟩⟩⟩,
    (fun e he => (edges e he).2.2.2.2),
    ⟨outerP,outerT,innerU,innerV,(fun e he => (edges e he).2.2.1.forgetPorts P r),⟨seedP,seededP,planP⟩,⟨seedT,seededT,planT⟩,⟨q,s,qj,si,startU,startV⟩,seedU,seedV⟩⟩
  intro e he old
  have lhs : left G e ∈ sides e := by simp [sides]
  have h := (edges e he).1 _ lhs
  rw [selected_at_height P r old lhs] at h
  change k ≤ oldEdgeLayer P r e
  change 6*k ≤ 6*oldEdgeLayer P r e at h
  omega

theorem recorded_mid_walk_with_side_layers {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) (ir : i ≠ c r) (jr : j ≠ c r)
    {u v w : Fin n} {p t seedP seedT : Face G} (pi : c p = i) (tj : c t = j)
    (b : MixedExit P r u p w) (d : MixedExit P r v t w) (none : saddles P r = ∅)
    (seededP : MixedPortSeed P r u p w seedP) (seededT : MixedPortSeed P r v t w seedT) :
    ∃ vs es, RelayWalk P r c i j p t vs es ∧ vs.Nodup ∧
      (∀ g ∈ vs, 6*min (level P r u) (level P r v) ≤ height P r (corner g)) ∧
      (∀ e ∈ es, selected P r e → min (level P r u) (level P r v) ≤ oldEdgeLayer P r e) ∧
      (min (level P r u) (level P r v) < level P r w → (∀ x, CenterPeak P r x → x = w) →
        ∀ e ∈ es, RelayGateAbove P r (min (level P r u) (level P r v))
          (fun e => selected P r e ∧ (atVertex u e ∨ atVertex v e)) e) ∧
      MiddleRoute P r u v w p t es ∧ MiddleCaps P r c u v w seedP seedT p t es ∧
      (∀ e ∈ es, RelayNight222MiddleBand P r u v w p t e) ∧
      (∃ outerP outerT innerU innerV : ℕ → Option (Edge G),
        (∀ e ∈ es, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e) ∧
        RelayNight222OuterStart P r u w p outerP ∧ RelayNight222OuterStart P r v w t outerT ∧
        RelayNight222SharedStarts P r c i j u v w innerU innerV) := by
  obtain ⟨vs,es,walk,nd,faces,above,gate,route,caps,bands,outP,outT,inU,inV,trace,startP,startT,starts,_,_⟩ :=
    recorded_mid_walk_with_inner_seeds P r proper ij ir jr pi tj b d none seededP seededT
  exact ⟨vs,es,walk,nd,faces,above,gate,route,caps,bands,outP,outT,inU,inV,trace,startP,startT,starts⟩

private theorem strand_added_height_differs {L : ℕ} {dest : Site G} {e : Edge G}
    (strand : StrandTraceEdge P r L dest e) (new : ¬selected P r e) :
    height P r (corner (left G e)) ≠ height P r (corner (right G e)) := by
  obtain ⟨q,p,b,w,move,_,_,trace⟩ := strand
  obtain ⟨_,atW,pSide⟩ := trace.2.resolve_left (fun h => new h.1)
  obtain ⟨c,proper⟩ := face_three_color G
  have unequal : left G e ≠ right G e := fun eq => proper e (congrArg c eq)
  have absent : b ∉ p.val := ((move.tips P r p).2.mpr rfl).2
  have other {g : Face G} (on : g ∈ sides e) (gn : g ≠ p) :
      height P r (corner g) = height P r (corner q) := by
    have bw := G.symmetric _ _ move.across
    exact wedge_corners P r move.start
      (other_corners_shared bw move.target absent (endpoints_on_face atW on) gn)
  have rise := move.rise
  rcases Finset.mem_insert.mp pSide with rfl | rest
  · have h := other (show right G e ∈ sides e by simp [sides]) unequal.symm
    omega
  · obtain rfl := Finset.mem_singleton.mp rest
    have h := other (show left G e ∈ sides e by simp [sides]) unequal
    omega

private theorem third_white_with_flat_outer_corner_is_peak
    {v x : Fin n} {d a : Face G} (third : Third P r d v)
    (adj : x ∈ G.neighbors v) (white : P.part x = true)
    (same : level P r x = level P r v)
    (xh : x ∈ a.val) (outside : v ∉ a.val)
    (base : height P r (corner d) = 6*level P r v)
    (flat : height P r (corner a) = 6*level P r v) : CenterPeak P r x := by
  obtain ⟨b,c,bc,bv,bx,cv,cx⟩ := edge_faces adj
  have ba : b ≠ a := fun eq => outside (eq ▸ bv)
  have ca : c ≠ a := fun eq => outside (eq ▸ cv)
  have heights (g : Face G) (xg : x ∈ g.val) : height P r (corner g) = 6*level P r v := by
    rcases triangle_faces bx cx xh bc ba ca xg with rfl|rfl|rfl
    · exact (third.flat _ bv).trans base
    · exact (third.flat _ cv).trans base
    · exact flat
  have modulus := height_mod P r (center x)
  simp [phase,white] at modulus
  have centerH : height P r (center x) = 6*level P r v+4 := by unfold level at same ⊢; omega
  refine ⟨fun g inc => by rw [heights g inc,centerH]; omega,?_⟩
  intro z xz
  obtain ⟨g,_,_,xg,zg,_,_⟩ := edge_faces xz
  have h := heights g xg
  have black : P.part z = false := by simp [P.cross _ _ xz,white]
  have radius := height_of_radius P r zg
  simp [phase,black] at radius
  omega

/-- Before or on the late saddle floor, any equal-height addition
above the early port window must be incident to the shared peak. -/
theorem RelayNight222MiddleTrace.equal_addition_at_late_floor_hits_peak_or_early_white
    {u v w : Fin n} {p t : Face G} {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    {e : Edge G}
    (trace : RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (latePort : MixedPort P r v t w) (unique : ∀ x, CenterPeak P r x → x = w) {j : ℕ}
    (early : level P r u+1 ≤ j) (late : j ≤ level P r v)
    (new : ¬selected P r e)
    (flat : ∀ g ∈ sides e, height P r (corner g) = 6*j) :
    atVertex w e ∨ (j = level P r u+1 ∧ atVertex u e ∧ P.part u = true) := by
  have atLeft : left G e ∈ sides e := by simp [sides]
  have atRight : right G e ∈ sides e := by simp [sides]
  have notStrand {m : Site G} (strand : StrandTraceEdge P r 0 m e) : False :=
    strand_added_height_differs P r strand new ((flat _ atLeft).trans (flat _ atRight).symm)
  rcases trace.2 with ⟨_,bounded|outer|inner⟩ | ⟨owner,port|outer|inner⟩ | bridge
  · cases bounded with
    | @third a b x side _ _ _ _ _ _ _ base _ _ =>
      have eq := flat b (by simp [side])
      omega
    | @twoThirds a b x side _ atU _ _ _ white _ ah _ =>
      have eq := flat a (by simp [side])
      exact .inr ⟨by omega,atU,white⟩
    | selectedAtBase _ _ old _ => exact (new old).elim
  · exact (notStrand outer).elim
  · exact (notStrand inner).elim
  · have lo := owner.1 _ atLeft
    have eq := flat _ atLeft
    have same : j = level P r v := by omega
    cases port with
    | @third a b x es _ on adj outside black white level' _ _ _ =>
      have th : ∃ d, Third P r d v := by
        cases latePort with
        | third _ _ _ _ third _ _ _ _ => exact ⟨_,third⟩
        | twoThirds h _ _ _ _ _ _ _ =>
          have wh : P.part v = true := by simp [P.cross _ _ h.across,h.fan.1]
          simp [black] at wh
      obtain ⟨d,third⟩ := th
      obtain ⟨L⟩ := link_exists (G := G) v
      obtain ⟨i,baseEq⟩ := L.corners d third.incident
      have dh := (third_base_levels P r L i (baseEq.symm ▸ third)).1
      have rem := height_mod P r (corner d)
      simp [phase] at rem
      rw [baseEq] at dh
      have base : height P r (corner d) = 6*level P r v := by omega
      have aOn : a ∈ sides e := by simp [es]
      have ax := endpoints_on_face on aOn
      have peak := third_white_with_flat_outer_corner_is_peak P r third adj white level' ax outside base
        (same ▸ flat a aOn)
      exact .inl (unique x peak ▸ on)
    | @twoThirds a b x es _ _ _ _ _ _ _ ah bh =>
      have h := flat a (by simp [es])
      omega
    | selectedAtBase _ _ old _ => exact (new old).elim
  · exact (notStrand outer).elim
  · exact (notStrand inner).elim
  · exact .inl (bridge.2 new)

theorem RelayNight222MiddleTrace.equal_addition_at_late_floor_hits_peak
    {u v w : Fin n} {p t : Face G} {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    {e : Edge G}
    (trace : RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (latePort : MixedPort P r v t w) (unique : ∀ x, CenterPeak P r x → x = w) {j : ℕ}
    (early : level P r u+1 < j) (late : j ≤ level P r v)
    (new : ¬selected P r e)
    (flat : ∀ g ∈ sides e, height P r (corner g) = 6*j) : atVertex w e := by
  exact (trace.equal_addition_at_late_floor_hits_peak_or_early_white P r latePort unique
    early.le late new flat).resolve_right (fun h => by omega)

#print axioms RelayNight222MiddleTrace.equal_addition_at_late_floor_hits_peak
#print axioms recorded_mid_walk_with_inner_seeds
#print axioms recorded_mid_walk_with_side_layers

end HeZhang.FacialMap.Sphere.Branch222
