import HeZhangSphere.Branch222RelayWalk
import HeZhangSphere.Branch330LayerDegree

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Original corner height interleaved by the outside color. On a source
relay the intervening opposite-color face occupies the other slot. -/
noncomputable def relayRank (c : Face G → ZMod 3) (outside : ZMod 3) (g : Face G) : ℕ :=
  2 * (height P r (corner g) / 6) + if c g = outside then 0 else 1

def AscendingRelayArc (c : Face G → ZMod 3) (i j : ZMod 3) (x y : Face G) : Prop :=
  RelayArc P r c i j x y ∧ relayRank P r c j y = relayRank P r c j x + 1

abbrev AscendingRelayPath (c : Face G → ZMod 3) (i j : ZMod 3) :=
  Relation.ReflTransGen (AscendingRelayArc P r c i j)

private theorem ascending_pair {c : Face G → ZMod 3} {i j : ZMod 3} {x y z : Face G}
    (ij : i ≠ j) (xi : c x = i) (yj : c y = j) (zi : c z = i)
    (hxy : height P r (corner y) = height P r (corner z))
    (up : height P r (corner z) = height P r (corner x) + 6)
    {e d : Edge G} (es : sides e = {x,y}) (ds : sides d = {y,z})
    (new : ¬selected P r e) (old : selected P r d) :
    AscendingRelayPath P r c i j x z := by
  have first : AscendingRelayArc P r c i j x y := by
    refine ⟨⟨e,es,.inl ⟨xi,yj,new⟩⟩,?_⟩
    simp [relayRank,xi,yj,ij]
    omega
  have last : AscendingRelayArc P r c i j y z := by
    refine ⟨⟨d,ds,.inr ⟨yj,zi,old⟩⟩,?_⟩
    simp [relayRank,yj,zi,ij,hxy]
  exact (Relation.ReflTransGen.single first).tail last

private theorem ascending_pair' {c : Face G → ZMod 3} {i j : ZMod 3} {x y z : Face G}
    (ij : i ≠ j) (xj : c x = j) (yi : c y = i) (zj : c z = j)
    (hxy : height P r (corner y) = height P r (corner x))
    (up : height P r (corner z) = height P r (corner x) + 6)
    {e d : Edge G} (es : sides e = {x,y}) (ds : sides d = {y,z})
    (old : selected P r e) (new : ¬selected P r d) :
    AscendingRelayPath P r c i j x z := by
  have first : AscendingRelayArc P r c i j x y := by
    refine ⟨⟨e,es,.inr ⟨xj,yi,old⟩⟩,?_⟩
    simp [relayRank,xj,yi,ij,hxy]
  have last : AscendingRelayArc P r c i j y z := by
    refine ⟨⟨d,ds,.inl ⟨yi,zj,new⟩⟩,?_⟩
    simp [relayRank,yi,zj,ij]
    omega
  exact (Relation.ReflTransGen.single first).tail last

private theorem arrival_ascending_data {q t : Face G} {b w : Fin n} (fan : Fan P r q b)
    (a : Arrival P r q b t w) {c : Face G → ZMod 3}
    (proper : ∀ e, c (left G e) ≠ c (right G e)) {i : ZMod 3} (ir : i ≠ c r) :
    ∃ (g : Face G) (e d : Edge G), c q = c r ∧ c g = i ∧ c t = c r ∧
      sides e = {q,g} ∧ sides d = {g,t} ∧ atVertex b e ∧ atVertex w d ∧
      ¬selected P r e ∧ selected P r d ∧ height P r (corner g) = height P r (corner t) := by
  have qr := fan_root_color P r c proper fan
  have tr := Branch411.arrival_color P r c proper fan a
  obtain ⟨g,bg,gi⟩ := at_color c proper b i
  have qg : q ≠ g := fun e => ir (gi.symm.trans ((congrArg c e).symm.trans qr))
  have tg : t ≠ g := fun e => ir (gi.symm.trans ((congrArg c e).symm.trans tr))
  obtain ⟨L⟩ := link_exists (G := G) b
  obtain ⟨k,wk⟩ := L.neighbors w a.across
  obtain ⟨j,gj⟩ := L.corners g bg
  obtain ⟨l,ql⟩ := L.corners q fan.2.1
  have lk : l = k := Classical.byContradiction (fun ne => a.leftOld
    (ql ▸ (wk ▸ (neighbor_on_corner L l k).mpr ne)))
  have jk : j ≠ k := fun e => qg (ql.symm.trans (congrArg L.face (lk.trans e.symm) |>.trans gj))
  have wg : w ∈ g.val := gj ▸ (wk ▸ (neighbor_on_corner L j k).mpr jk)
  obtain ⟨e,be,es⟩ := incident_dual_edge fan.2.1 bg qg
  obtain ⟨d,wd,ds⟩ := incident_dual_edge a.wedge.1 wg tg
  obtain ⟨x,bx,xe,test⟩ := edge_at P r be
  obtain ⟨y,wy,yd,test'⟩ := edge_at P r wd
  have xw : x ≠ w := fun eq => a.leftOld (endpoints_on_face (eq ▸ xe) (by simp [es]))
  have yb : y ≠ b := fun eq => a.leftNew (endpoints_on_face (eq ▸ yd) (by simp [ds]))
  obtain ⟨lb,lw,lo,hi⟩ := Branch411.arrival_levels P r fan a
  have gh := fan.2.2 g bg qg.symm
  have yh := hi y wy yb
  exact ⟨g,e,d,qr,gi,tr,es,by simpa [Finset.pair_comm] using ds,be,wd,
    fun h => test.mp h (lb.trans (lo x bx xw).symm),test'.mpr (by omega),gh.trans a.unitRise.symm⟩

private theorem arrival_ascending {q t : Face G} {b w : Fin n} (fan : Fan P r q b)
    (a : Arrival P r q b t w) {c : Face G → ZMod 3}
    (proper : ∀ e, c (left G e) ≠ c (right G e)) {i : ZMod 3} (ir : i ≠ c r) :
    AscendingRelayPath P r c (c r) i q t := by
  obtain ⟨g,e,d,qr,gi,tr,es,ds,_,_,new,old,rank⟩ := arrival_ascending_data P r fan a proper ir
  exact ascending_pair P r ir.symm qr gi tr rank a.unitRise es ds new old

private theorem descent_ascending {k : ℕ} {t : Face G} {f : Fin n → ℚ}
    (rep : Branch411.Repaired P r k t f) {c : Face G → ZMod 3}
    (proper : ∀ e, c (left G e) ≠ c (right G e)) {i : ZMod 3} (ir : i ≠ c r) :
    c t = c r ∧ AscendingRelayPath P r c (c r) i r t := by
  induction rep with
  | root => exact ⟨rfl,.refl⟩
  | extend _ fan arr ih =>
    exact ⟨Branch411.arrival_color P r c proper fan arr,ih.2.trans (arrival_ascending P r fan arr proper ir)⟩

private theorem inward_ascending {q p : Face G} {b w : Fin n} (a : Inward P r q p b w)
    {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) (tag : c q = j) :
    c p = j ∧ AscendingRelayPath P r c i j q p := by
  obtain ⟨g,bg,gi⟩ := at_color c proper b i
  have same := a.same_color P r c proper
  have pt := same.symm.trans tag
  have qg : q ≠ g := fun eq => ij (gi.symm.trans ((congrArg c eq).symm.trans tag))
  have pg : p ≠ g := fun eq => qg (around_distinct G c proper a.start.onFace bg
    (same.trans (congrArg c eq)))
  have wq := ((a.tips P r q).1.mpr rfl).2
  have bp := ((a.tips P r p).2.mpr rfl).2
  have wg : w ∈ g.val := Classical.byContradiction (fun no => qg (((a.tips P r g).1.mp ⟨bg,no⟩).symm))
  obtain ⟨d,bd,ds⟩ := incident_dual_edge a.start.onFace bg qg
  obtain ⟨e,we,es⟩ := incident_dual_edge a.target wg pg
  obtain ⟨x,adj,xd,test⟩ := edge_at P r bd
  obtain ⟨y,adj',ye,test'⟩ := edge_at P r we
  have xw : x ≠ w := fun eq => wq (endpoints_on_face (eq ▸ xd) (by simp [ds]))
  have yb : y ≠ b := fun eq => bp (endpoints_on_face (eq ▸ ye) (by simp [es]))
  have leg := a.blackLegs x adj xw
  exact ⟨pt,ascending_pair' P r ij tag gi pt (wedge_corners P r a.start bg) a.rise
    ds (by simpa [Finset.pair_comm] using es) (test.mpr (by omega))
    (fun h => test'.mp h (a.whiteLegs y adj' yb).symm)⟩

theorem strand_ascending {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) {q p : Face G} (tag : c q = j)
    (a : Strand P r q (corner p)) : AscendingRelayPath P r c i j q p := by
  generalize eq : corner p = dest at a
  induction a with
  | peak q => cases eq; exact .refl
  | blackEnd | whiteEnd => cases eq
  | extend mv _ ih =>
    obtain ⟨prop,path⟩ := inward_ascending P r mv proper ij tag
    exact path.trans (ih prop eq)

/-- Retain the complete integer trace up to the last fractional port. -/
theorem strand_ascending_front {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) {q : Face G} {dest : Site G} (tag : c q = j)
    (a : Strand P r q dest) :
    ∃ p, c p = j ∧ AscendingRelayPath P r c i j q p ∧ StrandFront P r p dest := by
  induction a with
  | peak _ => exact ⟨_,tag,.refl,rfl⟩
  | blackEnd wedge peak => exact ⟨_,tag,.refl,Or.inl ⟨wedge,peak⟩⟩
  | whiteEnd wedge adj peak => exact ⟨_,tag,.refl,Or.inr ⟨_,wedge,adj,peak⟩⟩
  | extend mv _ ih =>
    obtain ⟨prop,path⟩ := inward_ascending P r mv proper ij tag
    obtain ⟨p,cp,rest,last⟩ := ih prop
    exact ⟨p,cp,path.trans rest,last⟩

private theorem two_thirds_higher {q t g : Face G} {b v : Fin n} (h : TwoThirds P r q b v t)
    (bg : b ∈ g.val) (vg : v ∈ g.val) :
    height P r (corner g) = height P r (corner q)+6 ∧ ∃ e : Edge G, sides e = {q,g} ∧ ¬selected P r e := by
  have qg : q ≠ g := fun eq => h.outside (eq.symm ▸ vg)
  obtain ⟨e,be,es⟩ := incident_dual_edge h.fan.2.1 bg qg
  obtain ⟨x,bx,xe,test⟩ := edge_at P r be
  have xq := endpoints_on_face xe (show q ∈ sides e by simp [es])
  have bh := fan_black_high P r h.fan b h.fan.2.1 h.fan.1
  have xh := fan_neighbor_high P r h.fan xq bx
  have br := height_of_radius P r h.fan.2.1
  have xr := height_of_radius P r xq
  have qm := height_mod P r (corner q)
  have wh := P.cross _ _ bx
  simp [phase,h.fan.1,wh] at br xr qm
  exact ⟨h.fan.2.2 g bg qg.symm,⟨e,es,fun sel => test.mp sel (by unfold level; omega)⟩⟩

private theorem high_white_wedge_saddle {g : Face G} {x b : Fin n}
    (xg : x ∈ g.val) (white : P.part x = true)
    (high : height P r (corner g) < height P r (center x)) (wedge : HighWedge P r g b) :
    2 ≤ arity P r g := by
  have actual := List.mem_toFinset.mp g.property
  have black {v : Fin n} (t : Touch g.val x v) : P.part v = false := by
    simp [P.cross _ _ (touch_adj actual t),white]
  have vHigh {v : Fin n} (tv : Touch g.val x v) : v ∈ highs P r g false :=
    (high_mem P r).mpr ⟨(touch_ends tv).2,black tv,white_high_black_high P r
      (G.symmetric _ _ (touch_adj actual tv)) (black tv) high (touch_ends tv).2 xg⟩
  have separate {v : Fin n} (tv : Touch g.val x v) : v ≠ b := by
    rintro rfl
    exact Nat.lt_asymm high (wedge.low x tv.symm)
  obtain ⟨u,v,uv,tu,tv⟩ := two_neighbors actual xg
  have hi : 3 ≤ (highs P r g false).length := by
    have m : ∀ z ∈ [u,v,b], z ∈ highs P r g false := by
      simp [vHigh tu,vHigh tv,(high_mem P r).mpr ⟨wedge.onFace,wedge.black,wedge.high⟩]
    simpa using packing_length [u,v,b] _ (by simp [uv,separate tu,separate tv]) m
  obtain ⟨a,d,ad,ta,td⟩ := two_neighbors actual wedge.onFace
  have low {v : Fin n} (t : Touch g.val b v) : v ∈ lows P r g true := by
    simp [lows,below,(touch_ends t).2,P.cross _ _ (touch_adj actual t),wedge.black,wedge.low v t]
  have lo : 2 ≤ (lows P r g true).length := by
    have m : ∀ z ∈ [a,d], z ∈ lows P r g true := by simp [low ta,low td]
    simpa using packing_length [a,d] _ (by simp [ad]) m
  have bound := (caps P r g).2
  unfold arity
  omega

private theorem strand_not_high_white {c : Face G → ZMod 3}
    {g p : Face G} (a : Strand P r g (corner p)) (tag : c g ≠ c r)
    (none : saddles P r = ∅) {x : Fin n} (xg : x ∈ g.val) (white : P.part x = true) :
    ¬height P r (corner g) < height P r (center x) := by
  intro high
  generalize eq : corner p = dest at a
  cases a with
  | peak zero =>
    exact Nat.lt_asymm high (zero_arity_centers P r (fun h => tag (congrArg c h)) zero x xg)
  | blackEnd | whiteEnd => cases eq
  | extend mv _ =>
    have bad : g ∈ saddles P r :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,high_white_wedge_saddle P r xg white high mv.start⟩
    simp [none] at bad

private theorem third_suffix_ascending {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i : ZMod 3} (ir : i ≠ c r) {v : Fin n} {p g : Face G} (pi : c p = i)
    (none : saddles P r = ∅) (L : Link (G := G) v) {k a : Fin 3} (ka : k ≠ a)
    (h : Third P r (L.face k) v) (xi : L.nbr a ∈ g.val) (xout : v ∉ g.val)
    (ap : Strand P r g (corner p)) : AscendingRelayPath P r c (c r) i (L.face k) p := by
    have qc := third_base_color P r h c proper
    have gc := (ap.endpoint P r c proper).1.symm.trans pi
    obtain ⟨e,es,en⟩ := third_short_relay_port P r L ka ka.symm h xi xout
    have rise : height P r (corner g) = height P r (corner (L.face k)) + 6 := by
      have rad := height_of_radius P r xi
      have hi := (third_side_high P r h ((L.touches k a).mpr ka)).2
      have white : P.part (L.nbr a) = true := by simp [P.cross _ _ (L.adjacent a),h.black]
      have notHigh := strand_not_high_white P r ap (gc ▸ ir) none xi white
      simp [phase,white] at rad
      omega
    have join : AscendingRelayArc P r c (c r) i (L.face k) g := by
      refine ⟨⟨e,by simpa [Finset.pair_comm] using es,.inl ⟨qc,gc,en⟩⟩,?_⟩
      simp [relayRank,qc,gc,ir.symm]
      omega
    exact (Relation.ReflTransGen.single join).trans (strand_ascending P r proper ir.symm gc ap)

private theorem two_thirds_suffix_ascending {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i : ZMod 3} (ir : i ≠ c r) {b v : Fin n} {p q t g : Face G} (pi : c p = i)
    (h : TwoThirds P r q b v t) (bg : b ∈ g.val) (vg : v ∈ g.val)
    (ap : Strand P r g (corner p)) : AscendingRelayPath P r c (c r) i q p := by
    have qc := fan_root_color P r c proper h.fan
    have gc := (ap.endpoint P r c proper).1.symm.trans pi
    obtain ⟨rise,e,es,en⟩ := two_thirds_higher P r h bg vg
    have join : AscendingRelayArc P r c (c r) i q g := by
      refine ⟨⟨e,es,.inl ⟨qc,gc,en⟩⟩,?_⟩
      simp [relayRank,qc,gc,ir.symm]
      omega
    exact (Relation.ReflTransGen.single join).trans (strand_ascending P r proper ir.symm gc ap)

/-- Both residues have a source-to-outer-peak alternating path on which
the original corner height, interleaved by color, strictly increases at
every actual edge. No part of either source trace is erased. -/
theorem mixed_source_ascending {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i : ZMod 3} (ir : i ≠ c r) {v w : Fin n} {p : Face G}
    (pi : c p = i) (none : saddles P r = ∅) (m : MixedPort P r v p w) :
    AscendingRelayPath P r c (c r) i r p := by
  cases m with
  | @third v w p g L k a d ka kd ad h xi xout ap shared =>
    obtain ⟨k',f,rep⟩ := root_to_third P r h
    exact (descent_ascending P r rep proper ir).2.trans
      (third_suffix_ascending P r proper ir pi none L ka h xi xout ap)
  | @twoThirds b v w q t g d p h gd bg vg bd vd ap arm =>
    obtain ⟨k,f,rep⟩ := root_to_two_thirds P r h
    exact (descent_ascending P r rep proper ir).2.trans
      (two_thirds_suffix_ascending P r proper ir pi h bg vg ap)

/-- The actual vertices and edges of a source relay in order. The strict
ordering of the original corner slots rules out loop-erasure losses. -/
theorem ascending_walk {c : Face G → ZMod 3} {i j : ZMod 3} {x y : Face G}
    (a : AscendingRelayPath P r c i j x y) :
    ∃ vs es, RelayWalk P r c i j x y vs es ∧
      vs.Pairwise (fun u v => relayRank P r c j u < relayRank P r c j v) ∧
      vs.map (relayRank P r c j) = List.range' (relayRank P r c j x) (es.length + 1) ∧
      relayRank P r c j y = relayRank P r c j x + es.length := by
  induction a using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[_],[],.nil _,by simp,by simp,by simp⟩
  | @head u v first _ ih =>
    obtain ⟨vs,es,next,nd,span,last⟩ := ih
    obtain ⟨⟨e,sides',tag⟩,up⟩ := first
    have head : ∀ z ∈ vs, relayRank P r c j u < relayRank P r c j z := by
      intro z hz
      have mem : relayRank P r c j z ∈ vs.map (relayRank P r c j) := List.mem_map_of_mem hz
      rw [span,List.mem_range'] at mem
      omega
    exact ⟨u::vs,e::es,.cons sides' tag next,List.pairwise_cons.mpr ⟨head,nd⟩,
      by simp [span,List.range'_succ,up],by simp only [List.length_cons]; omega⟩

private theorem ascending_lists_bounds {c : Face G → ZMod 3} {i j : ZMod 3}
    {x y : Face G} {vs es} (walk : RelayWalk P r c i j x y vs es)
    (pair : vs.Pairwise (fun u v => relayRank P r c j u < relayRank P r c j v)) :
    ∀ e ∈ es, selected P r e →
      relayRank P r c j x ≤ 2 * max (level P r (src G e)) (level P r (dst G e)) ∧
      ∀ d ∈ es, selected P r d → max (level P r (src G e)) (level P r (dst G e)) =
        max (level P r (src G d)) (level P r (dst G d)) → e = d := by
  induction walk with
  | nil => simp
  | @cons u v z vs es e sides' tag walk ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp pair
    have less := head v walk.start_mem
    have value (old : selected P r e) :
        relayRank P r c j u = 2 * max (level P r (src G e)) (level P r (dst G e)) := by
      obtain ⟨uj,_⟩ := (tag.resolve_left (fun h => h.2.2 old))
      rw [relayRank,uj,if_pos rfl,add_zero,selected_at_height P r old (by simp [sides'])]
      omega
    intro a ha old
    rcases List.mem_cons.mp ha with rfl|ha
    · have eq := value old
      refine ⟨le_of_eq eq,?_⟩
      intro b hb bOld same
      rcases List.mem_cons.mp hb with rfl|hb
      · rfl
      have low := (ih tail b hb bOld).1
      omega
    · obtain ⟨low,unique⟩ := ih tail a ha old
      refine ⟨by omega,?_⟩
      intro d hd oldD same
      rcases List.mem_cons.mp hd with rfl|hd
      · have eq := value oldD
        omega
      · exact unique d hd oldD same

/-- The source relay uses at most one removed edge per original integer
height. Its exact ordered vertex list is retained. -/
theorem mixed_source_walk {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i : ZMod 3} (ir : i ≠ c r) {v w : Fin n} {p : Face G}
    (pi : c p = i) (none : saddles P r = ∅) (m : MixedPort P r v p w) :
    ∃ vs es, RelayWalk P r c (c r) i r p vs es ∧ vs.Nodup ∧
      vs.map (relayRank P r c i) = List.range' (relayRank P r c i r) (es.length+1) ∧
      relayRank P r c i p = relayRank P r c i r + es.length ∧
      ∀ e ∈ es, selected P r e → ∀ d ∈ es, selected P r d →
        max (level P r (src G e)) (level P r (dst G e)) =
          max (level P r (src G d)) (level P r (dst G d)) → e = d := by
  obtain ⟨vs,es,walk,strict,span,ends⟩ := ascending_walk P r (mixed_source_ascending P r proper ir pi none m)
  refine ⟨vs,es,walk,strict.imp (fun rel => ?_),span,ends,fun e he sel => ?_⟩
  · exact fun eq => (lt_irrefl _) (eq ▸ rel)
  · exact (ascending_lists_bounds P r walk strict e he sel).2

theorem RelayWalk.snoc {c : Face G → ZMod 3} {i j : ZMod 3} {x y z : Face G} {vs es}
    (walk : RelayWalk P r c i j x y vs es) {e : Edge G} (endpoints : sides e = {y,z})
    (state : (c y = i ∧ c z = j ∧ ¬selected P r e) ∨ (c y = j ∧ c z = i ∧ selected P r e)) :
    RelayWalk P r c i j x z (vs ++ [z]) (es ++ [e]) := by
  induction walk with
  | nil u => exact .cons endpoints state (.nil z)
  | cons on toggle' _ ih => exact .cons on toggle' (ih endpoints state)

/-- Read precisely the same edges in the opposite direction. -/
theorem RelayWalk.reverse {c : Face G → ZMod 3} {i j : ZMod 3} {x y : Face G} {vs es}
    (walk : RelayWalk P r c i j x y vs es) : RelayWalk P r c j i y x vs.reverse es.reverse := by
  induction walk with
  | nil x => exact .nil x
  | cons on tag _ ih =>
    simpa only [List.reverse_cons] using ih.snoc P r (by simpa [Finset.pair_comm] using on)
      (tag.imp (fun ⟨a,b,d⟩ => ⟨b,a,d⟩) (fun ⟨a,b,d⟩ => ⟨b,a,d⟩))

private theorem RelayWalk.start_head {c i j x y vs es} (w : RelayWalk P r c i j x y vs es) :
    vs.head? = some x := by cases w <;> rfl

private theorem RelayWalk.last_slot {c i j x y vs es} (w : RelayWalk P r c i j x y vs es) :
    vs[es.length]? = some y := by
  induction w with
  | nil => rfl
  | cons _ _ _ ih => simpa only [List.length_cons,List.getElem?_cons_succ] using ih

private theorem RelayWalk.join {c i j x y z va vb ab bc} (a : RelayWalk P r c i j x y va ab)
    (b : RelayWalk P r c i j y z vb bc) : RelayWalk P r c i j x z (va ++ vb.tail) (ab ++ bc) := by
  induction a with
  | nil x =>
    have h := b.start_head P r
    cases vb with
    | nil => simp at h
    | cons q vs =>
      obtain rfl : q = x := Option.some.inj h
      simpa using b
  | cons side tag _ ih => exact .cons side tag (ih b)

private theorem extend_ordered_walk {c i j x y z va ab} (a : RelayWalk P r c i j x y va ab)
    (span : va.map (relayRank P r c j) = List.range' 1 (ab.length+1))
    (b : AscendingRelayPath P r c i j y z) :
    ∃ vs es, RelayWalk P r c i j x z vs es ∧
      vs.map (relayRank P r c j) = List.range' 1 (es.length+1) ∧
      relayRank P r c j z = 1+es.length ∧
      (∀ k < va.length, vs[k]? = va[k]?) ∧ (∀ k < ab.length, es[k]? = ab[k]?) := by
  obtain ⟨vb,bc,section',_,spanB,ends⟩ := ascending_walk P r b
  have hy : relayRank P r c j y = 1+ab.length := by
    have eq := congrArg (fun xs : List ℕ => xs[ab.length]?) span
    simp only [List.getElem?_map,a.last_slot P r,List.getElem?_range' (Nat.lt_succ_self _),Nat.one_mul] at eq
    exact Option.some.inj eq
  have head := section'.start_head P r
  cases vb with
  | nil => simp at head
  | cons u tail =>
    obtain rfl : u = y := Option.some.inj head
    have tailRanks : tail.map (relayRank P r c j) = List.range' (1+(ab.length+1)) bc.length := by
      simp only [List.map_cons,List.range'_succ,hy,List.cons.injEq] at spanB
      simpa [Nat.add_assoc] using spanB.2
    refine ⟨va++tail,ab++bc,a.join P r section',?_,?_,
      fun k hk => List.getElem?_append_left hk,fun k hk => List.getElem?_append_left hk⟩
    · rw [List.map_append,span,tailRanks,List.length_append]
      have add := List.range'_append (s := 1) (m := ab.length+1) (n := bc.length) (step := 1)
      simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using add
    · simp only [List.length_append]
      omega

private theorem arm_height {a : Fin n} {k : ℕ} {p : Face G} {b : Fin n} (arm : Arm P r a k p b) :
    height P r (corner p) = 6*k := by
  induction arm with
  | start => exact root_height P r
  | step _ s _ ih => rw [s.unitRise,ih]; omega

private theorem arm_step_arrival {q t : Face G} {b d : Fin n}
    (fan : Fan P r t d) (step : Follows P r q b t d) : ∃ z, Arrival P r q b t z := by
  obtain ⟨z,zt,zb,zq,bt,white,lo,_⟩ := step.witness
  refine ⟨z,⟨⟨zt,white,lo,?_⟩,zb,zq,bt,step.unitRise⟩⟩
  intro x on
  have co : P.part x = false := by simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp t.property) on),white]
  exact fan_black_high P r fan x (touch_ends on).2 co

/-- The two toggled edges of one actual outward rhombus, recorded at
their positions on the full source relay. -/
structure SourceRhombusOnWalk (j : ℕ) (vs : List (Face G)) (es : List (Edge G)) where
  start : Face G
  finish : Face G
  black : Fin n
  white : Fin n
  fan : Fan P r start black
  arrival : Arrival P r start black finish white
  newEdge : Edge G
  oldEdge : Edge G
  atNew : atVertex black newEdge
  atOld : atVertex white oldEdge
  startSlot : vs[2*j]? = some start
  finishSlot : vs[2*j+2]? = some finish
  newSlot : es[2*j]? = some newEdge
  oldSlot : es[2*j+1]? = some oldEdge

private def SourceRhombusOnWalk.move {j : ℕ} {vs es va ab} (tr : SourceRhombusOnWalk P r j vs es)
    (v₁ : va[2*j]? = vs[2*j]?) (v₂ : va[2*j+2]? = vs[2*j+2]?)
    (e₁ : ab[2*j]? = es[2*j]?) (e₂ : ab[2*j+1]? = es[2*j+1]?) :
    SourceRhombusOnWalk P r j va ab where
  start := tr.start
  finish := tr.finish
  black := tr.black
  white := tr.white
  fan := tr.fan
  arrival := tr.arrival
  newEdge := tr.newEdge
  oldEdge := tr.oldEdge
  atNew := tr.atNew
  atOld := tr.atOld
  startSlot := v₁.trans tr.startSlot
  finishSlot := v₂.trans tr.finishSlot
  newSlot := e₁.trans tr.newSlot
  oldSlot := e₂.trans tr.oldSlot

private theorem rooted_arm_walk {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i : ZMod 3} (ir : i ≠ c r) {base : Fin n} {k : ℕ} {q : Face G} {b : Fin n}
    (arm : Arm P r base k q b) :
    ∃ vs es, RelayWalk P r c (c r) i r q vs es ∧
      vs.map (relayRank P r c i) = List.range' 1 (es.length+1) ∧ es.length = 2*k ∧
      (∀ j ≤ k, ∃ p u, vs[2*j]? = some p ∧ Arm P r base j p u) ∧
      ∀ j < k, Nonempty (SourceRhombusOnWalk P r j vs es) := by
  induction arm with
  | start fan =>
    refine ⟨[r],[],.nil _,by simp [relayRank,root_height,ir.symm],rfl,?_,fun _ h => False.elim (by omega)⟩
    intro j hj
    obtain rfl : j = 0 := by omega
    exact ⟨r,base,rfl,.start fan⟩
  | @step k p u q b prev step fan ih =>
    obtain ⟨vs,es,walk,span,count,trace,oldMoves⟩ := ih
    obtain ⟨z,arr⟩ := arm_step_arrival P r fan step
    obtain ⟨g,e,d,qp,gi,cq,eSides,dSides,eAt,dAt,eNew,dOld,gh⟩ :=
      arrival_ascending_data P r (prev.fan P r) arr proper ir
    have second : RelayWalk P r c (c r) i p q [p,g,q] [e,d] :=
      .cons eSides (.inl ⟨qp,gi,eNew⟩) (.cons dSides (.inr ⟨gi,cq,dOld⟩) (.nil q))
    have joined := walk.join P r second
    have len := congrArg List.length span
    simp only [List.length_map,List.length_range'] at len
    have hq := arm_height P r (prev.step step fan)
    have nd : (es++[e,d]).length = 2*(k+1) := by simp [count]; omega
    have ord : (vs++[g,q]).map (relayRank P r c i) = List.range' 1 ((es++[e,d]).length+1) := by
      simp only [List.map_append,span,List.map_cons,List.map_nil,List.length_append,List.length_cons,List.length_nil]
      have gl : relayRank P r c i g = 1+1*(es.length+1) := by simp [relayRank,gi,gh,hq,count]; omega
      have ql : relayRank P r c i q = 1+1*(es.length+1)+1 := by simp [relayRank,cq,ir.symm,hq,count]; omega
      have tail : [1+1*(es.length+1),1+1*(es.length+1)+1] = List.range' (1+1*(es.length+1)) 2 := by
        simp [List.range'_succ]
      rw [gl,ql,tail,List.range'_append]
    refine ⟨vs++[g,q],es++[e,d],joined,ord,nd,?_,?_⟩
    · intro j small
      by_cases eq : j = k+1
      · subst j
        exact ⟨q,b,by rw [←nd]; exact joined.last_slot P r,.step prev step fan⟩
      · obtain ⟨g,v,atG,armG⟩ := trace j (by omega)
        exact ⟨g,v,(List.getElem?_append_left (by omega)).trans atG,armG⟩
    · intro j small
      by_cases eq : j = k
      · subst j
        have atStart := walk.last_slot P r
        rw [count] at atStart
        refine ⟨⟨p,q,u,z,prev.fan P r,arr,e,d,eAt,dAt,
          (List.getElem?_append_left (by omega)).trans atStart,?_,?_,?_⟩⟩
        · rw [List.getElem?_append_right (by omega),show 2*k+2-vs.length = 1 by omega]
          rfl
        · rw [List.getElem?_append_right (by omega),show 2*k-es.length = 0 by omega]
          rfl
        · rw [List.getElem?_append_right (by omega),show 2*k+1-es.length = 1 by omega]
          rfl
      · obtain ⟨step⟩ := oldMoves j (by omega)
        exact ⟨step.move P r (List.getElem?_append_left (by omega)) (List.getElem?_append_left (by omega))
          (List.getElem?_append_left (by omega)) (List.getElem?_append_left (by omega))⟩

private theorem complete_rayed_walk {c : Face G → ZMod 3} {i : ZMod 3} {base v : Fin n}
    {q p : Face G} {vs : List (Face G)} {es : List (Edge G)}
    (walk : RelayWalk P r c (c r) i r q vs es)
    (ord : vs.map (relayRank P r c i) = List.range' 1 (es.length+1))
    (stop : StopsAt P r base (center v))
    (trace : ∀ j < level P r v, ∃ g u, vs[2*j]? = some g ∧ Arm P r base j g u)
    (moves : ∀ j, j+1 ≤ level P r v → Nonempty (SourceRhombusOnWalk P r j vs es))
    (exit : AscendingRelayPath P r c (c r) i q p) :
    ∃ as ds, RelayWalk P r c (c r) i r p as ds ∧ as.Nodup ∧
      as.map (relayRank P r c i) = List.range' 1 (ds.length+1) ∧
      (∀ e ∈ ds, selected P r e → ∀ d ∈ ds, selected P r d →
        max (level P r (src G e)) (level P r (dst G e)) =
          max (level P r (src G d)) (level P r (dst G d)) → e = d) ∧
      StopsAt P r base (center v) ∧
      (∀ j < level P r v, ∃ g u, as[2*j]? = some g ∧ Arm P r base j g u) ∧
      ∀ j, j+1 ≤ level P r v → Nonempty (SourceRhombusOnWalk P r j as ds) := by
  obtain ⟨as,ds,whole,span,_,kept,edgesKept⟩ := extend_ordered_walk P r walk ord exit
  have strict : as.Pairwise (fun u v => relayRank P r c i u < relayRank P r c i v) := by
    rw [←List.pairwise_map,span]
    exact List.pairwise_lt_range'
  have nd : as.Nodup := List.Nodup.of_map (relayRank P r c i) (by rw [span]; exact List.nodup_range')
  refine ⟨as,ds,whole,nd,span,fun e he sel => (ascending_lists_bounds P r whole strict e he sel).2,
    stop,?_,?_⟩
  · intro j hj
    obtain ⟨g,u,there,on⟩ := trace j hj
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp there
    exact ⟨g,u,(kept _ lt).trans there,on⟩
  · intro j hj
    obtain ⟨tr⟩ := moves j hj
    obtain ⟨s,_⟩ := List.getElem?_eq_some_iff.mp tr.startSlot
    obtain ⟨t,_⟩ := List.getElem?_eq_some_iff.mp tr.finishSlot
    obtain ⟨n,_⟩ := List.getElem?_eq_some_iff.mp tr.newSlot
    obtain ⟨o,_⟩ := List.getElem?_eq_some_iff.mp tr.oldSlot
    exact ⟨tr.move P r (kept _ s) (kept _ t) (edgesKept _ n) (edgesKept _ o)⟩

/-- The increasing source walk is built from the actual `Fold.Arm` prefix
of the ray that stops at its saddle. All corners below the saddle floor
are retained at their indexed slots. -/
theorem mixed_source_walk_on_ray {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i : ZMod 3} (ir : i ≠ c r) {v w : Fin n} {p : Face G}
    (pi : c p = i) (none : saddles P r = ∅) (m : MixedPort P r v p w) :
    ∃ base : Fin n, ∃ vs es, RelayWalk P r c (c r) i r p vs es ∧ vs.Nodup ∧
      vs.map (relayRank P r c i) = List.range' 1 (es.length+1) ∧
      (∀ e ∈ es, selected P r e → ∀ d ∈ es, selected P r d →
        max (level P r (src G e)) (level P r (dst G e)) =
          max (level P r (src G d)) (level P r (dst G d)) → e = d) ∧
      StopsAt P r base (center v) ∧
      (∀ j < level P r v, ∃ g u, vs[2*j]? = some g ∧ Arm P r base j g u) ∧
      ∀ j, j+1 ≤ level P r v → Nonempty (SourceRhombusOnWalk P r j vs es) := by
  cases m with
  | @third v w p g L k a d ka kd ad h xi xout ap shared =>
    obtain ⟨base,_,_,_,_,j,q,b,arm,arr,_⟩ := third_terminal P r h
    have eq := (third_base_levels P r L k h).1
    have rise := arr.unitRise
    have oldH := arm_height P r arm
    have exactFloor : level P r v = j+1 := by omega
    obtain ⟨vs,es,walk,ord,count,trace,moves⟩ := rooted_arm_walk P r proper ir arm
    obtain ⟨g,e,d,qc,gi,tc,eside,dside,eAt,dAt,eNew,dOld,gH⟩ :=
      arrival_ascending_data P r (arm.fan P r) arr proper ir
    have next : RelayWalk P r c (c r) i q (L.face k) [q,g,L.face k] [e,d] :=
      .cons eside (.inl ⟨qc,gi,eNew⟩) (.cons dside (.inr ⟨gi,tc,dOld⟩) (.nil _))
    have joined := walk.join P r next
    have len := congrArg List.length ord
    simp only [List.length_map,List.length_range'] at len
    have top : height P r (corner (L.face k)) = 6*(j+1) := by omega
    have order : (vs++[g,L.face k]).map (relayRank P r c i) = List.range' 1 ((es++[e,d]).length+1) := by
      simp only [List.map_append,ord,List.map_cons,List.map_nil,List.length_append,List.length_cons,List.length_nil]
      have gl : relayRank P r c i g = 1+1*(es.length+1) := by simp [relayRank,gi,gH,top,count]; omega
      have ql : relayRank P r c i (L.face k) = 1+1*(es.length+1)+1 := by
        simp [relayRank,tc,ir.symm,top,count]; omega
      have tail : [1+1*(es.length+1),1+1*(es.length+1)+1] = List.range' (1+1*(es.length+1)) 2 := by
        simp [List.range'_succ]
      rw [gl,ql,tail,List.range'_append]
    refine ⟨base,complete_rayed_walk P r joined order ⟨_,_,_,arm,.third arr h⟩ ?_ ?_
      (third_suffix_ascending P r proper ir pi none L ka h xi xout ap)⟩
    · intro k' before
      obtain ⟨a,x,slot,ax⟩ := trace k' (by omega)
      exact ⟨a,x,(List.getElem?_append_left (by omega)).trans slot,ax⟩
    · intro k' before
      by_cases eq : k' = j
      · subst k'
        have atStart := walk.last_slot P r
        rw [count] at atStart
        refine ⟨⟨q,L.face k,b,_,arm.fan P r,arr,e,d,eAt,dAt,
          (List.getElem?_append_left (by omega)).trans atStart,?_,?_,?_⟩⟩
        · rw [List.getElem?_append_right (by omega),show 2*j+2-vs.length = 1 by omega]
          rfl
        · rw [List.getElem?_append_right (by omega),show 2*j-es.length = 0 by omega]
          rfl
        · rw [List.getElem?_append_right (by omega),show 2*j+1-es.length = 1 by omega]
          rfl
      · obtain ⟨move⟩ := moves k' (by omega)
        exact ⟨move.move P r (List.getElem?_append_left (by omega)) (List.getElem?_append_left (by omega))
          (List.getElem?_append_left (by omega)) (List.getElem?_append_left (by omega))⟩
  | @twoThirds b v w q t g d p h gd bg vg bd vd ap arm =>
    obtain ⟨base,j,stem,_,vh⟩ := two_thirds_trace P r h
    have exactFloor : level P r v = j := by unfold level; omega
    obtain ⟨vs,es,walk,ord,_,trace,moves⟩ := rooted_arm_walk P r proper ir stem
    exact ⟨base,complete_rayed_walk P r walk ord ⟨_,_,_,stem,.twoThirds h⟩
      (fun l before => trace l (by omega)) (fun l before => moves l (by omega))
      (two_thirds_suffix_ascending P r proper ir pi h bg vg ap)⟩

#print axioms mixed_source_ascending
#print axioms mixed_source_walk
#print axioms mixed_source_walk_on_ray
end HeZhang.FacialMap.Sphere.Branch222
