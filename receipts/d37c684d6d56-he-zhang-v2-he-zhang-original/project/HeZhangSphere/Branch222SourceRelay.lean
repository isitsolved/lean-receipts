import HeZhangSphere.Branch222Augment
import HeZhangSphere.Branch330Splice

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

theorem arrival_relay {q t : Face G} {b w : Fin n} (fan : Fan P r q b) (a : Arrival P r q b t w)
    (c : Face G → ZMod 3) (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i : ZMod 3} (ir : i ≠ c r) : RelayMove P r c i q t := by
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
  have old := hi y wy yb
  refine ⟨qr.trans tr.symm,g,e,d,gi,es,ds,fun yes => test.mp yes (lb.trans (lo x bx xw).symm),test'.mpr ?_⟩
  omega

theorem descent_relay {k : ℕ} {t : Face G} {f : Fin n → ℚ} (rep : Branch411.Repaired P r k t f)
    (c : Face G → ZMod 3) (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i : ZMod 3} (other : i ≠ c r) : c t = c r ∧ RelayPath P r c (c r) i r t := by
  have route : c t = c r ∧ Relation.ReflTransGen (RelayMove P r c i) r t := by
    induction rep with
    | root => exact ⟨rfl,.refl⟩
    | extend _ fan arr ih =>
      exact ⟨Branch411.arrival_color P r c proper fan arr,ih.2.tail (arrival_relay P r fan arr c proper other)⟩
  exact ⟨route.1,relay_moves P r route.2 rfl⟩

private theorem two_thirds_entry {q t g : Face G} {b v : Fin n} (h : TwoThirds P r q b v t)
    (bg : b ∈ g.val) (vg : v ∈ g.val) :
    ∃ e : Edge G, sides e = {q,g} ∧ ¬selected P r e := by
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
  exact ⟨e,es,fun sel => test.mp sel (by unfold level; omega)⟩

/-- The source half-vacancy and the external integer vacancy in the
other color are connected through the actual ray and saddle entrance. -/
theorem mixed_source_relay {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i : ZMod 3} (ir : i ≠ c r) {v w : Fin n} {p : Face G}
    (pi : c p = i) (m : MixedPort P r v p w) : RelayPath P r c (c r) i r p := by
  cases m with
  | @third v w p g L k a d ka kd ad h xi xout ap shared =>
    obtain ⟨k',f,rep⟩ := root_to_third P r h
    obtain ⟨qc,low⟩ := descent_relay P r rep c proper ir
    obtain ⟨gc,up⟩ := strand_down P r proper ir pi ap
    obtain ⟨e,es,en⟩ := third_short_relay_port P r L ka ka.symm h xi xout
    exact (low.tail ⟨e,by simpa [Finset.pair_comm] using es,.inl ⟨qc,gc,en⟩⟩).trans (path_reverse P r up)
  | @twoThirds b v w q t g d p h gd bg vg bd vd ap arm =>
    obtain ⟨k,f,rep⟩ := root_to_two_thirds P r h
    obtain ⟨qc,low⟩ := descent_relay P r rep c proper ir
    obtain ⟨gc,up⟩ := strand_down P r proper ir pi ap
    obtain ⟨e,es,en⟩ := two_thirds_entry P r h bg vg
    exact (low.tail ⟨e,es,.inl ⟨qc,gc,en⟩⟩).trans (path_reverse P r up)

theorem three_relay_paths {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) (ir : i ≠ c r) (jr : j ≠ c r)
    {u v w : Fin n} {p t : Face G} (pi : c p = i) (tj : c t = j)
    (b : MixedExit P r u p w) (d : MixedExit P r v t w) :
    RelayPath P r c (c r) i r p ∧ RelayPath P r c i j p t ∧ RelayPath P r c j (c r) t r :=
  ⟨mixed_source_relay P r proper ir pi b.port,relay_via_peak P r proper ij ir jr pi tj b d,
    path_reverse P r (mixed_source_relay P r proper jr tj d.port)⟩

#print axioms three_relay_paths
end HeZhang.FacialMap.Sphere.Branch222
