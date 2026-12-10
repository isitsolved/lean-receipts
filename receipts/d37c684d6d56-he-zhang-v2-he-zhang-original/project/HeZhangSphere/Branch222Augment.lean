import HeZhangSphere.Branch222SaddlePorts

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

def RelayArc (c : Face G → ZMod 3) (i j : ZMod 3) (x y : Face G) :=
  ∃ e : Edge G, sides e = {x,y} ∧
    ((c x = i ∧ c y = j ∧ ¬selected P r e) ∨ (c x = j ∧ c y = i ∧ selected P r e))

abbrev RelayPath (c : Face G → ZMod 3) (i j : ZMod 3) :=
  Relation.ReflTransGen (RelayArc P r c i j)

theorem path_reverse {c : Face G → ZMod 3} {i j : ZMod 3} {x y : Face G}
    (h : RelayPath P r c i j x y) : RelayPath P r c j i y x := by
  induction h with
  | refl => exact .refl
  | tail _ arc ih =>
    obtain ⟨e,side,h⟩ := arc
    have back : RelayArc P r c j i _ _ := ⟨e,by simpa [Finset.pair_comm] using side,
      h.imp (fun ⟨a,b,d⟩ => ⟨b,a,d⟩) (fun ⟨a,b,d⟩ => ⟨b,a,d⟩)⟩
    exact ih.head back

theorem relay_moves {c : Face G → ZMod 3} {i j : ZMod 3} {x y : Face G}
    (h : Relation.ReflTransGen (RelayMove P r c j) x y) (color : c x = i) : RelayPath P r c i j x y := by
  have route : c y = i ∧ RelayPath P r c i j x y := by
    induction h with
    | refl => exact ⟨color,.refl⟩
    | tail _ arc ih =>
      obtain ⟨eq,g,e,d,gj,es,ds,un,old⟩ := arc
      have tag := eq.symm.trans ih.1
      exact ⟨tag,(ih.2.tail ⟨e,es,.inl ⟨ih.1,gj,un⟩⟩).tail ⟨d,by simpa [Finset.pair_comm] using ds,.inr ⟨gj,tag,old⟩⟩⟩
  exact route.2

/-- The final side used by a shared arm. A short arm has a white port
at its saddle, with the same selected connection as a long white arm. -/
inductive PeakPort (c : Face G → ZMod 3) (other : ZMod 3) (q : Face G) (w : Fin n) : Prop where
  | black : HighWedge P r q w → CenterPeak P r w → PeakPort c other q w
  | white {b : Fin n} : P.part b = false → w ∈ G.neighbors b → b ∈ q.val → w ∉ q.val → CenterPeak P r w →
    (∀ g : Face G, b ∈ g.val → w ∈ g.val → c g = other →
      ∃ e : Edge G, sides e = {q,g} ∧ selected P r e) → PeakPort c other q w

private theorem strand_up {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} {t : Face G} {w : Fin n} (pair : i ≠ j) (tag : c t = j)
    (arm : Strand P r t (center w)) :
    ∃ q, c q = j ∧ RelayPath P r c i j t q ∧ PeakPort P r c i q w := by
  obtain ⟨q,h,steps,out⟩ := strand_relay P r arm c proper (tag ▸ pair)
  have qj := h.trans tag
  refine ⟨q,qj,path_reverse P r (relay_moves P r steps qj),?_⟩
  rcases out with ⟨wedge,peak⟩|⟨b,wedge,adj,peak⟩
  · exact .black wedge peak
  have out := white_end_outside P r wedge adj peak
  exact .white wedge.black adj wedge.onFace out peak (fun g bg wg _ =>
    white_end_leg P r wedge adj out bg (fun eq => out (eq.symm ▸ wg)))

theorem strand_down {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} {t p : Face G} (pair : i ≠ j) (tag : c p = i)
    (arm : Strand P r t (corner p)) : c t = i ∧ RelayPath P r c i j p t := by
  have ct := (arm.endpoint P r c proper).1.symm.trans tag
  obtain ⟨q,_,steps,out⟩ := strand_relay P r arm c proper (ct ▸ pair.symm)
  change q = p at out
  subst q
  exact ⟨ct,relay_moves P r steps tag⟩

private theorem remaining_color (i j a b : ZMod 3) (ij : i ≠ j) (ia : i ≠ a) (ja : j ≠ a)
    (bi : b ≠ i) (ba : b ≠ a) : b = j := by
  have finite : ∀ (i j a b : Fin 3), i ≠ j → i ≠ a → j ≠ a → b ≠ i → b ≠ a → b = j := by intro i j a b ij ia ja bi ba; omega
  exact finite i j a b ij ia ja bi ba

theorem mixed_to_port {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) (ir : i ≠ c r) (jr : j ≠ c r)
    {v w : Fin n} {p : Face G} (pi : c p = i) (peak : CenterPeak P r w) (m : MixedPort P r v p w) :
    ∃ q, c q = j ∧ RelayPath P r c i j p q ∧ PeakPort P r c i q w := by
  cases m with
  | @third v w p g L k a d ka kd ad h xi xout ap shared =>
    obtain ⟨gi,path⟩ := strand_down P r proper ij pi ap
    have ak := third_base_color P r h c proper
    have same := tip_color L c proper xi xout
    have ai := same.symm.trans gi
    have sep {x y : Fin 3} (ne : x ≠ y) : c (L.face x) ≠ c (L.face y) :=
      fun e => ne (L.faces (around_distinct G c proper (L.incident x) (L.incident y) e))
    have dj := remaining_color i j (c r) (c (L.face d)) ij ir jr (ai ▸ sep ad.symm) (ak ▸ sep kd.symm)
    obtain ⟨e,es,en⟩ := third_short_relay_port P r L ka ad h xi xout
    obtain ⟨base,bs,bo⟩ := third_relay_base P r L ka kd ad h
    have lower := path.tail (show RelayArc P r c i j g (L.face d) from ⟨e,es,.inl ⟨gi,dj,en⟩⟩)
    cases shared with
    | short eq =>
      subst w
      refine ⟨L.face d,dj,lower,.white h.black (L.adjacent d) (L.incident d)
        (fun h => (neighbor_on_corner L d d).mp h rfl) peak ?_⟩
      intro u bu _ ui
      have eq := around_distinct G c proper bu (L.incident a) (ui.trans ai.symm)
      subst u
      exact ⟨base,by simpa [Finset.pair_comm] using bs,bo⟩
    | @long t xt out arm =>
      have tj := (tip_color L c proper xt out).trans dj
      obtain ⟨f,fs,fn⟩ := third_short_relay_port P r L kd ad.symm h xt out
      have whole := (lower.tail (show RelayArc P r c i j (L.face d) (L.face a) from
        ⟨base,by simpa [Finset.pair_comm] using bs,.inr ⟨dj,ai,bo⟩⟩)).tail
        (show RelayArc P r c i j (L.face a) t from ⟨f,by simpa [Finset.pair_comm] using fs,.inl ⟨ai,tj,fn⟩⟩)
      obtain ⟨q,qj,up,last⟩ := strand_up P r proper ij tj arm
      exact ⟨q,qj,whole.trans up,last⟩
  | @twoThirds b v w s t g d p h gd bg vg bd vd ap arm =>
    obtain ⟨gi,path⟩ := strand_down P r proper ij pi ap
    have sr := fan_root_color P r c proper h.fan
    have ds : s ≠ d := fun eq => h.outside (eq.symm ▸ vd)
    have di : c d ≠ i := fun eq => gd (around_distinct G c proper bg bd (gi.trans eq.symm))
    have dr : c d ≠ c r := fun eq => ds (around_distinct G c proper h.fan.2.1 bd (sr.trans eq.symm))
    have dj := remaining_color _ _ _ _ ij ir jr di dr
    obtain ⟨e,es,en⟩ := two_thirds_relay_port P r h gd bg vg bd vd
    obtain ⟨q,qj,up,last⟩ := strand_up P r proper ij dj arm
    exact ⟨q,qj,(path.tail ⟨e,es,.inl ⟨gi,dj,en⟩⟩).trans up,last⟩

private theorem peak_bridge {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) {q t : Face G} {w : Fin n} (qj : c q = j) (ti : c t = i)
    (a : PeakPort P r c i q w) (b : PeakPort P r c j t w) : RelayPath P r c i j q t := by
  have qt : q ≠ t := fun e => ij (ti.symm.trans ((congrArg c e).symm.trans qj))
  have white {v : Fin n} (vB : P.part v = false) (adj : w ∈ G.neighbors v) : P.part w = true := by
    simp [P.cross _ _ adj,vB]
  cases a with
  | black qa peak =>
    cases b with
    | black tb _ =>
      obtain ⟨e,es,old⟩ := black_peak_relay P r qa tb peak qt
      exact .single ⟨e,es,.inr ⟨qj,ti,old⟩⟩
    | white black adj _ _ _ _ =>
      have := white black adj
      simp [qa.black] at this
  | @white x xb xw xq wq peak oldQ =>
    cases b with
    | black ht _ =>
      have := white xb xw
      simp [ht.black] at this
    | @white y yb yw yt wt _ oldT =>
      obtain ⟨L⟩ := link_exists (G := G) w
      obtain ⟨a,rfl⟩ := L.neighbors x (G.symmetric _ _ xw)
      obtain ⟨b,rfl⟩ := L.neighbors y (G.symmetric _ _ yw)
      have aj : c (L.face a) = j := (tip_color L c proper xq wq).symm.trans qj
      have bi : c (L.face b) = i := (tip_color L c proper yt wt).symm.trans ti
      have ab : a ≠ b := fun h => ij (bi.symm.trans (h ▸ aj))
      obtain ⟨e,es,ep⟩ := oldQ (L.face b) ((neighbor_on_corner L b a).mpr ab.symm) (L.incident b) bi
      obtain ⟨f,fs,fp⟩ := oldT (L.face a) ((neighbor_on_corner L a b).mpr ab) (L.incident a) aj
      obtain ⟨k,wk,ks⟩ := incident_dual_edge (L.incident b) (L.incident a) (fun eq => ab (L.faces eq).symm)
      obtain ⟨z,wz,_,sel⟩ := edge_at P r wk
      have zb : P.part z = false := by simp [P.cross _ _ wz,white xb xw]
      have gap := centroid_gap r (G.symmetric _ _ wz) zb
      have modz := height_mod P r (center z)
      have zw := peak.2 z wz
      simp [phase,zb] at modz
      have notSelected : ¬selected P r k := fun yes => by
        have diff := sel.mp yes
        unfold level at diff
        omega
      exact ((Relation.ReflTransGen.single (show RelayArc P r c i j q (L.face b) from ⟨e,es,.inr ⟨qj,bi,ep⟩⟩)).tail
        (show RelayArc P r c i j (L.face b) (L.face a) from ⟨k,ks,.inl ⟨bi,aj,notSelected⟩⟩)).tail
        ⟨f,by simpa [Finset.pair_comm] using fs,.inr ⟨aj,ti,fp⟩⟩

/-- The actual B–C alternating path runs from the two exterior integer
peaks through their own saddles and the common fractional peak.
Both saddle orders and a short shared arm are included. -/
theorem relay_via_peak {c : Face G → ZMod 3} (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i j : ZMod 3} (ij : i ≠ j) (ir : i ≠ c r) (jr : j ≠ c r)
    {u v w : Fin n} {p t : Face G} (pi : c p = i) (tj : c t = j)
    (b : MixedExit P r u p w) (d : MixedExit P r v t w) : RelayPath P r c i j p t := by
  obtain ⟨q,qj,fromB,first⟩ := mixed_to_port P r proper ij ir jr pi b.fractional b.port
  obtain ⟨s,si,fromC,last⟩ := mixed_to_port P r proper ij.symm jr ir tj d.fractional d.port
  exact fromB.trans ((peak_bridge P r proper ij qj si first last).trans (path_reverse P r fromC))

#print axioms relay_via_peak
#print axioms mixed_to_port
end HeZhang.FacialMap.Sphere.Branch222
