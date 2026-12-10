import HeZhangSphere.Branch222RelayFronts

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- A forward edge and an old matching edge through the same opposite
color. The two side equalities refer to actual edges of the dual. -/
def RelayMove (c : Face G → ZMod 3) (other : ZMod 3) (p q : Face G) :=
  c p = c q ∧ ∃ (g : Face G) (e d : Edge G), c g = other ∧
    sides e = {p,g} ∧ sides d = {q,g} ∧ ¬selected P r e ∧ selected P r d

theorem edge_at {v : Fin n} {e : Edge G} (on : atVertex v e) :
    ∃ x ∈ G.neighbors v, atVertex x e ∧
      (selected P r e ↔ level P r v ≠ level P r x) := by
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  rcases on with h|h
  · rw [←h]
    exact ⟨_,adj,Or.inr rfl,Iff.rfl⟩
  · rw [←h]
    exact ⟨_,G.symmetric _ _ adj,Or.inl rfl,ne_comm⟩

theorem at_color (c : Face G → ZMod 3)
    (proper : ∀ e, c (left G e) ≠ c (right G e)) (v : Fin n) (i : ZMod 3) :
    ∃ g : Face G, v ∈ g.val ∧ c g = i := by
  obtain ⟨L⟩ := link_exists (G := G) v
  have inj : Function.Injective (fun j => c (L.face j)) := fun a b eq =>
    L.faces (around_distinct G c proper (L.incident a) (L.incident b) eq)
  have size : Fintype.card (Fin 3) = Fintype.card (ZMod 3) := by simp [ZMod.card]
  obtain ⟨j,hj⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,size⟩).2 i
  exact ⟨_,L.incident j,hj⟩

theorem endpoints_on_face {v : Fin n} {e : Edge G} {q : Face G}
    (vOn : atVertex v e) (on : q ∈ sides e) : v ∈ q.val := by
  obtain ⟨le,ri⟩ := side_contains on
  rcases vOn with h|h
  · exact h ▸ le
  · exact h ▸ ri

/-- Each inward rhombus gives one downward alternating step for each
of its two incident colors. The opposite direction uses the same two
edges in reverse order, with the roles of the two colors exchanged. -/
theorem inward_relay {q p : Face G} {b w : Fin n} (a : Inward P r q p b w)
    (c : Face G → ZMod 3) (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i : ZMod 3} (other : i ≠ c q) : RelayMove P r c i p q := by
  obtain ⟨g,bg,gi⟩ := at_color c proper b i
  have qg : q ≠ g := fun eq => other (gi.symm.trans (congrArg c eq).symm)
  have pg : p ≠ g := fun eq => qg (around_distinct G c proper a.start.onFace bg
    ((a.same_color P r c proper).trans (congrArg c eq)))
  have wq := ((a.tips P r q).1.mpr rfl).2
  have bp := ((a.tips P r p).2.mpr rfl).2
  have wg : w ∈ g.val := Classical.byContradiction (fun no => qg (((a.tips P r g).1.mp ⟨bg,no⟩).symm))
  obtain ⟨d,bd,ds⟩ := incident_dual_edge a.start.onFace bg qg
  obtain ⟨e,we,es⟩ := incident_dual_edge a.target wg pg
  obtain ⟨x,adj,xd,test⟩ := edge_at P r bd
  obtain ⟨y,adj',ye,test'⟩ := edge_at P r we
  have xw : x ≠ w := fun eq => wq (endpoints_on_face (eq ▸ xd) (by simp [ds]))
  have yb : y ≠ b := fun eq => bp (endpoints_on_face (eq ▸ ye) (by simp [es]))
  refine ⟨(a.same_color P r c proper).symm,g,e,d,gi,es,ds,fun h => test'.mp h (a.whiteLegs y adj' yb).symm, test.mpr ?_⟩
  have leg := a.blackLegs x adj xw
  omega

/-- Final corner and the actual local configuration, if the strand ends
at a fractional peak. -/
def StrandFront (p : Face G) : Site G → Prop
  | corner t => p = t
  | center w => (HighWedge P r p w ∧ CenterPeak P r w) ∨
      ∃ b, HighWedge P r p b ∧ w ∈ G.neighbors b ∧ CenterPeak P r w

/-- Forgetting the final fractional step leaves a (possibly empty)
alternating path down the integral part of the strand. -/
theorem strand_relay {q z} (path : Strand P r q z)
    (c : Face G → ZMod 3) (proper : ∀ e, c (left G e) ≠ c (right G e))
    {i : ZMod 3} (other : i ≠ c q) :
    ∃ p : Face G, c p = c q ∧ Relation.ReflTransGen (RelayMove P r c i) p q ∧
      StrandFront P r p z := by
  induction path with
  | peak _ => exact ⟨_,rfl,.refl,rfl⟩
  | blackEnd wedge peak => exact ⟨_,rfl,.refl,Or.inl ⟨wedge,peak⟩⟩
  | whiteEnd wedge adj peak => exact ⟨_,rfl,.refl,Or.inr ⟨_,wedge,adj,peak⟩⟩
  | extend step _ ih =>
    have same := step.same_color P r c proper
    obtain ⟨p,h,steps,out⟩ := ih (fun e => other (e.trans same.symm))
    exact ⟨p,h.trans same.symm,steps.tail (inward_relay P r step c proper other),out⟩

/-- At a black fractional peak the two terminal same-color strands meet
via an old selected edge between their actual terminal corners. -/
theorem black_peak_relay {p q : Face G} {b : Fin n}
    (wp : HighWedge P r p b) (wq : HighWedge P r q b) (peak : CenterPeak P r b) (pq : p ≠ q) :
    ∃ e : Edge G, sides e = {p,q} ∧ selected P r e := by
  obtain ⟨e,on,sides'⟩ := incident_dual_edge wp.onFace wq.onFace pq
  obtain ⟨v,adj,_,val⟩ := edge_at P r on
  have high := peak.2 v adj
  have gap := centroid_gap r adj wp.black
  have bv := height_mod P r (center b)
  have wv := height_mod P r (center v)
  have co := P.cross b v adj
  have hq := height_mod P r (corner p)
  have rad := height_of_radius P r wp.onFace
  simp [phase,wp.black,co] at bv wv hq rad
  refine ⟨e,sides',val.mpr ?_⟩
  unfold level
  have := wp.high
  omega

theorem white_end_outside {q : Face G} {b w : Fin n}
    (wedge : HighWedge P r q b) (adj : w ∈ G.neighbors b) (peak : CenterPeak P r w) : w ∉ q.val := by
  intro h
  obtain ⟨L⟩ := link_exists (G := G) b
  obtain ⟨i,rfl⟩ := L.corners q wedge.onFace
  obtain ⟨j,rfl⟩ := L.neighbors w adj
  exact Nat.lt_asymm (peak.1 _ h) (wedge.low _ ((L.touches i j).mpr ((neighbor_on_corner L i j).mp h)))

theorem white_end_leg {q g : Face G} {b w : Fin n} (wedge : HighWedge P r q b)
    (adj : w ∈ G.neighbors b) (out : w ∉ q.val) (bg : b ∈ g.val) (ne : q ≠ g) :
    ∃ e : Edge G, sides e = {q,g} ∧ selected P r e := by
  obtain ⟨e,be,side⟩ := incident_dual_edge wedge.onFace bg ne
  obtain ⟨x,bx,xe,val⟩ := edge_at P r be
  have xw : x ≠ w := fun h => out (endpoints_on_face (h ▸ xe) (by simp [side]))
  have touch := Branch411.external_touch wedge.onFace adj out bx xw
  have modq := height_mod P r (corner q)
  have br := height_of_radius P r wedge.onFace
  have xr := height_of_radius P r (touch_ends touch).2
  have white := P.cross _ _ bx
  have high := wedge.high
  have low := wedge.low x touch
  simp [phase,wedge.black,white] at modq br xr
  refine ⟨e,side,val.mpr ?_⟩
  unfold level
  omega

/-- The two long arms of a white fractional peak use two selected
side edges and the unselected center edge of the terminal relay. -/
theorem white_peak_relay {p q : Face G} {b d w : Fin n}
    (wp : HighWedge P r p b) (wq : HighWedge P r q d)
    (bw : w ∈ G.neighbors b) (dw : w ∈ G.neighbors d) (peak : CenterPeak P r w)
    (c : Face G → ZMod 3) (proper : ∀ e, c (left G e) ≠ c (right G e)) (pq : c p ≠ c q) :
    ∃ (a z : Face G) (e f k : Edge G),
      c a = c p ∧ c z = c q ∧ sides e = {p,z} ∧ selected P r e ∧
      sides f = {a,q} ∧ selected P r f ∧ sides k = {a,z} ∧ ¬selected P r k := by
  classical
  have pn := white_end_outside P r wp bw peak
  have qn := white_end_outside P r wq dw peak
  obtain ⟨L⟩ := link_exists (G := G) w
  obtain ⟨i,rfl⟩ := L.neighbors b (G.symmetric _ _ bw)
  obtain ⟨j,rfl⟩ := L.neighbors d (G.symmetric _ _ dw)
  have ca := (tip_color L c proper wp.onFace pn).symm
  have cz := (tip_color L c proper wq.onFace qn).symm
  have ij : i ≠ j := fun h => pq (ca.symm.trans ((congrArg (c ∘ L.face) h).trans cz))
  have pp : p ≠ L.face j := fun h => pn (h ▸ L.incident j)
  have qq : q ≠ L.face i := fun h => qn (h ▸ L.incident i)
  obtain ⟨e,es,ep⟩ := white_end_leg P r wp bw pn ((neighbor_on_corner L j i).mpr ij.symm) pp
  obtain ⟨f,fs,fp⟩ := white_end_leg P r wq dw qn ((neighbor_on_corner L i j).mpr ij) qq
  obtain ⟨k,wk,ks⟩ := incident_dual_edge (L.incident i) (L.incident j) (fun h => ij (L.faces h))
  obtain ⟨v,wv,_,same⟩ := edge_at P r wk
  have white : P.part w = true := by simp [P.cross _ _ bw,wp.black]
  have black : P.part v = false := by simp [P.cross _ _ wv,white]
  have ht := peak.2 _ wv
  have gap := centroid_gap r (G.symmetric _ _ wv) black
  have md := height_mod P r (center v)
  simp [phase,black] at md
  refine ⟨_,_,e,f,k,ca,cz,es,ep,by simpa [Finset.pair_comm] using fs,fp,ks,fun h => ?_⟩
  have ne := same.mp h
  unfold level at ne
  omega

#print axioms inward_relay
#print axioms strand_relay
#print axioms black_peak_relay
end HeZhang.FacialMap.Sphere.Branch222

#print axioms HeZhang.FacialMap.Sphere.Branch222.white_peak_relay
