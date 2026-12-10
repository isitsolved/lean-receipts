import HeZhangSphere.Branch222Alternating

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem link_pair {b : Fin n} (L : Link (G := G) b) {k a d : Fin 3}
    (ka : k ≠ a) (da : d ≠ a) (kd : k ≠ d) :
    ∃ e : Edge G, sides e = {L.face k,L.face d} ∧
      (selected P r e ↔ level P r b ≠ level P r (L.nbr a)) := by
  let dart := dartOf G (L.adjacent a)
  let e := undirected dart
  have on {j : Fin 3} (ne : j ≠ a) : L.face j ∈ sides e := by
    change _ ∈ sides (undirected dart)
    rw [dart_sides]
    rcases (L.touches j a).mpr ne with h|h
    · simp [(faceOf_eq G (d := dart)).mpr h]
    · simp [(faceOf_eq G (d := reverseDart G dart)).mpr h]
  have eq : sides e = {L.face k,L.face d} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro f hf
      simp only [Finset.mem_insert,Finset.mem_singleton] at hf
      rcases hf with rfl|rfl
      · exact on ka
      · exact on da
    · exact (Finset.card_insert_le _ _).trans (by simp [Finset.card_pair (fun h => kd (L.faces h))])
  have sel : selected P r e ↔ level P r b ≠ level P r (L.nbr a) := by
    unfold selected src dst
    change (level P r (undirected dart).val.val.1 ≠ level P r (undirected dart).val.val.2) ↔ _
    simp only [edge_pair]
    unfold edge
    split <;> dsimp <;> first | rfl | exact ne_comm
  exact ⟨e,eq,sel⟩

private theorem outside_port {b : Fin n} (L : Link (G := G) b)
    {k a d : Fin 3} (ka : k ≠ a) (da : d ≠ a)
    (h : Third P r (L.face k) b) {p : Face G} (xp : L.nbr a ∈ p.val) (bp : b ∉ p.val) :
    ∃ e : Edge G, sides e = {p,L.face d} ∧ ¬selected P r e := by
  have xx : L.nbr a ∈ (L.face d).val := (neighbor_on_corner L d a).mpr da
  have ne : p ≠ L.face d := fun eq => bp (eq ▸ L.incident _)
  obtain ⟨e,xe,sides'⟩ := incident_dual_edge xp xx ne
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  let x := L.nbr a
  have hh := (third_side_high P r h ((L.touches k a).mpr ka)).2
  have bw : P.part x = true := by simp [x,P.cross _ _ (L.adjacent a),h.black]
  have blackLow (v : Fin n) (vx : v ∈ G.neighbors x) : level P r v = level P r x := by
    have bv : P.part v = false := by simp [P.cross _ _ vx,bw]
    obtain ⟨L'⟩ := link_exists (G := G) x
    obtain ⟨j,bj⟩ := L'.neighbors b (G.symmetric _ _ (L.adjacent a))
    obtain ⟨i,vi⟩ := L'.neighbors v vx
    obtain ⟨t,ti,tj⟩ := (by decide : ∀ i j : Fin 3, ∃ t, t ≠ i ∧ t ≠ j) i j
    have tv : v ∈ (L'.face t).val := vi ▸ (neighbor_on_corner L' t i).mpr ti
    have tb : b ∈ (L'.face t).val := bj ▸ (neighbor_on_corner L' t j).mpr tj
    have rg := height_of_radius P r tv
    have gap := centroid_gap r (G.symmetric _ _ vx) bv
    have eq := h.flat _ tb
    have md := height_mod P r (corner (L.face k))
    change height P r (center x) = _ at hh
    rw [eq] at rg
    simp [phase,bv] at rg md
    unfold level
    omega
  refine ⟨e,sides',?_⟩
  unfold selected
  rcases xe with l|l
  · have h := blackLow _ (l ▸ adj)
    rw [l]; exact fun diff => diff h.symm
  · have h := blackLow _ (l ▸ G.symmetric _ _ adj)
    rw [l]; exact fun diff => diff h

theorem third_relay_base {b : Fin n} (L : Link (G := G) b) {k a d : Fin 3}
    (ka : k ≠ a) (kd : k ≠ d) (ad : a ≠ d) (h : Third P r (L.face k) b) :
    ∃ f : Edge G, sides f = {L.face a,L.face d} ∧ selected P r f := by
  obtain ⟨f,fs,test⟩ := link_pair P r L ka.symm kd.symm ad
  have base := (third_base_levels P r L k h).2
  exact ⟨f,fs,test.mpr (by omega)⟩

theorem third_short_relay_port {b : Fin n} (L : Link (G := G) b) {k a d : Fin 3}
    (ka : k ≠ a) (ad : a ≠ d) (h : Third P r (L.face k) b)
    {p : Face G} (xp : L.nbr a ∈ p.val) (yp : b ∉ p.val) :
    ∃ e : Edge G, sides e = {p,L.face d} ∧ ¬selected P r e :=
  outside_port P r L ka ad.symm h xp yp

/-- At a one-third saddle the two first high corners are linked by
two unused edges and the old selected edge at the third spoke. -/
theorem third_relay_ports {b : Fin n} (L : Link (G := G) b) {k a d : Fin 3}
    (ka : k ≠ a) (kd : k ≠ d) (ad : a ≠ d)
    (h : Third P r (L.face k) b)
    {p q : Face G} (xp : L.nbr a ∈ p.val) (yp : b ∉ p.val)
    (xq : L.nbr d ∈ q.val) (yq : b ∉ q.val) :
    ∃ e f g : Edge G, sides e = {p,L.face d} ∧ ¬selected P r e ∧
      sides f = {L.face a,L.face d} ∧ selected P r f ∧ sides g = {L.face a,q} ∧ ¬selected P r g := by
  obtain ⟨e,es,en⟩ := outside_port P r L ka ad.symm h xp yp
  obtain ⟨g,gs,gn⟩ := outside_port P r L kd ad h xq yq
  obtain ⟨f,fs,fp⟩ := third_relay_base P r L ka kd ad h
  exact ⟨e,f,g,es,en,fs,fp,by simpa [Finset.pair_comm] using gs,gn⟩

/-- At a two-thirds saddle the two first high corners are adjacent
across the unselected edge through the saddle centroid. -/
theorem two_thirds_relay_port {q t : Face G} {b w : Fin n} (h : TwoThirds P r q b w t)
    {i j : Face G} (ij : i ≠ j) (bi : b ∈ i.val) (wi : w ∈ i.val)
    (bj : b ∈ j.val) (wj : w ∈ j.val) :
    ∃ e : Edge G, sides e = {i,j} ∧ ¬selected P r e := by
  obtain ⟨L⟩ := link_exists (G := G) b
  obtain ⟨k,rfl⟩ := L.neighbors w h.across
  obtain ⟨a,rfl⟩ := L.corners i bi
  obtain ⟨d,rfl⟩ := L.corners j bj
  obtain ⟨e,es,test⟩ := link_pair P r L ((neighbor_on_corner L _ _).mp wi)
    ((neighbor_on_corner L _ _).mp wj) (fun eq => ij (congrArg L.face eq))
  obtain ⟨_,k,_,qh,wh⟩ := two_thirds_trace P r h
  have high := fan_black_high P r h.fan b h.fan.2.1 h.fan.1
  have rad := height_of_radius P r h.fan.2.1
  simp [phase,h.fan.1] at rad
  exact ⟨e,es,fun m => test.mp m (by unfold level; omega)⟩

#print axioms third_relay_ports
#print axioms two_thirds_relay_port
end HeZhang.FacialMap.Sphere.Branch222
