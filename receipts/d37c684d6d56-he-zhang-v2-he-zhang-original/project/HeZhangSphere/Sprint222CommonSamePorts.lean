import HeZhangSphere.Branch222SaddlePorts
import HeZhangSphere.Branch222UnitCut

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Branch330 Branch600
open scoped Classical

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem third_corner_height {q : Face G} {u : Fin n} (h : Third P r q u) :
    height P r (corner q) = 6 * level P r u := by
  obtain ⟨x,_,_,tx,_⟩ := two_neighbors (List.mem_toFinset.mp q.property) h.incident
  have hu := (third_side_high P r h tx).1
  have hm := height_mod P r (corner q)
  simp only [phase] at hm
  unfold level
  omega

private theorem two_thirds_corner_height {q t : Face G} {b v : Fin n}
    (h : TwoThirds P r q b v t) :
    height P r (corner q) = 6 * level P r v ∧ P.part v = true := by
  obtain ⟨_,k,_,hq,hv⟩ := two_thirds_trace P r h
  exact ⟨by unfold level; omega, by simp [P.cross _ _ h.across,h.fan.1]⟩

private theorem two_thirds_high_pair {q t i j : Face G} {b v : Fin n}
    (h : TwoThirds P r q b v t) (bi : b ∈ i.val) (vi : v ∈ i.val)
    (bj : b ∈ j.val) (vj : v ∈ j.val) :
    height P r (corner i) = 6 * (level P r v + 1) ∧
      height P r (corner j) = 6 * (level P r v + 1) := by
  have hq := (two_thirds_corner_height P r h).1
  have hi := h.fan.2.2 i bi (fun e => h.outside (e ▸ vi))
  have hj := h.fan.2.2 j bj (fun e => h.outside (e ▸ vj))
  omega

private theorem third_not_neighbor_of_two_thirds {q a t i j : Face G} {u b v : Fin n}
    (one : Third P r q u) (two : TwoThirds P r a b v t)
    (ij : i ≠ j) (bi : b ∈ i.val) (vi : v ∈ i.val)
    (bj : b ∈ j.val) (vj : v ∈ j.val) (same : level P r u = level P r v) :
    u ∉ G.neighbors v := by
  intro uv
  obtain ⟨L⟩ := link_exists (G := G) v
  obtain ⟨k,rfl⟩ := L.neighbors u uv
  obtain ⟨s,rfl⟩ := L.corners i vi
  obtain ⟨d,rfl⟩ := L.corners j vj
  have high := two_thirds_high_pair P r two bi vi bj vj
  have base := third_corner_height P r one
  by_cases sk : s = k
  · have dk : d ≠ k := fun e => ij (congrArg L.face (sk.trans e.symm))
    have flat := one.flat (L.face d) ((neighbor_on_corner L d k).mpr dk)
    omega
  · have flat := one.flat (L.face s) ((neighbor_on_corner L s k).mpr sk)
    omega

/-- The actual centers of two same-band mixed saddles share no primal edge,
including when their residues differ. -/
theorem same_band_mixed_centers_nonadjacent {u v w : Fin n} {p t : Face G}
    (first : MixedPort P r u p w) (second : MixedPort P r v t w)
    (same : level P r u = level P r v) :
    v ∉ G.neighbors u := by
  cases first with
  | third _ _ _ _ one _ _ _ _ =>
    cases second with
    | third _ _ _ _ two _ _ _ _ =>
      intro adj
      have c := P.cross _ _ adj
      simp [one.black,two.black] at c
    | twoThirds two ij bi vi bj vj _ _ =>
      exact fun adj => third_not_neighbor_of_two_thirds P r one two ij bi vi bj vj same (G.symmetric _ _ adj)
  | twoThirds one ij bi vi bj vj _ _ =>
    cases second with
    | third _ _ _ _ two _ _ _ _ =>
      exact third_not_neighbor_of_two_thirds P r two one ij bi vi bj vj same.symm
    | twoThirds two _ _ _ _ _ _ _ =>
      intro adj
      have c := P.cross _ _ adj
      simp [(two_thirds_corner_height P r one).2,(two_thirds_corner_height P r two).2] at c

private theorem not_both_at {u v : Fin n} (ne : u ≠ v) (no : v ∉ G.neighbors u)
    {e : Edge G} (hu : atVertex u e) (hv : atVertex v e) : False := by
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  rcases hu with hu|hu <;> rcases hv with hv|hv
  · exact ne (hu.symm.trans hv)
  · exact no (by simpa only [hu,hv] using adj)
  · exact no (by simpa only [hu,hv] using G.symmetric _ _ adj)
  · exact ne (hu.symm.trans hv)

/-- The two actual center stars contribute disjoint sets of edges to any proposed
shore crossing. The formula also applies after imposing any selected-edge filter. -/
theorem same_band_mixed_center_crossing_count {u v w : Fin n} {p t : Face G}
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (ne : u ≠ v) (same : level P r u = level P r v)
    (s : Face G → Bool) (E : Finset (Edge G)) :
    (E.filter (fun e => (atVertex u e ∨ atVertex v e) ∧
        s (left G e) ≠ s (right G e))).card =
      (E.filter (fun e => atVertex u e ∧ s (left G e) ≠ s (right G e))).card +
      (E.filter (fun e => atVertex v e ∧ s (left G e) ≠ s (right G e))).card := by
  classical
  let A := E.filter (fun e => atVertex u e ∧ s (left G e) ≠ s (right G e))
  let B := E.filter (fun e => atVertex v e ∧ s (left G e) ≠ s (right G e))
  have disjoint : Disjoint A B := by
    refine Finset.disjoint_left.mpr (fun e he he' => ?_)
    exact not_both_at ne (same_band_mixed_centers_nonadjacent P r first.port second.port same)
      (Finset.mem_filter.mp he).2.1 (Finset.mem_filter.mp he').2.1
  have union : E.filter (fun e => (atVertex u e ∨ atVertex v e) ∧
        s (left G e) ≠ s (right G e)) = A ∪ B := by
    ext e
    simp only [A,B,Finset.mem_filter,Finset.mem_union]
    tauto
  rw [union,Finset.card_union_of_disjoint disjoint]

/-- The only old selected edge incident with a one-third saddle is its low
spoke. This identifies the same edge independently of the choices of links. -/
theorem third_center_selected_spoke {u : Fin n} (L : Link (G := G) u) {k : Fin 3}
    (one : Third P r (L.face k) u) (e : Edge G) (he : atVertex u e) :
    selected P r e ↔ e = undirected (dartOf G (L.adjacent k)) := by
  have base := third_base_levels P r L k one
  constructor
  · intro old
    obtain ⟨x,xu,hx,different⟩ := edge_at P r he
    obtain ⟨a,rfl⟩ := L.neighbors x xu
    have ak : a = k := by
      by_contra ne
      have hh := third_side_high P r one ((L.touches k a).mpr (Ne.symm ne))
      have same : level P r u = level P r (L.nbr a) := by
        have hm := height_mod P r (corner (L.face k))
        simp only [phase] at hm
        change height P r (center u) / 6 = height P r (center (L.nbr a)) / 6
        rw [hh.1,hh.2]
        omega
      exact different.mp old same
    subst a
    have ne : u ≠ L.nbr k := fun eq => (G.simple u).2 (by simpa only [←eq] using xu)
    obtain ⟨du,dx⟩ := dart_incident (dartOf G (L.adjacent k))
    exact primal_pair_unique ne he hx du dx
  · intro eq
    subst e
    unfold selected src dst
    rw [edge_pair]
    unfold edge
    split <;> simp only [dartOf] <;> omega

/-- At a two-thirds saddle every incident edge has equal old integer
levels at its endpoints, including the new central relay edge. -/
theorem two_thirds_center_unselected {q t : Face G} {b v : Fin n}
    (two : TwoThirds P r q b v t) {e : Edge G} (he : atVertex v e) :
    ¬ selected P r e := by
  obtain ⟨x,xv,_,selected_iff⟩ := edge_at P r he
  obtain ⟨_,k,_,hq,hv⟩ := two_thirds_trace P r two
  have vw : P.part v = true := by simp [P.cross _ _ two.across,two.fan.1]
  have xb : P.part x = false := by simp [P.cross _ _ xv,vw]
  apply mt selected_iff.mp
  by_cases xt : x ∈ t.val
  · have hr := height_of_radius P r xt
    have hg := centroid_gap r (G.symmetric _ _ xv) xb
    have lo := two.low
    simp [phase,xb] at hr
    unfold level
    omega
  · have bt : b ∈ G.neighbors v := G.symmetric _ _ two.across
    have eq : x = b := next_white_unique two.opposite xv bt xt two.notShared
    subst x
    have hr := height_of_radius P r two.fan.2.1
    have hi := fan_black_high P r two.fan b two.fan.2.1 xb
    simp [phase,xb] at hr
    unfold level
    omega

private theorem mixed_center_old_count {u w : Fin n} {p : Face G}
    (h : MixedPort P r u p w) (s : Face G → Bool) :
    ((Finset.univ : Finset (Edge G)).filter (fun e => selected P r e ∧
      (atVertex u e ∧ s (left G e) ≠ s (right G e)))).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro e he d hd
  obtain ⟨heOld,heAt,_⟩ := (Finset.mem_filter.mp he).2
  obtain ⟨hdOld,hdAt,_⟩ := (Finset.mem_filter.mp hd).2
  cases h with
  | third L _ _ _ one _ _ _ _ =>
    exact ((third_center_selected_spoke P r L one _ heAt).mp heOld).trans
      ((third_center_selected_spoke P r L one _ hdAt).mp hdOld).symm
  | twoThirds two _ _ _ _ _ _ _ =>
    exact (two_thirds_center_unselected P r two heAt heOld).elim

/-- In the same-band shared-peak branch, at most two crossed old selected edges
can be centered at the two fractional saddles. Each center contributes its
unique low spoke if it has residue one-third and that spoke crosses. -/
theorem same_band_mixed_removed_center_bound {u v w : Fin n} {p t : Face G}
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (ne : u ≠ v) (same : level P r u = level P r v)
    (s : Face G → Bool) :
    ((Finset.univ : Finset (Edge G)).filter (fun e => selected P r e ∧
      (atVertex u e ∨ atVertex v e) ∧ s (left G e) ≠ s (right G e))).card ≤ 2 := by
  classical
  let E := (Finset.univ : Finset (Edge G)).filter (selected P r)
  have bound := same_band_mixed_center_crossing_count P r first second ne same s E
  simp only [E,Finset.filter_filter] at bound
  have b₁ := mixed_center_old_count P r first.port s
  have b₂ := mixed_center_old_count P r second.port s
  rw [bound]
  omega

set_option maxHeartbeats 800000 in
/-- In an actual relay-missed cut, all crossed relay edges incident to the
two centers are old removals. They contribute separately and number at most
two in total, even when the missed cut meets both junctions. -/
theorem same_band_missed_center_removals {u v w : Fin n} {p t : Face G}
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (ne : u ≠ v) (same : level P r u = level P r v)
    {f : Fin n → ℚ} {ab bc ca : List (Edge G)}
    (loads : ∀ e, load P f e = load P (Branch600.initial P r) e +
      toggle P r ab e + toggle P r bc e + toggle P r ca e)
    {s : Face G → Bool} {h : ℚ}
    (flat : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      f (src G e) = h ∧ f (dst G e) = h) :
    let E := ab.toFinset ∪ bc.toFinset ∪ ca.toFinset
    let X := fun x : Fin n =>
      E.filter (fun e => atVertex x e ∧ s (left G e) ≠ s (right G e))
    Disjoint (X u) (X v) ∧ (X u ∪ X v).card = (X u).card + (X v).card ∧
      (X u ∪ X v).card ≤ 2 := by
  classical
  dsimp only
  let E := ab.toFinset ∪ bc.toFinset ∪ ca.toFinset
  let X := fun x : Fin n =>
    E.filter (fun e => atVertex x e ∧ s (left G e) ≠ s (right G e))
  have disjoint : Disjoint (X u) (X v) := by
    apply Finset.disjoint_left.mpr
    intro e eu ev
    exact not_both_at ne (same_band_mixed_centers_nonadjacent P r first.port second.port same)
      (Finset.mem_filter.mp eu).2.1 (Finset.mem_filter.mp ev).2.1
  have eq : X u ∪ X v = (Finset.univ : Finset (Edge G)).filter (fun e =>
      selected P r e ∧ (atVertex u e ∨ atVertex v e) ∧
        s (left G e) ≠ s (right G e)) := by
    ext e
    have on_iff (cross : s (left G e) ≠ s (right G e)) :
        e ∈ E ↔ selected P r e := by
      change e ∈ ab.toFinset ∪ bc.toFinset ∪ ca.toFinset ↔ selected P r e
      simpa only [Finset.mem_union,List.mem_toFinset,or_assoc] using
        (relay_crossing P loads flat e cross).symm
    constructor
    · intro inside
      have hit (x : Fin n) (hitX : e ∈ X x) :
          selected P r e ∧ atVertex x e ∧ s (left G e) ≠ s (right G e) := by
        obtain ⟨inE,atX,cross⟩ := Finset.mem_filter.mp hitX
        exact ⟨(on_iff cross).mp inE,atX,cross⟩
      apply Finset.mem_filter.mpr
      rcases Finset.mem_union.mp inside with inside|inside
      · obtain ⟨old,atU,cross⟩ := hit u inside
        exact ⟨Finset.mem_univ _,old,Or.inl atU,cross⟩
      · obtain ⟨old,atV,cross⟩ := hit v inside
        exact ⟨Finset.mem_univ _,old,Or.inr atV,cross⟩
    · intro inside
      obtain ⟨_,old,atCenter,cross⟩ := Finset.mem_filter.mp inside
      have inE := (on_iff cross).mpr old
      rcases atCenter with atU|atV
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨inE,atU,cross⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨inE,atV,cross⟩)
  change Disjoint (X u) (X v) ∧ _ ∧ _
  refine ⟨disjoint,Finset.card_union_of_disjoint disjoint,?_⟩
  rw [eq]
  exact same_band_mixed_removed_center_bound P r first second ne same s

/-- A withdrawn edge centered at a mixed saddle is a non-root color pair. -/
theorem mixed_center_selected_nonroot {u w : Fin n} {p : Face G}
    (m : MixedPort P r u p w) (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {e : Edge G} (eu : atVertex u e) (old : selected P r e) :
    ∀ g ∈ sides e, c g ≠ c r := by
  cases m with
  | @third u w p tip L k a d ka kd ad one _ _ _ _ =>
    obtain ⟨o,os,oOld⟩ := third_relay_base P r L ka kd ad one
    have neq : L.face a ≠ L.face d := fun eq => ad (L.faces eq)
    obtain ⟨e',e'u,e's⟩ := incident_dual_edge (L.incident a) (L.incident d) neq
    have oe' : o = e' := sides_injective (os.trans e's.symm)
    have ou : atVertex u o := oe'.symm ▸ e'u
    have eo := ((third_center_selected_spoke P r L one e eu).mp old).trans
      ((third_center_selected_spoke P r L one o ou).mp oOld).symm
    have col := third_base_color P r one c proper
    intro g ge gc
    have on : g ∈ sides o := eo ▸ ge
    rw [os] at on
    have gEq (j : Fin 3) (hj : g = L.face j) : j = k :=
      L.faces (around_distinct G c proper (L.incident j) one.incident
        ((congrArg c hj).symm.trans (gc.trans col.symm)))
    rcases Finset.mem_insert.mp on with on|on
    · exact ka (gEq _ on).symm
    · exact kd (gEq _ (Finset.mem_singleton.mp on)).symm
  | twoThirds two _ _ _ _ _ _ _ =>
    exact (two_thirds_center_unselected P r two eu old).elim

/-- Old withdrawn spokes of the two same-band junctions have disjoint
primal endpoint sets. In particular a crossed local removal cannot
share even its low endpoint with the other local removal. -/
theorem same_band_mixed_removed_spokes_disjoint {u v w : Fin n} {p t : Face G}
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (ne : u ≠ v) (same : level P r u = level P r v)
    {e d : Edge G} (eu : atVertex u e) (dv : atVertex v d)
    (eOld : selected P r e) (dOld : selected P r d)
    {x : Fin n} (xe : atVertex x e) (xd : atVertex x d) : False := by
  classical
  obtain ⟨c,proper⟩ := face_three_color G
  have nonrootE := mixed_center_selected_nonroot P r first.port c proper eu eOld
  have nonrootD := mixed_center_selected_nonroot P r second.port c proper dv dOld
  obtain ⟨g,xg,gc⟩ := at_color c proper x (c r)
  have leftE : left G e ∈ sides e := by simp [sides]
  have rightE : right G e ∈ sides e := by simp [sides]
  have lc : g ≠ left G e := fun h => nonrootE _ leftE ((congrArg c h).symm.trans gc)
  have rc : g ≠ right G e := fun h => nonrootE _ rightE ((congrArg c h).symm.trans gc)
  have er : left G e ≠ right G e := fun h => proper e (congrArg c h)
  have inc : sides d ⊆ sides e := by
    intro a ad
    rcases triangle_faces xg (endpoints_on_face xe leftE) (endpoints_on_face xe rightE)
        lc rc er (endpoints_on_face xd ad) with rfl|rfl|rfl
    · exact (nonrootD _ ad gc).elim
    · exact leftE
    · exact rightE
  have size (a : Edge G) : (sides a).card = 2 := by
    unfold sides
    exact Finset.card_pair (fun h => proper a (congrArg c h))
  have de := sides_injective (Finset.eq_of_subset_of_card_le inc (by simp [size]))
  exact not_both_at ne (same_band_mixed_centers_nonadjacent P r first.port second.port same)
    eu (de ▸ dv)

#print axioms same_band_mixed_centers_nonadjacent
#print axioms same_band_mixed_center_crossing_count
#print axioms third_center_selected_spoke
#print axioms two_thirds_center_unselected
#print axioms same_band_mixed_removed_center_bound
#print axioms same_band_missed_center_removals
#print axioms mixed_center_selected_nonroot
#print axioms same_band_mixed_removed_spokes_disjoint

end HeZhang.FacialMap.Sphere.Branch222
