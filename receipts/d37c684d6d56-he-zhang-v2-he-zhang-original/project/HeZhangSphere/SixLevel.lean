import HeZhangSphere.CutVertex
import HeZhangSphere.ShortBoundary

namespace HeZhang.FacialMap.Sphere.Disk
open Seam Site Fold
variable {n : ℕ} {G : Map n}

theorem low_neighbor_fan (P : Bipartition G) (r : Face G) {s k}
    (cut : BoundaryAt s (level P r) k) {w b : Fin n}
    (white : P.part w = true) (wk : level P r w = k) (pure : Strict s (!s r) w)
    (adj : w ∈ G.neighbors b) (kb : level P r b = k) :
    ∃ q : Face G, Fan P r q b ∧ height P r (corner q) = 6*k ∧ w ∉ q.val := by
  have black : P.part b = false := by
    have h := P.cross _ _ adj
    cases c : P.part b <;> simp_all
  have bheight : height P r (center b) = 6*k+2 := by
    have h := height_mod P r (center b)
    simp [phase,black] at h
    unfold level at kb
    omega
  have whigh (f : Face G) (wf : w ∈ f.val) : height P r (corner f) = 6*k+6 := by
    have lo : ¬ height P r (corner f) ≤ 6*k := by
      intro le
      have e := (low_corner_root P r cut le).symm.trans (pure f wf)
      cases q : s r <;> simp [q] at e
    have h := height_mod P r (center w)
    simp [phase,white] at h
    have dist := height_of_radius P r wf
    simp [phase,white] at dist
    unfold level at wk
    omega
  obtain ⟨q,qb,ht⟩ := black_has_low_corner P r black
  have qh : height P r (corner q) = 6*k := by omega
  have no : w ∉ q.val := fun wf => by have e := whigh q wf; omega
  exact ⟨q,⟨black,qb,fun f bf fq => by
    rw [qh]
    exact whigh f (other_corners_shared adj qb no bf fq)⟩,qh,no⟩

/-- If both outgoing root fans give different low ears at the same level,
each ear has exactly one possible low black neighbor. -/
theorem low_neighbors_unique_with_two_ears (P : Bipartition G) (r : Face G)
    (square : r.val.length = 4) {s k} (cut : BoundaryAt s (level P r) k)
    {w z : Fin n} (ww : w ∈ lowWhites P r s k) (zz : z ∈ lowWhites P r s k) (wz : w ≠ z) :
    ∀ {u v : Fin n}, w ∈ G.neighbors u → w ∈ G.neighbors v →
      level P r u = k → level P r v = k → u = v := by
  classical
  obtain ⟨u₀,v₀,arms⟩ := square_root_two_fans P r square k
  obtain ⟨wc,wk,ws⟩ := (Finset.mem_filter.mp ww).2
  obtain ⟨zc,zk,zs⟩ := (Finset.mem_filter.mp zz).2
  obtain ⟨q,b,fa,qk,bz,zq⟩ := strict_white_has_fan P r cut zc zk zs
  intro u v wu wv uk vk
  obtain ⟨p,fb,pk,wp⟩ := low_neighbor_fan P r cut wc wk ws wu uk
  obtain ⟨t,fc,tk,wt⟩ := low_neighbor_fan P r cut wc wk ws wv vk
  have conflict {i : Fin n} (bz' : Arm P r i k q b) {m : Face G} {o : Fin n}
      (wo : w ∈ G.neighbors o) (wm : w ∉ m.val) (ow : Arm P r i k m o) : False := by
    obtain ⟨rfl,rfl⟩ := bz'.deterministic P r ow
    exact wz (next_white_unique fa.2.1 wo bz wm zq)
  rcases arms _ _ fa qk with left|right
  · have uA := (arms _ _ fb pk).resolve_left (conflict left wu wp)
    have vA := (arms _ _ fc tk).resolve_left (conflict left wv wt)
    exact (uA.deterministic P r vA).2
  · have uA := (arms _ _ fb pk).resolve_right (conflict right wu wp)
    have vA := (arms _ _ fc tk).resolve_right (conflict right wv wt)
    exact (uA.deterministic P r vA).2

theorem ear_has_two_high (P : Bipartition G) (r : Face G) (sq : r.val.length = 4)
    {s k} (cut : BoundaryAt s (level P r) k)
    {w z : Fin n} (ww : w ∈ lowWhites P r s k) (zz : z ∈ lowWhites P r s k) (ne : w ≠ z) :
    2 ≤ inwardDegree G (highShore P r s k) w := by
  classical
  obtain ⟨white,wk,pure⟩ := (Finset.mem_filter.mp ww).2
  let N := (G.neighbors w).toFinset
  let H := N.filter (fun u => k < level P r u)
  have count : N.card = 3 := (List.toFinset_card_of_nodup (G.simple w).1).trans (G.cubic w)
  have comp := Finset.filter_card_add_filter_neg_card_eq_card (s := N) (fun u => k < level P r u)
  let L := N.filter (fun u => ¬k < level P r u)
  have bound : L.card ≤ 1 := by
    by_contra! h
    obtain ⟨u,ul,v,vl,uv⟩ := Finset.one_lt_card.mp h
    have get {u : Fin n} (ul : u ∈ L) : w ∈ G.neighbors u ∧ level P r u = k := by
      obtain ⟨nm,no⟩ := Finset.mem_filter.mp ul
      have a := G.symmetric _ _ (List.mem_toFinset.mp nm)
      have black : P.part u = false := by simp [P.cross _ _ (List.mem_toFinset.mp nm),white]
      have levels := level_step r a black
      change level P r w = k at wk
      change ¬k < level P r u at no
      exact ⟨a,by omega⟩
    exact uv (low_neighbors_unique_with_two_ears P r sq cut ww zz ne (get ul).1 (get vl).1 (get ul).2 (get vl).2)
  have union : H.card + L.card = 3 := comp.trans count
  have sub : H ⊆ (G.neighbors w).toFinset.filter (fun u => highShore P r s k u) := by
    intro u hu
    obtain ⟨adj,gt⟩ := Finset.mem_filter.mp hu
    obtain ⟨f,_,_,uf,wf,_,_⟩ := edge_faces (G.symmetric _ _ (List.mem_toFinset.mp adj))
    have prop : Strict s (!s r) u := fun g ug =>
      (strict_off_level cut gt.ne' (f := f) uf g ug).trans (pure f wf)
    exact Finset.mem_filter.mpr ⟨adj,show highShore P r s k u = true from decide_eq_true ⟨gt,prop⟩⟩
  have le := Finset.card_le_card sub
  change H.card ≤ inwardDegree G (highShore P r s k) w at le
  omega

theorem no_balanced_six_of_separation (P : Bipartition G) (r : Face G) (sq : r.val.length = 4)
    {s k} (cut : BoundaryAt s (level P r) k) (zero : charge P s (!s r) = 0)
    (six : boundaryLength (G := G) (highShore P r s k) = 6)
    (inside : 3 ≤ (vertices (highShore P r s k)).card)
    (outside : 7 ≤ (vertices (fun v => !highShore P r s k v)).card)
    (separate : ¬AdjacentSquares G)
    (noThree : ¬∃ S : Fin n → Bool, boundaryLength (G := G) S = 3 ∧ largeShore S ∧
      largeShore (fun v => !S v)) : False := by
  classical
  have bound := opposite_charge_bound P r cut
  rw [zero,six] at bound
  have many : 1 < (lowWhites P r s k).card := by omega
  obtain ⟨w,ww,z,zz,wz⟩ := Finset.one_lt_card.mp many
  obtain ⟨wc,wk,_⟩ := (Finset.mem_filter.mp ww).2
  obtain ⟨zc,zk,_⟩ := (Finset.mem_filter.mp zz).2
  have off (v : Fin n) (vk : level P r v = k) : highShore P r s k v = false := by
    classical
    simp [highShore,highPart,vk]
  have nonadj : w ∉ G.neighbors z := fun adj => by have cross := P.cross _ _ adj; simp [wc,zc] at cross
  exact no_six_with_two_outer_vertices six wz nonadj (off w wk) (off z zk)
    (ear_has_two_high P r sq cut ww zz wz) (ear_has_two_high P r sq cut zz ww wz.symm)
    inside outside separate noThree

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.no_balanced_six_of_separation
