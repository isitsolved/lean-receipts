import HeZhangSphere.SixLevel

namespace HeZhang.FacialMap.Sphere.Disk
open Seam Site Fold
variable {n : ℕ} {G : Map n}

private theorem external_neighbor {f : Face G} {v : Fin n} (vf : v ∈ f.val) :
    ∃ u ∈ G.neighbors v, u ∉ f.val := by
  classical
  obtain ⟨a,b,ne,ta,tb⟩ := two_neighbors (List.mem_toFinset.mp f.property) vf
  by_contra! h
  have sub : (G.neighbors v).toFinset ⊆ {a,b} := fun u um => by
    have uv := List.mem_toFinset.mp um
    have t := facial_induced uv vf (h u uv)
    rcases two_rim_options ta tb ne t with rfl|rfl <;> simp
  have le := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup (G.simple v).1,G.cubic] at le
  simp [ne] at le

private theorem root_and_neighbor_outside (P : Bipartition G) (r : Face G) (sq : r.val.length = 4)
    {s k} (pos : 0 < k) {w z : Fin n} (ww : w ∈ lowWhites P r s k)
    (zz : z ∈ lowWhites P r s k) :
    5 ≤ (vertices (fun v => !adjoin (adjoin (highShore P r s k) w) z v)).card := by
  classical
  let R := highShore P r s k
  let T := adjoin (adjoin R w) z
  obtain ⟨wc,_,ws⟩ := (Finset.mem_filter.mp ww).2
  obtain ⟨zc,_,zs⟩ := (Finset.mem_filter.mp zz).2
  have root_disjoint {v : Fin n} (hv : v ∈ r.val) : ¬Strict s (!s r) v := fun h => by
    have no := h r hv; cases t : s r <;> simp [t] at no
  have rootOutside {v : Fin n} (hv : v ∈ r.val) : T v = false := by
    have a : v ≠ w := fun e => root_disjoint hv (e ▸ ws)
    have b : v ≠ z := fun e => root_disjoint hv (e ▸ zs)
    have h := root_disjoint hv
    simp [T,R,adjoin,highShore,highPart,h,a,b]
  have wh := face_whites P r
  obtain ⟨x,xin⟩ := List.exists_mem_of_length_pos (l := r.val.filter P.part) (by omega)
  obtain ⟨xr,xw⟩ := List.mem_filter.mp xin
  obtain ⟨y,yx,yr⟩ := external_neighbor xr
  have yb : P.part y = false := by simp [P.cross _ _ yx,xw]
  have rad := height_of_radius P r xr
  simp only [phase,xw,ite_true,root_height] at rad
  have x0 : level P r x = 0 := by unfold level; omega
  have steps := level_step r (G.symmetric _ _ yx) yb
  have yl : level P r y ≤ k := by omega
  have yw : y ≠ w := fun h => by simp [h,wc] at yb
  have yz : y ≠ z := fun h => by simp [h,zc] at yb
  have yn : T y = false := by simp [T,R,adjoin,highShore,highPart,not_lt_of_ge yl,yw,yz]
  have sub : insert y r.val.toFinset ⊆ vertices (fun v => !T v) := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl|hv
    · simp [vertices,yn]
    · simp [vertices,rootOutside (List.mem_toFinset.mp hv)]
  have card := Finset.card_le_card sub
  rw [Finset.card_insert_of_not_mem (fun h => yr (List.mem_toFinset.mp h)),
    List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp r.property)).1,sq] at card
  exact card

theorem opposite_corner_color (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    {u v : Fin n} (adj : v ∈ G.neighbors u) {p q : Face G}
    (up : u ∈ p.val) (nvp : v ∉ p.val) (vq : v ∈ q.val) (nuq : u ∉ q.val) :
    c p = c q := by
  classical
  obtain ⟨a,b,ab,ua,va,ub,vb⟩ := edge_faces adj
  have pa : c p ≠ c a := fun e => nvp ((around_distinct G c proper up ua e).symm ▸ va)
  have pb : c p ≠ c b := fun e => nvp ((around_distinct G c proper up ub e).symm ▸ vb)
  have qa : c q ≠ c a := fun e => nuq ((around_distinct G c proper vq va e).symm ▸ ua)
  have qb : c q ≠ c b := fun e => nuq ((around_distinct G c proper vq vb e).symm ▸ ub)
  have ca : c a ≠ c b := fun e => ab (around_distinct G c proper ua ub e)
  have third : ∀ a b p q : ZMod 3, a ≠ b → p ≠ a → p ≠ b → q ≠ a → q ≠ b → p = q := by
    intro a b p q ab pa pb qa qb
    fin_cases a <;> fin_cases b <;> fin_cases p <;> fin_cases q <;> first | contradiction | rfl
  exact third _ _ _ _ ca pa pb qa qb

/-- A surviving balanced six-edge level can only enclose a square in the
root color and at the immediately succeeding corner height. -/
theorem cap_of_balanced_six (P : Bipartition G) (r : Face G) (sq : r.val.length = 4)
    {s k} (cut : BoundaryAt s (level P r) k) (zero : charge P s (!s r) = 0) (pos : 0 < k)
    (six : boundaryLength (G := G) (highShore P r s k) = 6)
    (separate : ¬AdjacentSquares G)
    (noThree : ¬∃ S : Fin n → Bool, boundaryLength (G := G) S = 3 ∧ largeShore S ∧
      largeShore (fun v => !S v)) :
    ∃ q : Face G, q.val.length = 4 ∧ height P r (corner q) = 6*(k+1) ∧
      (∀ v, highShore P r s k v = true → v ∈ q.val) ∧
      ∀ c : Face G → ZMod 3, (∀ e : Edge G, c (left G e) ≠ c (right G e)) → c q = c r := by
  classical
  let R := highShore P r s k
  have bound := opposite_charge_bound P r cut
  rw [zero,six] at bound
  obtain ⟨w,ww,z,zz,wz⟩ := Finset.one_lt_card.mp (show 1 < (lowWhites P r s k).card by omega)
  obtain ⟨wc,wk,_⟩ := (Finset.mem_filter.mp ww).2
  obtain ⟨zc,zk,_⟩ := (Finset.mem_filter.mp zz).2
  let S := adjoin R w
  let T := adjoin S z
  have off (v : Fin n) (vk : level P r v = k) : R v = false := by simp [R,highShore,highPart,vk]
  have rW := off w wk
  have rZ := off z zk
  have sZ : S z = false := by simp [S,adjoin,rZ,wz.symm]
  have nd : w ∉ G.neighbors z := fun h => by have j := P.cross _ _ h; simp [wc,zc] at j
  have one := adjoin_perimeter (G := G) R w rW
  have two := adjoin_perimeter (G := G) S z sZ
  change boundaryLength (G := G) S + _ = _ at one
  change boundaryLength (G := G) T + _ = _ at two
  have same : inwardDegree G S z = inwardDegree G R z := adjoin_degree_same nd
  have countS : (vertices S).card = (vertices R).card + 1 := adjoin_vertices rW
  have countT : (vertices T).card = (vertices S).card + 1 := adjoin_vertices sZ
  have outT : 5 ≤ (vertices (fun v => !T v)).card := root_and_neighbor_outside P r sq pos ww zz
  have outS := shore_vertex_count S
  have total := shore_vertex_count T
  have loW : 2 ≤ inwardDegree G R w := ear_has_two_high P r sq cut ww zz wz
  have loZ : 2 ≤ inwardDegree G R z := ear_has_two_high P r sq cut zz ww wz.symm
  have room : 2 ≤ (vertices R).card := loW.trans (Finset.card_le_card (by
    intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hv).2⟩))
  have rootSix : boundaryLength (G := G) R = 6 := six
  have hw : inwardDegree G R w = 2 := by
    have ub := inwardDegree_le (G := G) R w
    by_contra! h
    exact noThree ⟨S,by omega,large_of_card (by omega),large_of_card (by omega)⟩
  have hz : inwardDegree G R z = 2 := by
    have ub := inwardDegree_le (G := G) R z
    by_contra! h
    have aux := adjoin_perimeter (G := G) R z rZ
    have auxN := adjoin_vertices rZ
    have auxAll := shore_vertex_count (adjoin R z)
    exact noThree ⟨adjoin R z,by omega,large_of_card (by omega),large_of_card (by omega)⟩
  have four : boundaryLength (G := G) T = 4 := by omega
  obtain ⟨q,ql,h|h⟩ := square_cap_of_four_of_separation four (by omega) (by omega) separate noThree
  · have points (v : Fin n) (rv : R v = true) : v ∈ q.val := by
      apply List.mem_toFinset.mp
      rw [←h]
      simp [vertices,T,S,adjoin,rv]
    have wq : w ∈ q.val := by
      apply List.mem_toFinset.mp
      rw [←h]
      simp [vertices,T,S,adjoin]
    have pure := (Finset.mem_filter.mp ww).2.2.2
    have heightQ : height P r (corner q) = 6*(k+1) := by
      have low : ¬ height P r (corner q) ≤ 6*k := by
        intro h
        have e := (low_corner_root P r cut h).symm.trans (pure q wq)
        cases z : s r <;> simp [z] at e
      have mod := height_mod P r (center w)
      simp [phase,wc] at mod
      have dist := height_of_radius P r wq
      simp [phase,wc] at dist
      change height P r (center w) / 6 = k at wk
      omega
    refine ⟨q,ql,heightQ,points,fun c proper => ?_⟩
    obtain ⟨p,b,fan,pk,bw,wp⟩ := strict_white_has_fan P r cut wc wk pure
    have bLevel : level P r b = k := by
      have rad := height_of_radius P r fan.2.1
      simp [phase,fan.1] at rad
      have steps := level_step r bw fan.1
      rw [wk] at steps
      unfold level at steps ⊢
      omega
    have bn : b ∉ q.val := by
      intro bq
      have bT : b ∈ vertices T := h.symm ▸ List.mem_toFinset.mpr bq
      have bW : b ≠ w := fun eq => by have hh := fan.1; simp [eq,wc] at hh
      have bZ : b ≠ z := fun eq => by have hh := fan.1; simp [eq,zc] at hh
      simp [vertices,T,S,adjoin,off b bLevel,bW,bZ] at bT
    exact (opposite_corner_color c proper bw fan.2.1 wp wq bn).symm.trans
      (fan_root_color P r c proper fan)
  · rw [h,List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp q.property)).1,ql] at outT
    omega

/-- The original balanced six-edge obstruction cannot occur when each
face class has two actual faces touching the high shore and the square
root is separated from any other square. -/
theorem no_covered_balanced_six (P : Bipartition G) (r : Face G) (sq : r.val.length = 4)
    {s k} (cut : BoundaryAt s (level P r) k) (zero : charge P s (!s r) = 0) (pos : 0 < k)
    (six : boundaryLength (G := G) (highShore P r s k) = 6)
    (separate : ¬AdjacentSquares G)
    (noThree : ¬∃ S : Fin n → Bool, boundaryLength (G := G) S = 3 ∧ largeShore S ∧
      largeShore (fun v => !S v))
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (pair : ∀ X, X = A ∨ X = B ∨ X = C →
      ∃ f ∈ X, ∃ g ∈ X, f ≠ g ∧ (∃ u ∈ f, highShore P r s k u = true) ∧
        ∃ v ∈ g, highShore P r s k v = true) : False := by
  obtain ⟨q,_,_,inside,_⟩ := cap_of_balanced_six P r sq cut zero pos six separate noThree
  have some := part.mem_iff.mpr (List.mem_toFinset.mp q.property)
  have gate (X : List (List (Fin n))) (cov : CoversOnce X)
      (isX : X = A ∨ X = B ∨ X = C) (qx : q.val ∈ X) : False := by
    obtain ⟨f,fx,g,gx,fg,⟨u,uf,ru⟩,⟨v,vg,rv⟩⟩ := pair X isX
    have fq := common_vertex_unique (cover_separates cov) fx qx uf (inside _ ru)
    have gq := common_vertex_unique (cover_separates cov) gx qx vg (inside _ rv)
    exact fg (fq.trans gq.symm)
  rcases List.mem_append.mp some with ab|c
  · rcases List.mem_append.mp ab with a|b
    · exact gate A ac (Or.inl rfl) a
    · exact gate B bc (Or.inr (Or.inl rfl)) b
  · exact gate C cc (Or.inr (Or.inr rfl)) c

end HeZhang.FacialMap.Sphere.Disk
#print axioms HeZhang.FacialMap.Sphere.Disk.no_covered_balanced_six
#print axioms HeZhang.FacialMap.Sphere.Disk.cap_of_balanced_six
