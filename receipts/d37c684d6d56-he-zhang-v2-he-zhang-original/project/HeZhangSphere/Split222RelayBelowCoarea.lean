import HeZhangSphere.Branch222RelayPlateau
import HeZhangSphere.ParallelLevelCountsCoarea

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Seam Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem link_sides {x : Fin n} (L : Link (G := G) x) (j : Fin 3) :
    sides (undirected (dartOf G (L.adjacent j))) = {L.face (j+1),L.face (j+2)} := by
  classical
  let d := dartOf G (L.adjacent j)
  rw [dart_sides]
  have owner {i} (t : i ≠ j) :
      faceOf G d = L.face i ∨ faceOf G (reverseDart G d) = L.face i :=
    ((L.touches i j).mpr t).imp ((faceOf_eq G).mpr) ((faceOf_eq G).mpr)
  have ne : L.face (j+1) ≠ L.face (j+2) :=
    fun e => (by decide : ∀ j : Fin 3, j+1 ≠ j+2) j (L.faces e)
  rcases owner ((by decide : ∀ j : Fin 3, j+1 ≠ j) j) with a|a <;>
    rcases owner ((by decide : ∀ j : Fin 3, j+2 ≠ j) j) with b|b
  · exact False.elim (ne (a.symm.trans b))
  · change {faceOf G d,faceOf G (reverseDart G d)} = _
    rw [a,b]
  · change {faceOf G d,faceOf G (reverseDart G d)} = _
    rw [a,b,Finset.pair_comm]
  · exact False.elim (ne (a.symm.trans b))

private theorem sum_incident_edges {x : Fin n} (L : Link (G := G) x) (weight : Edge G → ℤ) :
    (∑ e : Edge G, if atVertex x e then weight e else 0) =
      ∑ j : Fin 3, weight (undirected (dartOf G (L.adjacent j))) := by
  classical
  let S := (Finset.univ : Finset (Edge G)).filter (atVertex x)
  let spoke (j : Fin 3) : ↥S := ⟨undirected (dartOf G (L.adjacent j)),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(dart_incident _).1⟩⟩
  have inj : Function.Injective spoke := by
    intro i j eq
    apply L.nbrs
    have E := congrArg (fun k : ↥S => k.val.val.val) eq
    change (undirected (dartOf G (L.adjacent i))).val.val =
      (undirected (dartOf G (L.adjacent j))).val.val at E
    rw [edge_pair,edge_pair] at E
    change edge x (L.nbr i) = edge x (L.nbr j) at E
    unfold edge at E
    split at E <;> split at E <;> simp_all
  have surj : Function.Surjective spoke := by
    intro e
    rcases (Finset.mem_filter.mp e.property).2 with source|target
    · have adj : dst G e.val ∈ G.neighbors x := by
        rw [← source]
        exact adjacent G e.val.val
      obtain ⟨j,hj⟩ := L.neighbors _ adj
      have ne : x ≠ dst G e.val := by
        rw [← source]
        exact ne_of_lt e.val.property
      have endAt : atVertex (L.nbr j) (spoke j).val :=
        (dart_incident (dartOf G (L.adjacent j))).2
      rw [hj] at endAt
      exact ⟨j,Subtype.ext
        (primal_pair_unique ne (dart_incident _).1 endAt (Or.inl source) (Or.inr rfl))⟩
    · have adj : src G e.val ∈ G.neighbors x := by
        rw [← target]
        exact G.symmetric _ _ (adjacent G e.val.val)
      obtain ⟨j,hj⟩ := L.neighbors _ adj
      have ne : x ≠ src G e.val := by
        rw [← target]
        exact ne_of_gt e.val.property
      have endAt : atVertex (L.nbr j) (spoke j).val :=
        (dart_incident (dartOf G (L.adjacent j))).2
      rw [hj] at endAt
      exact ⟨j,Subtype.ext
        (primal_pair_unique ne (dart_incident _).1 endAt (Or.inr target) (Or.inl rfl))⟩
  let E := Equiv.ofBijective spoke ⟨inj,surj⟩
  rw [←Finset.sum_filter,←Finset.sum_coe_sort S]
  exact (E.sum_comp (fun e => weight e.val)).symm

private def ringWeight (a b : Fin 3) : ℤ :=
  if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then 1
  else if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then -1 else 0

private theorem ringWeight_comm (a b : Fin 3) : ringWeight a b = ringWeight b a := by
  revert a b
  decide

private theorem ringWeight_table (f : Fin 3 → Fin 3) :
    (∑ j : Fin 3, ringWeight (f (j+1)) (f (j+2))) ≤
      (if (∀ i, f i ≠ 0) ∧ (∃ i, f i = 1) then 2 else 0) ∧
    ((∃ i, f i = 2) → (∑ j : Fin 3, ringWeight (f (j+1)) (f (j+2))) =
      (if (∀ i, f i ≠ 0) ∧ (∃ i, f i = 1) then 2 else 0)) ∧
    ((∀ i, f i ≠ 2) → (∃ i, f i = 1) →
      (∑ j : Fin 3, ringWeight (f (j+1)) (f (j+2))) <
        (if (∀ i, f i ≠ 0) ∧ (∃ i, f i = 1) then 2 else 0)) := by
  revert f
  decide

private noncomputable def ringLabel (s : Face G → Bool) (k : ℕ) (g : Face G) : Fin 3 :=
  if 6*k < height P r (corner g) then 2 else if s g = s r then 0 else 1

theorem lower_relay_corner_height_ge_layer {k : ℕ} {x : Fin n} {g : Face G}
    (lev : level P r x = k) (xg : x ∈ g.val) :
    6*k ≤ height P r (corner g) := by
  have res := height_mod P r (center x)
  have rad := height_of_radius P r xg
  unfold level at lev
  cases col : P.part x <;> simp [phase,col] at res rad <;> omega

private theorem weight_from_sides (l : Face G → Fin 3) {e : Edge G} {a b : Face G}
    (ends : sides e = {a,b}) :
    ringWeight (l (left G e)) (l (right G e)) = ringWeight (l a) (l b) := by
  obtain ⟨c,proper⟩ := face_three_color G
  have ne : left G e ≠ right G e := fun eq => proper e (congrArg c eq)
  have hl : left G e ∈ sides e := by simp [sides]
  have hr : right G e ∈ sides e := by simp [sides]
  rw [ends] at hl hr
  simp only [Finset.mem_insert,Finset.mem_singleton] at hl hr
  rcases hl with h|h <;> rcases hr with j|j
  · exact False.elim (ne (h.trans j.symm))
  · simp [h,j]
  · simp [h,j,ringWeight_comm]
  · exact False.elim (ne (h.trans j.symm))

open Classical in
private theorem local_ring_weight {s : Face G → Bool} {k : ℕ}
    (above : ∀ g : Face G, 6*k < height P r (corner g) → s g = !s r)
    {x : Fin n} (lev : level P r x = k) :
    let l := ringLabel P r s k
    let weighted := ∑ e : Edge G, if atVertex x e then ringWeight (l (left G e)) (l (right G e)) else 0
    let lost := Strict s (!s r) x ∧ ∃ g : Face G, x ∈ g.val ∧ height P r (corner g) = 6*k
    weighted ≤ (if lost then 2 else 0) ∧
      ((∃ g : Face G, x ∈ g.val ∧ 6*k < height P r (corner g)) →
        weighted = (if lost then 2 else 0)) ∧
      ((∀ g : Face G, x ∈ g.val → height P r (corner g) = 6*k) →
        (∃ g : Face G, x ∈ g.val ∧ s g = !s r) → weighted < (if lost then 2 else 0)) := by
  classical
  dsimp only
  obtain ⟨L⟩ := link_exists (G := G) x
  let l := ringLabel P r s k
  let f (i : Fin 3) := l (L.face i)
  have label {g : Face G} (xg : x ∈ g.val) :
      (l g ≠ 0 ↔ s g = !s r) ∧ (l g = 1 ↔ height P r (corner g) = 6*k ∧ s g = !s r) := by
    have ge := lower_relay_corner_height_ge_layer P r lev xg
    by_cases high : 6*k < height P r (corner g)
    · simp [l,ringLabel,high,above g high,show height P r (corner g) ≠ 6*k by omega]
    · cases hs : s r <;> cases hg : s g <;>
        simp [l,ringLabel,high,hs,hg,show height P r (corner g) = 6*k by omega]
  have strict : (∀ i, f i ≠ 0) ↔ Strict s (!s r) x := by
    constructor
    · intro h g xg
      obtain ⟨i,ig⟩ := L.corners g xg
      exact (label xg).1.mp (ig ▸ h i)
    · intro h i
      exact (label (L.incident i)).1.mpr (h _ (L.incident i))
  have lost : ((∀ i, f i ≠ 0) ∧ (∃ i, f i = 1)) ↔
      Strict s (!s r) x ∧ ∃ g : Face G, x ∈ g.val ∧ height P r (corner g) = 6*k := by
    rw [strict]
    constructor
    · rintro ⟨pure,i,hi⟩
      exact ⟨pure,_,L.incident i,((label (L.incident i)).2.mp hi).1⟩
    · rintro ⟨pure,g,xg,gh⟩
      obtain ⟨i,ig⟩ := L.corners g xg
      refine ⟨pure,i,?_⟩
      simpa only [f,ig] using (label xg).2.mpr ⟨gh,pure g xg⟩
  change (∑ e : Edge G, if atVertex x e then ringWeight (l (left G e)) (l (right G e)) else 0) ≤ _ ∧ _
  rw [sum_incident_edges L]
  have edges (j : Fin 3) :
      ringWeight (l (left G (undirected (dartOf G (L.adjacent j)))))
        (l (right G (undirected (dartOf G (L.adjacent j))))) = ringWeight (f (j+1)) (f (j+2)) :=
    weight_from_sides l (link_sides L j)
  simp_rw [edges]
  have table := ringWeight_table f
  simp only [lost] at table
  refine ⟨table.1,?_,?_⟩
  · rintro ⟨g,xg,high⟩
    apply table.2.1
    obtain ⟨i,ig⟩ := L.corners g xg
    exact ⟨i,by simp [f,l,ringLabel,ig,high]⟩
  · intro flat
    rintro ⟨g,xg,sg⟩
    apply table.2.2
    · intro i
      simp [f,l,ringLabel,flat _ (L.incident i)]
      split <;> decide
    · obtain ⟨i,ig⟩ := L.corners g xg
      refine ⟨i,?_⟩
      simpa only [f,ig] using (label xg).2.mpr ⟨flat _ xg,sg⟩

private theorem corner_upper_level {k : ℕ} {x : Fin n} {q : Face G}
    (inc : x ∈ q.val) (h : height P r (corner q) ≤ 6*k) : level P r x ≤ k := by
  have rad := height_of_radius P r inc
  unfold level
  cases col : P.part x <;> simp [phase,col] at rad <;> omega

private theorem corner_lower_level {k : ℕ} {x : Fin n} {q : Face G}
    (inc : x ∈ q.val) (h : 6*k < height P r (corner q)) : k ≤ level P r x := by
  have rad := height_of_radius P r inc
  have hm := height_mod P r (corner q)
  simp [phase] at hm
  unfold level
  cases col : P.part x <;> simp [phase,col] at rad <;> omega

private theorem ring_label_one {s : Face G → Bool} {k : ℕ} {g : Face G}
    (h : ringLabel P r s k g = 1) : height P r (corner g) ≤ 6*k ∧ s g ≠ s r := by
  unfold ringLabel at h
  split at h
  · contradiction
  · rename_i low
    split at h
    · contradiction
    · exact ⟨Nat.le_of_not_gt low,by assumption⟩

private theorem ring_label_zero {s : Face G → Bool} {k : ℕ} {g : Face G}
    (h : ringLabel P r s k g = 0) : s g = s r := by
  unfold ringLabel at h
  split at h
  · contradiction
  · split at h
    · assumption
    · contradiction

private theorem ring_label_two {s : Face G → Bool} {k : ℕ} {g : Face G}
    (h : ringLabel P r s k g = 2) : 6*k < height P r (corner g) := by
  unfold ringLabel at h
  split at h
  · assumption
  · split at h <;> contradiction

private theorem ring_edge_weight (s : Face G → Bool) (k : ℕ) (e : Edge G) :
    let l := ringLabel P r s k
    let a := src G e
    let b := dst G e
    ((if level P r a = k then spin P a else 0) + (if level P r b = k then spin P b else 0)) *
        ringWeight (l (left G e)) (l (right G e)) ≥
      -(if s (left G e) ≠ s (right G e) ∧ selected P r e ∧ oldEdgeLayer P r e = k then 1 else 0) := by
  classical
  dsimp only
  let a := src G e
  let b := dst G e
  let f := left G e
  let g := right G e
  let l := ringLabel P r s k
  have adj : b ∈ G.neighbors a := adjacent G e.val
  have flip := P.cross _ _ adj
  have opp : spin P a + spin P b = 0 := by cases c : P.part a <;> simp [spin,c,flip]
  obtain ⟨af,bf⟩ := side_contains (show f ∈ sides e by simp [f,sides])
  obtain ⟨ag,bg⟩ := side_contains (show g ∈ sides e by simp [g,sides])
  have low {q : Face G} (aq : a ∈ q.val) (bq : b ∈ q.val) (h : l q = 1) :
      level P r a ≤ k ∧ level P r b ≤ k :=
    ⟨corner_upper_level P r aq (ring_label_one P r h).1,
      corner_upper_level P r bq (ring_label_one P r h).1⟩
  have high {q : Face G} (aq : a ∈ q.val) (bq : b ∈ q.val) (h : l q = 2) :
      k ≤ level P r a ∧ k ≤ level P r b :=
    ⟨corner_lower_level P r aq (ring_label_two P r h),
      corner_lower_level P r bq (ring_label_two P r h)⟩
  change ((if level P r a = k then spin P a else 0) + (if level P r b = k then spin P b else 0)) *
    ringWeight (l f) (l g) ≥ -(if s f ≠ s g ∧ selected P r e ∧ oldEdgeLayer P r e = k then 1 else 0)
  by_cases plus : (l f = 1 ∧ l g = 2) ∨ (l f = 2 ∧ l g = 1)
  · have ⟨ale,ble,age,bge⟩ : level P r a ≤ k ∧ level P r b ≤ k ∧
        k ≤ level P r a ∧ k ≤ level P r b := by
      rcases plus with ⟨lf,rg⟩|⟨lf,rg⟩
      · exact ⟨(low af bf lf).1,(low af bf lf).2,high ag bg rg⟩
      · exact ⟨(low ag bg rg).1,(low ag bg rg).2,high af bf lf⟩
    rw [ringWeight,if_pos plus]
    simp only [show level P r a = k by omega,show level P r b = k by omega,if_true,opp,mul_one]
    split <;> decide
  · rw [ringWeight,if_neg plus]
    by_cases neg : (l f = 0 ∧ l g = 1) ∨ (l f = 1 ∧ l g = 0)
    · rw [if_pos neg]
      have ⟨ale,ble,cross⟩ : level P r a ≤ k ∧ level P r b ≤ k ∧ s f ≠ s g := by
        rcases neg with ⟨lf,rg⟩|⟨lf,rg⟩
        · exact ⟨(low ag bg rg).1,(low ag bg rg).2,fun eq =>
            (ring_label_one P r rg).2 (eq.symm.trans (ring_label_zero P r lf))⟩
        · exact ⟨(low af bf lf).1,(low af bf lf).2,fun eq =>
            (ring_label_one P r lf).2 (eq.trans (ring_label_zero P r rg))⟩
      by_cases ak : level P r a = k <;> by_cases bk : level P r b = k
      · simp only [ak,bk,if_true,opp,zero_mul]
        split <;> decide
      · have hit : s f ≠ s g ∧ selected P r e ∧ oldEdgeLayer P r e = k :=
          ⟨cross,by change level P r a ≠ level P r b; omega,
            by change max (level P r a) (level P r b) = k; omega⟩
        simp only [ak,bk,if_true,if_false,add_zero,if_pos hit]
        cases c : P.part a <;> simp [spin,c]
      · have hit : s f ≠ s g ∧ selected P r e ∧ oldEdgeLayer P r e = k :=
          ⟨cross,by change level P r a ≠ level P r b; omega,
            by change max (level P r a) (level P r b) = k; omega⟩
        simp only [ak,bk,if_true,if_false,zero_add,if_pos hit]
        cases c : P.part b <;> simp [spin,c]
      · simp only [ak,bk,if_false,add_zero,zero_mul]
        split <;> decide
    · rw [if_neg neg,mul_zero]
      split <;> decide

open Classical in
/-- The two original cuts through the lower ring can account for at most
one more lost white than lost black. The count uses only actual edges
and the three incident faces at each vertex. -/
theorem lower_relay_lost_white_excess
    {s : Face G → Bool} {k : ℕ}
    (above : ∀ g : Face G, 6*k < height P r (corner g) → s g = !s r)
    (noWhitePeak : ∀ x, P.part x = true → level P r x = k →
      ∃ g : Face G, x ∈ g.val ∧ 6*k < height P r (corner g))
    {a d : Edge G} (crossings : ∀ e : Edge G,
      (s (left G e) ≠ s (right G e) ∧ selected P r e ∧ oldEdgeLayer P r e = k) ↔ e = a ∨ e = d) :
    let lost (x : Fin n) := Strict s (!s r) x ∧ ∃ g : Face G, x ∈ g.val ∧ height P r (corner g) = 6*k
    let W := Finset.univ.filter (fun x => P.part x = true ∧ level P r x = k ∧ lost x)
    let B := Finset.univ.filter (fun x => P.part x = false ∧ level P r x = k ∧ lost x)
    W.card ≤ B.card+1 ∧
      ((∃ x, x ∈ flatBlackTriangles P r k ∧ ∃ g : Face G, x ∈ g.val ∧ s g = !s r) →
        W.card ≤ B.card) := by
  classical
  dsimp only
  let lost (x : Fin n) := Strict s (!s r) x ∧ ∃ g : Face G, x ∈ g.val ∧ height P r (corner g) = 6*k
  let W := Finset.univ.filter (fun x => P.part x = true ∧ level P r x = k ∧ lost x)
  let B := Finset.univ.filter (fun x => P.part x = false ∧ level P r x = k ∧ lost x)
  let l := ringLabel P r s k
  let weight (e : Edge G) := ringWeight (l (left G e)) (l (right G e))
  let spinK (x : Fin n) := if level P r x = k then spin P x else 0
  let hit (e : Edge G) := s (left G e) ≠ s (right G e) ∧ selected P r e ∧ oldEdgeLayer P r e = k
  let D (x : Fin n) (e : Edge G) : ℤ := if atVertex x e then spinK x * weight e else 0
  have localBound (x : Fin n) :
      (∑ e : Edge G, D x e) ≤ (if x ∈ B then 2 else 0) - (if x ∈ W then 2 else 0) := by
    by_cases lev : level P r x = k
    · have key := local_ring_weight P r above lev
      change (∑ e : Edge G, if atVertex x e then weight e else 0) ≤ (if lost x then 2 else 0) ∧ _ at key
      have scale : (∑ e : Edge G, D x e) =
          spinK x * (∑ e : Edge G, if atVertex x e then weight e else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        by_cases h : atVertex x e <;> simp [D,h]
      rw [scale]
      cases col : P.part x
      · simpa [W,B,spinK,lev,spin,col] using key.1
      · have eq := key.2.1 (noWhitePeak x col lev)
        change (∑ e : Edge G, if atVertex x e then weight e else 0) = (if lost x then 2 else 0) at eq
        by_cases h : lost x <;> simp [W,B,spinK,lev,spin,col,eq,h]
    · simp [D,W,B,spinK,lev]
  have upper := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun x _ => localBound x)
  simp only [Finset.sum_sub_distrib,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at upper
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter] at upper
  change (∑ x : Fin n, ∑ e : Edge G, D x e) ≤ (B.card : ℤ)*2 - (W.card : ℤ)*2 at upper
  have edgeBound (e : Edge G) : -(if hit e then 1 else 0) ≤ ∑ x : Fin n, D x e := by
    have ne : src G e ≠ dst G e := ne_of_lt e.property
    have term (x : Fin n) :
        D x e = (if x = src G e then spinK x * weight e else 0) +
          (if x = dst G e then spinK x * weight e else 0) := by
      have hs' : (src G e = x) ↔ (x = src G e) := eq_comm
      have hd' : (dst G e = x) ↔ (x = dst G e) := eq_comm
      by_cases hs : x = src G e <;> by_cases hd : x = dst G e <;>
        simp [D,atVertex,hs',hd',hs,hd,ne,Ne.symm ne]
    simp_rw [term]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,←add_mul]
    exact ring_edge_weight P r s k e
  have lower := Finset.sum_le_sum (s := (Finset.univ : Finset (Edge G))) (fun e _ => edgeBound e)
  rw [Finset.sum_neg_distrib,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at lower
  rw [Finset.sum_comm] at upper
  have sub : (Finset.univ.filter hit) ⊆ ({a,d} : Finset (Edge G)) := by
    intro e he
    simpa only [Finset.mem_insert,Finset.mem_singleton] using (crossings e).mp (Finset.mem_filter.mp he).2
  have count := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  rw [Finset.card_singleton] at count
  change -(((Finset.univ.filter hit).card : ℕ) : ℤ) ≤ _ at lower
  change W.card ≤ B.card+1 ∧ _
  refine ⟨by omega,?_⟩
  rintro ⟨x,xflat,g,xg,side⟩
  obtain ⟨black,flat⟩ := (mem_flatBlackTriangles P r).mp xflat
  have lev : level P r x = k := by
    obtain ⟨q,xq,height⟩ := black_has_low_corner P r black
    rw [flat q xq] at height
    unfold level
    omega
  have strict := (local_ring_weight P r above lev).2.2 flat ⟨g,xg,side⟩
  change (∑ e : Edge G, if atVertex x e then weight e else 0) < (if lost x then 2 else 0) at strict
  have xgap : (∑ e : Edge G, D x e) < (if x ∈ B then 2 else 0) - (if x ∈ W then 2 else 0) := by
    simpa [D,B,W,spinK,lev,spin,black] using strict
  have upper' := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin n))) (fun y _ => localBound y)
    ⟨x,Finset.mem_univ _,xgap⟩
  simp only [Finset.sum_sub_distrib,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,
    Finset.filter_mem_eq_inter,Finset.univ_inter] at upper'
  change (∑ x : Fin n, ∑ e : Edge G, D x e) < (B.card : ℤ)*2 - (W.card : ℤ)*2 at upper'
  rw [Finset.sum_comm] at upper'
  change W.card ≤ B.card
  omega

/-- Combined with the exact matching partition, the signed loss bound
leaves at most nine edges in the full upper old threshold. More
precisely its perimeter is bounded by three times one plus the number
of old ears. -/
theorem lower_relay_full_width_le_ear_budget {s : Face G → Bool} {k : ℕ}
    (above : ∀ g : Face G, 6*k < height P r (corner g) → s g = !s r)
    (pureLevel : ∀ x, Strict s (!s r) x → k ≤ level P r x)
    (noWhitePeak : ∀ x, P.part x = true → level P r x = k →
      ∃ g : Face G, x ∈ g.val ∧ 6*k < height P r (corner g))
    (M : Perfect G) (paired : ∀ x, Strict s (!s r) x → Strict s (!s r) (M.mate x))
    {a d : Edge G} (crossings : ∀ e : Edge G,
      (s (left G e) ≠ s (right G e) ∧ selected P r e ∧ oldEdgeLayer P r e = k) ↔ e = a ∨ e = d) :
    let width := boundaryLength (G := G) (fun x => decide (k < level P r x))
    width ≤ 3*((fullEars P r (k+1)).card+1) ∧
      ((∃ x, x ∈ flatBlackTriangles P r k ∧ ∃ g : Face G, x ∈ g.val ∧ s g = !s r) →
        width ≤ 3*(fullEars P r (k+1)).card) := by
  classical
  let W := plateauWhites P (level P r) s (!s r) k
  let B := Finset.univ.filter (fun x : Fin n => P.part x = false ∧ level P r x = k ∧ Strict s (!s r) x)
  let lost (x : Fin n) := Strict s (!s r) x ∧ ∃ g : Face G, x ∈ g.val ∧ height P r (corner g) = 6*k
  let Wlost := Finset.univ.filter (fun x => P.part x = true ∧ level P r x = k ∧ lost x)
  let Blost := Finset.univ.filter (fun x => P.part x = false ∧ level P r x = k ∧ lost x)
  obtain ⟨bound,strictBound⟩ := lower_relay_lost_white_excess P r above noWhitePeak crossings
  change Wlost.card ≤ Blost.card+1 at bound
  have bsub : Blost ⊆ B := by
    intro x hx
    obtain ⟨black,lev,pure,_⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,black,lev,pure⟩
  have wsub : W ⊆ Wlost ∪ fullEars P r (k+1) := by
    intro x hx
    obtain ⟨white,lev,pure⟩ := (Finset.mem_filter.mp hx).2
    by_cases h : ∃ g : Face G, x ∈ g.val ∧ height P r (corner g) = 6*k
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,white,lev,pure,h⟩))
    · apply Finset.mem_union.mpr
      right
      have rem := height_mod P r (center x)
      simp [phase,white] at rem
      unfold level at lev
      apply (mem_fullEars P r).mpr
      refine ⟨white,by omega,?_⟩
      intro g xg
      have ge := lower_relay_corner_height_ge_layer P r (show level P r x = k from lev) xg
      have rad := height_of_radius P r xg
      have ne : height P r (corner g) ≠ 6*k := fun eq => h ⟨g,xg,eq⟩
      simp [phase,white] at rad
      omega
  have wb := (Finset.card_le_card wsub).trans (Finset.card_union_le _ _)
  have bb := Finset.card_le_card bsub
  have exactCount := (lower_relay_exact_plateau_matching P r above pureLevel M paired).2
  change 3*W.card = 3*B.card + boundaryLength (G := G) (fun x => decide (k < level P r x)) at exactCount
  refine ⟨by omega,?_⟩
  intro h
  have tight : Wlost.card ≤ Blost.card := strictBound h
  omega

#print axioms lower_relay_lost_white_excess
#print axioms lower_relay_full_width_le_ear_budget

end HeZhang.FacialMap.Sphere.Branch222
