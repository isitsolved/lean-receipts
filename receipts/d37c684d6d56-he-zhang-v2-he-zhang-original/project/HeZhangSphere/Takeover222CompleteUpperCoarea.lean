import HeZhangSphere.Split222RelayBelowCoarea
import HeZhangSphere.Takeover222CompleteUpperPlateau

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Seam Branch600
open private ringWeight ringWeight_table link_sides sum_incident_edges weight_from_sides
  corner_upper_level corner_lower_level from HeZhangSphere.Split222RelayBelowCoarea
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private noncomputable def shoreRingLabel (s : Face G → Bool) (k : ℕ) (g : Face G) : Fin 3 :=
  if s g = s r then 0 else if 6*k < height P r (corner g) then 2 else 1

open Classical in
private theorem local_shore_ring_weight {s : Face G → Bool} {k : ℕ}
    {x : Fin n} (lev : level P r x = k) :
    let l := shoreRingLabel P r s k
    let weighted := ∑ e : Edge G, if atVertex x e then ringWeight (l (left G e)) (l (right G e)) else 0
    let lost := Strict s (!s r) x ∧ ∃ g : Face G, x ∈ g.val ∧ height P r (corner g) = 6*k
    weighted ≤ (if lost then 2 else 0) ∧
      ((∃ g : Face G, x ∈ g.val ∧ 6*k < height P r (corner g) ∧ s g = !s r) →
        weighted = (if lost then 2 else 0)) := by
  classical
  dsimp only
  obtain ⟨L⟩ := link_exists (G := G) x
  let l := shoreRingLabel P r s k
  let f (i : Fin 3) := l (L.face i)
  have label {g : Face G} (xg : x ∈ g.val) :
      (l g ≠ 0 ↔ s g = !s r) ∧ (l g = 1 ↔ height P r (corner g) = 6*k ∧ s g = !s r) := by
    have ge := lower_relay_corner_height_ge_layer P r lev xg
    by_cases high : 6*k < height P r (corner g) <;>
      cases hs : s r <;> cases hg : s g <;>
        simp [l,shoreRingLabel,high,hs,hg,
          show height P r (corner g) = 6*k ↔ ¬6*k < height P r (corner g) by omega]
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
  refine ⟨table.1,?_⟩
  rintro ⟨g,xg,high,opp⟩
  apply table.2.1
  obtain ⟨i,ig⟩ := L.corners g xg
  have diff := (by decide : ∀ a b : Bool, a = !b → a ≠ b) _ _ opp
  exact ⟨i,by simp [f,l,shoreRingLabel,ig,high,diff]⟩

private theorem shore_label_one {s : Face G → Bool} {k : ℕ} {g : Face G}
    (h : shoreRingLabel P r s k g = 1) : height P r (corner g) ≤ 6*k ∧ s g ≠ s r := by
  unfold shoreRingLabel at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · exact ⟨Nat.le_of_not_gt (by assumption),by assumption⟩

private theorem shore_label_zero {s : Face G → Bool} {k : ℕ} {g : Face G}
    (h : shoreRingLabel P r s k g = 0) : s g = s r := by
  unfold shoreRingLabel at h
  split at h
  · assumption
  · split at h <;> contradiction

private theorem shore_label_two {s : Face G → Bool} {k : ℕ} {g : Face G}
    (h : shoreRingLabel P r s k g = 2) : 6*k < height P r (corner g) := by
  unfold shoreRingLabel at h
  split at h
  · contradiction
  · split at h
    · assumption
    · contradiction

private theorem shore_ring_edge_weight (s : Face G → Bool) (k : ℕ) (e : Edge G) :
    let l := shoreRingLabel P r s k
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
  let l := shoreRingLabel P r s k
  have adj : b ∈ G.neighbors a := adjacent G e.val
  have flip := P.cross _ _ adj
  have opp : spin P a + spin P b = 0 := by cases c : P.part a <;> simp [spin,c,flip]
  obtain ⟨af,bf⟩ := side_contains (show f ∈ sides e by simp [f,sides])
  obtain ⟨ag,bg⟩ := side_contains (show g ∈ sides e by simp [g,sides])
  have low {q : Face G} (aq : a ∈ q.val) (bq : b ∈ q.val) (h : l q = 1) :
      level P r a ≤ k ∧ level P r b ≤ k :=
    ⟨corner_upper_level P r aq (shore_label_one P r h).1,
      corner_upper_level P r bq (shore_label_one P r h).1⟩
  have high {q : Face G} (aq : a ∈ q.val) (bq : b ∈ q.val) (h : l q = 2) :
      k ≤ level P r a ∧ k ≤ level P r b :=
    ⟨corner_lower_level P r aq (shore_label_two P r h),
      corner_lower_level P r bq (shore_label_two P r h)⟩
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
            (shore_label_one P r rg).2 (eq.symm.trans (shore_label_zero P r lf))⟩
        · exact ⟨(low af bf lf).1,(low af bf lf).2,fun eq =>
            (shore_label_one P r lf).2 (eq.trans (shore_label_zero P r rg))⟩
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
set_option maxHeartbeats 700000 in
/-- Sum the local signed ring inequalities. A correction with total zero
permits transferring the contribution of a flat black triangle. -/
theorem upper_relay_lost_white_excess_of_local
    {s : Face G → Bool} {k : ℕ} (correction : Fin n → ℤ)
    (sumZero : ∑ x : Fin n, correction x = 0)
    (crossings : (Finset.univ.filter (fun e : Edge G =>
      s (left G e) ≠ s (right G e) ∧ selected P r e ∧ oldEdgeLayer P r e = k)).card ≤ 3)
    (localBound : ∀ x : Fin n,
      let lost := Strict s (!s r) x ∧ ∃ g : Face G, x ∈ g.val ∧ height P r (corner g) = 6*k
      let l := shoreRingLabel P r s k
      let spinK := if level P r x = k then spin P x else 0
      (∑ e : Edge G, if atVertex x e then spinK * ringWeight (l (left G e)) (l (right G e)) else 0) ≤
        (if P.part x = false ∧ level P r x = k ∧ lost then 2 else 0) -
          (if P.part x = true ∧ level P r x = k ∧ lost then 2 else 0) + correction x) :
    let lost (x : Fin n) := Strict s (!s r) x ∧ ∃ g : Face G, x ∈ g.val ∧ height P r (corner g) = 6*k
    let W := Finset.univ.filter (fun x => P.part x = true ∧ level P r x = k ∧ lost x)
    let B := Finset.univ.filter (fun x => P.part x = false ∧ level P r x = k ∧ lost x)
    W.card ≤ B.card+1 := by
  classical
  dsimp only
  let lost (x : Fin n) := Strict s (!s r) x ∧ ∃ g : Face G, x ∈ g.val ∧ height P r (corner g) = 6*k
  let W := Finset.univ.filter (fun x => P.part x = true ∧ level P r x = k ∧ lost x)
  let B := Finset.univ.filter (fun x => P.part x = false ∧ level P r x = k ∧ lost x)
  let l := shoreRingLabel P r s k
  let weight (e : Edge G) := ringWeight (l (left G e)) (l (right G e))
  let spinK (x : Fin n) := if level P r x = k then spin P x else 0
  let hit (e : Edge G) := s (left G e) ≠ s (right G e) ∧ selected P r e ∧ oldEdgeLayer P r e = k
  let D (x : Fin n) (e : Edge G) : ℤ := if atVertex x e then spinK x * weight e else 0
  have localEstimate (x : Fin n) :
      (∑ e : Edge G, D x e) ≤
        ((if x ∈ B then 2 else 0) - (if x ∈ W then 2 else 0)) + correction x := by
    simpa only [D,weight,spinK,W,B,Finset.mem_filter,Finset.mem_univ,true_and] using localBound x
  have upper := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun x _ => localEstimate x)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,sumZero,add_zero,
    ←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at upper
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
    exact shore_ring_edge_weight P r s k e
  have lower := Finset.sum_le_sum (s := (Finset.univ : Finset (Edge G))) (fun e _ => edgeBound e)
  rw [Finset.sum_neg_distrib,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at lower
  rw [Finset.sum_comm] at upper
  change -(((Finset.univ.filter hit).card : ℕ) : ℤ) ≤ _ at lower
  change W.card ≤ B.card+1
  change (Finset.univ.filter hit).card ≤ 3 at crossings
  omega

open Classical in
set_option maxHeartbeats 700000 in
/-- At an upper ring, restrict the signed count to the nonroot sector.
Each two withdrawn edges can account for at most one extra lost white. -/
theorem upper_relay_lost_white_excess
    {s : Face G → Bool} {k : ℕ}
    (whiteHigh : ∀ x, P.part x = true → level P r x = k →
      (∃ q : Face G, x ∈ q.val ∧ s q = !s r) →
      ∃ q : Face G, x ∈ q.val ∧ 6*k < height P r (corner q) ∧ s q = !s r)
    (crossings : (Finset.univ.filter (fun e : Edge G =>
      s (left G e) ≠ s (right G e) ∧ selected P r e ∧ oldEdgeLayer P r e = k)).card ≤ 2) :
    let lost (x : Fin n) := Strict s (!s r) x ∧ ∃ g : Face G, x ∈ g.val ∧ height P r (corner g) = 6*k
    let W := Finset.univ.filter (fun x => P.part x = true ∧ level P r x = k ∧ lost x)
    let B := Finset.univ.filter (fun x => P.part x = false ∧ level P r x = k ∧ lost x)
    W.card ≤ B.card+1 := by
  classical
  dsimp only
  let lost (x : Fin n) := Strict s (!s r) x ∧ ∃ g : Face G, x ∈ g.val ∧ height P r (corner g) = 6*k
  let W := Finset.univ.filter (fun x => P.part x = true ∧ level P r x = k ∧ lost x)
  let B := Finset.univ.filter (fun x => P.part x = false ∧ level P r x = k ∧ lost x)
  let l := shoreRingLabel P r s k
  let weight (e : Edge G) := ringWeight (l (left G e)) (l (right G e))
  let spinK (x : Fin n) := if level P r x = k then spin P x else 0
  let hit (e : Edge G) := s (left G e) ≠ s (right G e) ∧ selected P r e ∧ oldEdgeLayer P r e = k
  let D (x : Fin n) (e : Edge G) : ℤ := if atVertex x e then spinK x * weight e else 0
  have localBound (x : Fin n) :
      (∑ e : Edge G, D x e) ≤ (if x ∈ B then 2 else 0) - (if x ∈ W then 2 else 0) := by
    by_cases lev : level P r x = k
    · have key := local_shore_ring_weight P r (s := s) lev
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
      · by_cases someFace : ∃ q : Face G, x ∈ q.val ∧ s q = !s r
        · have eq := key.2 (whiteHigh x col lev someFace)
          change (∑ e : Edge G, if atVertex x e then weight e else 0) = (if lost x then 2 else 0) at eq
          by_cases h : lost x <;> simp [W,B,spinK,lev,spin,col,eq,h]
        · have root (g : Face G) (mem : x ∈ g.val) : s g = s r := by
            have impossible : ¬s g = !s r := fun eq => someFace ⟨g,mem,eq⟩
            cases a : s g <;> cases b : s r <;> simp_all
          have noLost : ¬lost x := fun ⟨pure,g,xg,_⟩ => someFace ⟨g,xg,pure g xg⟩
          have zero : (∑ e : Edge G, if atVertex x e then weight e else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro e _
            by_cases h : atVertex x e
            · have onLeft : left G e ∈ sides e := by simp [sides]
              have onRight : right G e ∈ sides e := by simp [sides]
              have zeroLabel (g : Face G) (xg : x ∈ g.val) : l g = 0 := by
                change (if s g = s r then (0 : Fin 3) else _) = 0
                rw [if_pos (root g xg)]
              rw [if_pos h]
              change ringWeight (l (left G e)) (l (right G e)) = 0
              rw [zeroLabel _ (endpoints_on_face h onLeft),zeroLabel _ (endpoints_on_face h onRight)]
              decide
            · rw [if_neg h]
          simp [W,B,spinK,lev,spin,col,zero,noLost]
    · simp [D,W,B,spinK,lev]
  exact upper_relay_lost_white_excess_of_local P r (fun _ => 0) (by simp)
    (crossings.trans (by decide)) (fun x => by simpa only [D,weight,spinK,W,B,Finset.mem_filter,
      Finset.mem_univ,true_and,add_zero] using localBound x)

open Classical in
/-- Convert the loss count on the first layer to an old high boundary
bound when there are no full ears on the next layer. -/
theorem upper_relay_bounded_width_of_loss {s : Face G → Bool} {k : ℕ}
    (upper : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      level P r (src G e) ≤ k ∧ level P r (dst G e) ≤ k)
    (pureLevel : ∀ x, Strict s (!s r) x → k ≤ level P r x)
    (noEar : fullEars P r (k+1) = ∅)
    (M : Perfect G) (paired : ∀ x, Strict s (!s r) x → Strict s (!s r) (M.mate x))
    (bound :
      let lost (x : Fin n) := Strict s (!s r) x ∧ ∃ g : Face G, x ∈ g.val ∧ height P r (corner g) = 6*k
      let W := Finset.univ.filter (fun x => P.part x = true ∧ level P r x = k ∧ lost x)
      let B := Finset.univ.filter (fun x => P.part x = false ∧ level P r x = k ∧ lost x)
      W.card ≤ B.card+1) :
    boundaryLength (G := G) (fun x => decide (k < level P r x ∧ Strict s (!s r) x)) ≤ 3 := by
  classical
  let W := plateauWhites P (level P r) s (!s r) k
  let B := Finset.univ.filter (fun x : Fin n => P.part x = false ∧ level P r x = k ∧ Strict s (!s r) x)
  let lost (x : Fin n) := Strict s (!s r) x ∧ ∃ g : Face G, x ∈ g.val ∧ height P r (corner g) = 6*k
  let Wlost := Finset.univ.filter (fun x : Fin n => P.part x = true ∧ level P r x = k ∧ lost x)
  let Blost := Finset.univ.filter (fun x : Fin n => P.part x = false ∧ level P r x = k ∧ lost x)
  change Wlost.card ≤ Blost.card+1 at bound
  have wb : W.card ≤ Wlost.card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨white,lev,pure⟩ : P.part x = true ∧ level P r x = k ∧ Strict s (!s r) x := by
      simpa [W,plateauWhites] using hx
    have existsLow : ∃ g : Face G, x ∈ g.val ∧ height P r (corner g) = 6*k := by
      apply Classical.byContradiction
      intro noLow
      have rem := height_mod P r (center x)
      simp [phase,white] at rem
      have on : x ∈ fullEars P r (k+1) := by
        apply (mem_fullEars P r).mpr
        refine ⟨white,by unfold level at lev; omega,?_⟩
        intro g xg
        have lower := lower_relay_corner_height_ge_layer P r lev xg
        have radius := height_of_radius P r xg
        simp [phase,white] at radius
        unfold level at lev
        have diff : height P r (corner g) ≠ 6*k := fun eq => noLow ⟨g,xg,eq⟩
        omega
      simp [noEar] at on
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,white,lev,pure,existsLow⟩
  have bb : Blost.card ≤ B.card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨_,black,lev,pure,_⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,black,lev,pure⟩
  have mass := (upper_relay_plateau_matching P r upper pureLevel M paired).2
  change 3*W.card = 3*B.card + boundaryLength (G := G)
    (fun x => decide (k < level P r x ∧ Strict s (!s r) x)) at mass
  omega

open Classical in
/-- With no full ears above the crossed layer, the strict old high
part of a bounded omission has width at most three. -/
theorem upper_relay_bounded_width {s : Face G → Bool} {k : ℕ}
    (upper : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      level P r (src G e) ≤ k ∧ level P r (dst G e) ≤ k)
    (pureLevel : ∀ x, Strict s (!s r) x → k ≤ level P r x)
    (whiteHigh : ∀ x, P.part x = true → level P r x = k →
      (∃ q : Face G, x ∈ q.val ∧ s q = !s r) →
      ∃ q : Face G, x ∈ q.val ∧ 6*k < height P r (corner q) ∧ s q = !s r)
    (noEar : fullEars P r (k+1) = ∅)
    (M : Perfect G) (paired : ∀ x, Strict s (!s r) x → Strict s (!s r) (M.mate x))
    (crossings : (Finset.univ.filter (fun e : Edge G =>
      s (left G e) ≠ s (right G e) ∧ selected P r e ∧ oldEdgeLayer P r e = k)).card ≤ 2) :
    boundaryLength (G := G) (fun x => decide (k < level P r x ∧ Strict s (!s r) x)) ≤ 3 :=
  upper_relay_bounded_width_of_loss P r upper pureLevel noEar M paired
    (upper_relay_lost_white_excess P r whiteHigh crossings)

#print axioms upper_relay_lost_white_excess_of_local
#print axioms upper_relay_bounded_width_of_loss
#print axioms upper_relay_lost_white_excess
#print axioms upper_relay_bounded_width

end HeZhang.FacialMap.Sphere.Branch222
