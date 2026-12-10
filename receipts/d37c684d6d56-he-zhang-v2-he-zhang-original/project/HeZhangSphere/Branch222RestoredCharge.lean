import HeZhangSphere.Branch222RestoreBand
import HeZhangSphere.ShortCovered

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch411
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Restoring the only low corner of a missed band changes the pure
charge by at most one. Its incoming white centroid and both neighboring
black centroids cannot be pure. If both other whites are pure, their
intervening black centroid compensates one of them. -/
theorem restored_charge_bound {k t f} (rep : Repaired P r k t f) {s j}
    (cut : MissedLevel (G := G) f j s) {q : Face G}
    (qh : height P r (corner q) = 6*(j+1)) (opp : s q = !s r) (balanced : charge P s (!s r) = 0) :
    let S (g : Face G) := if g = q then s r else s g
    (-1 : ℤ) ≤ charge P S (!s r) ∧ charge P S (!s r) ≤ 1 := by
  classical
  dsimp only
  let S (g : Face G) := if g = q then s r else s g
  have bNe : s r ≠ !s r := by cases b : s r <;> decide
  have qNe : s q ≠ s r := opp ▸ bNe.symm
  rcases rep.low_exception P r j s cut with roots|⟨p,q',u,z,fan,arr,hq,rootU,rootZ,rest⟩
  · exact False.elim (qNe (roots q qh.le))
  have same : q = q' := Classical.byContradiction (fun e => qNe (rest q qh.le e))
  subst q'
  obtain ⟨g,g',ne,ug,zg,ug',zg'⟩ := edge_faces arr.across
  have oldZ : ¬Strict s (!s r) z := fun pure => bNe ((rootU _ ug).symm.trans (pure _ zg))
  have noBlack {v : Fin n} (adj : v ∈ G.neighbors z) : ¬Strict s (!s r) v := by
    intro pure
    obtain ⟨a,b,ne,za,va,zb,vb⟩ := edge_faces adj
    by_cases eq : a = q
    · exact bNe ((rootZ _ zb (fun e => ne (eq.trans e.symm))).symm.trans (pure _ vb))
    · exact bNe ((rootZ _ za eq).symm.trans (pure _ va))
  let Pure := Finset.univ.filter (fun v => v ∈ q.val ∧ Strict s (!s r) v)
  let W := Pure.filter (fun v => P.part v = true)
  let B := Pure.filter (fun v => P.part v = false)
  let whites := (q.val.filter P.part).toFinset
  let blacks := (q.val.filter (fun x => !P.part x)).toFinset
  have whitesCount : whites.card ≤ 3 := by
    have qlen := (G.facial _ (List.mem_toFinset.mp q.property)).2
    have exactWhites := face_whites P q
    exact (List.toFinset_card_le _).trans (by omega)
  have blacksCount : blacks.card ≤ 3 := by
    have qlen := (G.facial _ (List.mem_toFinset.mp q.property)).2
    have exactWhites := face_whites P q
    have len := (List.filter_append_perm P.part q.val).length_eq
    simp only [List.length_append] at len
    exact (List.toFinset_card_le _).trans (by omega)
  have wm {v : Fin n} (m : v ∈ W) : v ∈ q.val ∧ Strict s (!s r) v ∧ P.part v = true := by
    have inner := (Finset.mem_filter.mp m).2
    exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp m).1).2.1,
      (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).2.2,inner⟩
  have noW : z ∉ W := fun m => oldZ (wm m).2.1
  have wCap : W.card ≤ 2 := by
    have sub : insert z W ⊆ whites := by
      intro v h
      rcases Finset.mem_insert.mp h with rfl|m
      · simp [whites,arr.wedge.1,arr.wedge.2.1]
      · obtain ⟨vq,_,co⟩ := wm m
        simp [whites,vq,co]
    have cap := (Finset.card_le_card sub).trans whitesCount
    rw [Finset.card_insert_of_not_mem noW] at cap
    omega
  obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors (List.mem_toFinset.mp q.property) arr.wedge.1
  have black {v} (touch : Touch q.val z v) : P.part v = false := by
    simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp q.property) touch),arr.wedge.2.1]
  have no {v} (touch : Touch q.val z v) : v ∉ B := fun m =>
    noBlack (touch_adj (List.mem_toFinset.mp q.property) touch) (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).2.2
  have bCap : B.card ≤ 1 := by
    have sub : insert x (insert y B) ⊆ blacks := by
      intro v hv
      simp only [Finset.mem_insert] at hv
      rcases hv with rfl|rfl|m
      · simp [blacks,(touch_ends tx).2,black tx]
      · simp [blacks,(touch_ends ty).2,black ty]
      · obtain ⟨m,co⟩ := Finset.mem_filter.mp m
        simp [blacks,(Finset.mem_filter.mp m).2.1,co]
    have cap := (Finset.card_le_card sub).trans blacksCount
    rw [Finset.card_insert_of_not_mem (by simp [xy,no tx]),Finset.card_insert_of_not_mem (no ty)] at cap
    omega
  have compared : W.card ≤ B.card + 1 := by
    by_cases h : W.card ≤ 1
    · omega
    obtain ⟨a,ha,d,hd,ad⟩ := Finset.one_lt_card.mp (show 1 < W.card by omega)
    obtain ⟨aq,ap,aw⟩ := wm ha
    obtain ⟨dq,dp,dw⟩ := wm hd
    obtain ⟨b,bq,bb,bp⟩ := compensate_two P r arr aq dq ad (fun e => noW (e ▸ ha))
      (fun e => noW (e ▸ hd)) aw dw ap dp
    have pos : 0 < B.card := Finset.card_pos.mpr ⟨b,by simp [B,Pure,bq,bb,bp]⟩
    omega
  have strict (x : Fin n) : Strict S (!s r) x ↔ Strict s (!s r) x ∧ x ∉ q.val := by
    constructor
    · intro pure
      have no : x ∉ q.val := fun xq => bNe (by simpa [S] using pure q xq)
      exact ⟨fun g xg => by simpa [S,show g ≠ q from fun e => no (e ▸ xg)] using pure g xg,no⟩
    · rintro ⟨pure,no⟩ g xg
      simpa [S,show g ≠ q from fun e => no (e ▸ xg)] using pure g xg
  have difference : charge P S (!s r) = (B.card : ℤ) - (W.card : ℤ) := by
    have one (x : Fin n) :
        (if Strict s (!s r) x then if P.part x then (1 : ℤ) else -1 else 0) =
        (if Strict S (!s r) x then if P.part x then (1 : ℤ) else -1 else 0) +
        (if x ∈ W then (1 : ℤ) else 0) - (if x ∈ B then (1 : ℤ) else 0) := by
      cases co : P.part x <;> by_cases qx : x ∈ q.val <;> by_cases p : Strict s (!s r) x <;>
        simp [strict,co,qx,p,Pure,W,B]
    unfold charge at balanced ⊢
    simp_rw [one,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_boole,
      Finset.filter_mem_eq_inter,Finset.univ_inter] at balanced
    omega
  rw [difference]
  omega

#print axioms restored_charge_bound
end HeZhang.FacialMap.Sphere.Branch222
