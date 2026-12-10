import HeZhangSphere.FoldSaddle
import HeZhangSphere.RootAnchor

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

set_option maxHeartbeats 600000 in
/-- In the presence of a second integer saddle, this saddle has a
hexagonal primal face with exactly one low black and three low white
centroids. The two saddles use the entire terminal-wedge budget. -/
theorem distinct_integer_saddle_star (sq : r.val.length = 4)
    {q t : Face G} (different : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t) :
    q.val.length = 6 ∧ (lows P r q false).length = 1 ∧ (lows P r q true).length = 3 := by
  classical
  let B := lows P r q false
  let W := lows P r q true
  have cardW : W.length ≤ (q.val.filter P.part).length := by
    apply packing_length _ _ ((G.facial _ (List.mem_toFinset.mp q.property)).1.filter _)
    intro x hx
    have data : x ∈ q.val ∧ P.part x = true ∧ height P r (center x) < height P r (corner q) := by
      simpa [W,lows,below,and_assoc] using hx
    simp [data.1,data.2.1]
  have pos : 0 < B.length := by
    apply Nat.pos_of_ne_zero
    intro zero
    have empty := List.length_eq_zero_iff.mp zero
    have plenty : 2 ≤ W.length := by
      change 2 ≤ W.length-B.length at qs
      omega
    have nd : W.Nodup := ((G.facial _ (List.mem_toFinset.mp q.property)).1.filter _)
    have card : 1 < W.toFinset.card := by rw [List.toFinset_card_of_nodup nd]; omega
    obtain ⟨x,xm,y,ym,xy⟩ := Finset.one_lt_card.mp card
    have wedge {z : Fin n} (mem : z ∈ W.toFinset) : LowWedge P r q z := by
      have data : z ∈ q.val ∧ P.part z = true ∧ height P r (center z) < height P r (corner q) := by
        simpa [W,lows,below,and_assoc] using List.mem_toFinset.mp mem
      refine ⟨data.1,data.2.1,data.2.2,?_⟩
      intro d near
      have dq := (touch_ends near).2
      have black : P.part d = false := by
        simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp q.property) near),data.2.1]
      have rd := height_of_radius P r dq
      simp [phase,black] at rd
      have radial : height P r (corner q) ≠ height P r (center d) := by omega
      apply lt_of_le_of_ne ?_ radial
      apply le_of_not_gt
      intro opposite
      have dm : d ∈ B := by simp [B,lows,below,dq,black,opposite]
      simp [empty] at dm
    obtain ⟨z,zw⟩ := saddle_has_wedge P r ts
    have xz : (q,x) ≠ (t,z) := fun e => different (congrArg Prod.fst e)
    have yz : (q,y) ≠ (t,z) := fun e => different (congrArg Prod.fst e)
    have xy' : (q,x) ≠ (q,y) := fun e => xy (congrArg Prod.snd e)
    have sub : ({(q,x),(q,y),(t,z)} : Finset (Face G × Fin n)) ⊆ terminalWedges P r := by
      intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl|rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,qs,wedge xm⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,qs,wedge ym⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ts,zw⟩
    have lower := Finset.card_le_card sub
    rw [show ({(q,x),(q,y),(t,z)} : Finset (Face G × Fin n)).card = 3 by simp [xy',xz,yz]] at lower
    exact (by decide : ¬(3 ≤ 2)) (lower.trans (terminal_budget P r sq))
  have whites := face_whites P q
  have length := (G.facial _ (List.mem_toFinset.mp q.property)).2
  change 2 ≤ W.length-B.length at qs
  change q.val.length = 6 ∧ B.length = 1 ∧ W.length = 3
  exact ⟨by omega,by omega,by omega⟩

/-- If an integer saddle lies on the first positive layer, there is no
other integer saddle of any height. A first-height low black centroid
would force the saddle to be incident to the same-color root. -/
theorem no_distinct_first_height_integer_saddles (sq : r.val.length = 4)
    {q t : Face G} (different : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (qh : height P r (corner q) = 6) : False := by
  obtain ⟨c,proper⟩ := face_three_color G
  have qcol := saddle_root_color P r c proper qs
  have qr : q ≠ r := by intro eq; rw [eq,root_height] at qh; omega
  have num := (distinct_integer_saddle_star P r sq different qs ts).2.1
  obtain ⟨x,mem⟩ := List.exists_mem_of_length_pos (show 0 < (lows P r q false).length by omega)
  have data : x ∈ q.val ∧ P.part x = false ∧ height P r (center x) < 6 := by
    simpa [lows,below,and_assoc,qh] using mem
  obtain ⟨g,xg,gh⟩ := black_has_low_corner P r data.2.1
  have zero : height P r (corner g) = 0 := by
    have mod := height_mod P r (corner g)
    simp [phase] at mod
    omega
  have gr : g = r := by
    apply Classical.byContradiction
    intro gr
    obtain ⟨_,_,low⟩ := lower_incident_center P r gr
    omega
  exact qr (around_distinct G c proper data.1 (gr ▸ xg) qcol)

#print axioms distinct_integer_saddle_star
#print axioms no_distinct_first_height_integer_saddles
end HeZhang.FacialMap.Sphere.Branch222
