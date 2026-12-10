import HeZhangSphere.Branch411DoubleCutGain
import HeZhangSphere.Branch411RayChoice
import HeZhangSphere.Branch330MainPathColor
import HeZhangSphere.Branch222Orient

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

theorem old_high_gate {s : Face G → Bool} {h : ℕ} (cut : BoundaryAt s (level P r) h)
    {x y : Fin n} (adj : y ∈ G.neighbors x)
    (inside : highShore P r s h x = true) (out : highShore P r s h y = false) :
    P.part x = false ∧ P.part y = true ∧ level P r x = h+1 ∧ level P r y = h := by
  classical
  obtain ⟨q,_,_,xq,yq,_⟩ := edge_faces adj
  change decide (h < level P r x ∧ Strict s (!s r) x) = true at inside
  obtain ⟨hi,pure⟩ := of_decide_eq_true inside
  have side := pure q xq
  have le : level P r y ≤ h := by
    apply le_of_not_gt
    intro gt
    have yes : highShore P r s h y = true :=
      decide_eq_true ⟨gt,side ▸ strict_off_level cut gt.ne' (f := q) yq⟩
    simp [yes] at out
  have ge : h ≤ level P r y := by
    apply le_of_not_gt
    intro lt
    have z := (low_strict_root P r cut lt q yq).symm.trans side
    cases b : s r <;> simp [b] at z
  have black : P.part x = false := by
    cases co : P.part x
    · rfl
    · have opposite : P.part y = false := by simp [P.cross _ _ adj,co]
      have hs := level_step r (G.symmetric _ _ adj) opposite
      change h < level P r x at hi
      omega
  have hs := level_step r adj black
  change h < level P r x at hi
  exact ⟨black,by simp [P.cross _ _ adj,black],by omega,by omega⟩

/-- The old high boundary carries the indicator load. Its support is
made of genuine old selected edges, all in the band immediately above
the boundary. -/
theorem old_high_indicator {s : Face G → Bool} {h : ℕ} (cut : BoundaryAt s (level P r) h) :
    let R := highShore P r s h
    Binary P (indicator R) ∧ supp P (indicator R) = Seam.gateEdges G R ∧
      (∀ e ∈ supp P (indicator R), selected P r e ∧
        ∀ q ∈ sides e, height P r (corner q) = 6*(h+1)) := by
  classical
  let R := highShore P r s h
  have loadEq (e : Edge G) : load P (indicator R) e = if R (src G e) = R (dst G e) then 0 else 1 := by
    have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
    cases u : R (src G e) <;> cases v : R (dst G e)
    · simp [load,indicator,u,v]
    · obtain ⟨_,white,_,_⟩ := old_high_gate P r cut (G.symmetric _ _ adj) v u
      simp [load,indicator,u,v,white]
    · obtain ⟨black,_,_,_⟩ := old_high_gate P r cut adj u v
      simp [load,indicator,u,v,black]
    · simp [load,indicator,u,v]
  have eq : supp P (indicator R) = Seam.gateEdges G R := by
    ext e
    rw [Seam.gateEdges_iff e]
    simp only [supp,Finset.mem_filter,Finset.mem_univ,true_and,loadEq]
    split <;> simp_all
  refine ⟨fun e => by rw [loadEq]; split <;> simp,eq,?_⟩
  intro e he
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  have gate := (Seam.gateEdges_iff e).mp (eq ▸ he)
  have heights : (level P r (src G e) = h+1 ∧ level P r (dst G e) = h) ∨
      (level P r (src G e) = h ∧ level P r (dst G e) = h+1) := by
    cases l : R (src G e) <;> cases d : R (dst G e)
    · simp [l,d] at gate
    · obtain ⟨_,_,hi,lo⟩ := old_high_gate P r cut (G.symmetric _ _ adj) d l
      exact Or.inr ⟨lo,hi⟩
    · obtain ⟨_,_,hi,lo⟩ := old_high_gate P r cut adj l d
      exact Or.inl ⟨hi,lo⟩
    · simp [l,d] at gate
  have sel : selected P r e := by unfold selected; rcases heights with ⟨x,y⟩|⟨x,y⟩ <;> omega
  refine ⟨sel,fun q side => ?_⟩
  have atH := selected_at_height P r sel side
  have mx : max (level P r (src G e)) (level P r (dst G e)) = h+1 := by
    rcases heights with ⟨x,y⟩|⟨x,y⟩ <;> simp [x,y]
  rwa [mx] at atH

/-- Below the top band, every face has at most one incoming and one
outgoing edge in the old high boundary. The outgoing and incoming
counts agree. This rules out any branching in the old nine rim. -/
theorem doubleCut_old_rim_degrees {s : Face G → Bool} {h : ℕ} {t : Face G} {z w : Fin n}
    (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t) (wa : LowWedge P r t z) (wb : LowWedge P r t w)
    (zw : z ≠ w) (cut : BoundaryAt s (level P r) h) (belowTop : 6*(h+1) < height P r (corner t)) :
    let U := Seam.gateEdges G (highShore P r s h)
    ∀ g : Face G, (U.filter (fun e => tail P e = g)).card = (U.filter (fun e => head P e = g)).card ∧
      (U.filter (fun e => tail P e = g)).card ≤ 1 := by
  classical
  obtain ⟨bin,suppEq,info⟩ := old_high_indicator P r cut
  let R := highShore P r s h
  let U := Seam.gateEdges G R
  dsimp only
  intro g
  have deg := degree_eq_occupancy P (indicator R) bin g
  have formula (p : Edge G → Face G) :
      Finset.univ.filter (fun e => e ∈ U ∧ p e = g) = U.filter (fun e => p e = g) := by ext e; simp
  rw [suppEq,formula (tail P),formula (head P)] at deg
  have eq : (U.filter (fun e => tail P e = g)).card = (U.filter (fun e => head P e = g)).card :=
    Nat.cast_injective (R := ℚ) (deg.1.trans deg.2.symm)
  refine ⟨eq,?_⟩
  apply Classical.byContradiction
  intro many
  change ¬(U.filter (fun e => tail P e = g)).card ≤ 1 at many
  obtain ⟨e,eM,d,dM,ed⟩ := Finset.one_lt_card.mp (show 1 < (U.filter (fun e => tail P e = g)).card by omega)
  have survives (v) (m : v ∈ U.filter (fun e => tail P e = g)) :
      v ∈ supp P (Branch600.initial P r) ∧ tail P v = g := by
    obtain ⟨vu,vg⟩ := Finset.mem_filter.mp m
    have sel := (info v (suppEq.symm ▸ vu)).1
    have pos : 0 < load P (Branch600.initial P r) v := by
      change 0 < load P (fun x => (level P r x : ℚ)) v
      rw [height_load,if_pos sel]; norm_num
    exact ⟨Finset.mem_filter.mpr ⟨by simp,pos⟩,vg⟩
  have gHeight : height P r (corner g) = 6*(h+1) := by
    obtain ⟨eu,eg⟩ := Finset.mem_filter.mp eM
    exact (info e (suppEq.symm ▸ eu)).2 g (by rw [main_sides P e,eg]; simp)
  have reg : arity P r g < 2 := by
    apply lt_of_not_ge
    intro sg
    have eq := Site.corner.inj (double_wedge_exhausts P r sq saddle wa wb zw (t := corner g) sg)
    rw [eq] at gHeight
    omega
  have large : 1 < (Finset.univ.filter (fun v => v ∈ supp P (Branch600.initial P r) ∧ tail P v = g)).card :=
    Finset.one_lt_card.mpr ⟨e,Finset.mem_filter.mpr ⟨by simp,survives e eM⟩,d,Finset.mem_filter.mpr ⟨by simp,survives d dM⟩,ed⟩
  have sum := (degree_eq_occupancy P (Branch600.initial P r) (initial_binary P r) g).1
  rw [initial_occ P r] at sum
  have degree : (Finset.univ.filter (fun v => v ∈ supp P (Branch600.initial P r) ∧ tail P v = g)).card = arity P r g :=
    Nat.cast_injective (R := ℚ) sum
  omega

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.doubleCut_old_rim_degrees
