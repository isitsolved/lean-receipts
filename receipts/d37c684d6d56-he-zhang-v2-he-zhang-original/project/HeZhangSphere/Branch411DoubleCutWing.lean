import HeZhangSphere.Branch411DoubleCutSweep

namespace HeZhang.FacialMap.Sphere.Branch411
open Fold Site Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

variable {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
include part ac bc cc

/-- Each pure white flank of the exceptional hexagon gives a genuine
old high-shore gate. Neither side of this gate is a root-color face. -/
theorem doubleCut_wing_gate (sq : r.val.length = 4) {k t f} (rep : Repaired P r k t f)
    {s j} (cut : MissedLevel (G := G) f j s) {q : Face G} (qA : q.val ∈ A)
    (qh : height P r (corner q) = 6*(j+1)) (opp : s q = !s r)
    (ears : 2 ≤ (lowWhites P r (restoreRoot r s q) (j+1)).card) {v x}
    (fan : Fan P r q v) (rim : Touch q.val v x) (pure : Strict s (!s r) x) :
    ∃ (y : Fin n) (e : Edge G), y ∈ G.neighbors x ∧ y ∉ q.val ∧
      P.part x = true ∧ P.part y = false ∧ level P r x = j+1 ∧ level P r y = j+2 ∧
      atVertex x e ∧ atVertex y e ∧
      highShore P r (restoreRoot r s q) (j+1) y = true ∧
      e ∈ Seam.gateEdges G (highShore P r (restoreRoot r s q) (j+1)) ∧
      (∀ g ∈ sides e, g.val ∉ A) := by
  classical
  obtain ⟨M,uses,_⟩ := Disk.bc_matching part ac bc cc
  let y := M.mate x
  have adj : y ∈ G.neighbors x := M.adjacent x
  have xq := (touch_ends rim).2
  have out := Disk.bc_exits_owner part uses qA xq
  have white : P.part x = true := by
    simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp q.property) rim),fan.1]
  have black : P.part y = false := by simp [P.cross _ _ adj,white]
  have lx := Branch222.exceptional_white_level P r rep cut qh opp xq white pure
  have noRoot : q ≠ r := by
    intro qr
    rw [qr,root_height] at qh
    omega
  obtain ⟨bound,_⟩ := rep.rollback_exception P r cut qh.le opp
  have yHigh := Branch222.exceptional_white_external_high P r sq noRoot bound ears xq white lx pure adj out
  change highShore P r (restoreRoot r s q) (j+1) y = true at yHigh
  have hly := (of_decide_eq_true yHigh).1
  have ly : level P r y = j+2 := by
    have ord := level_step r (G.symmetric _ _ adj) black
    omega
  let d := dartOf G adj
  let e := undirected d
  have inc : atVertex x e ∧ atVertex y e := dart_incident d
  have xLow : highShore P r (restoreRoot r s q) (j+1) x = false := by
    simp [highShore,highPart,lx]
  refine ⟨y,e,adj,out,white,black,lx,ly,inc.1,inc.2,yHigh,?_,?_⟩
  · apply (Seam.gateEdges_iff e).mpr
    change highShore P r (restoreRoot r s q) (j+1) (e.val.val.1) ≠
      highShore P r (restoreRoot r s q) (j+1) (e.val.val.2)
    rw [show e.val.val = edge x y from edge_pair d]
    unfold edge
    split <;> simp [xLow,yHigh]
  · intro g eg gA
    have gxy := side_contains eg
    have xg : x ∈ g.val := inc.1.elim (fun h => h.symm ▸ gxy.1) (fun h => h.symm ▸ gxy.2)
    have yg : y ∈ g.val := inc.2.elim (fun h => h.symm ▸ gxy.1) (fun h => h.symm ▸ gxy.2)
    have same := common_vertex_unique (cover_separates ac) qA gA xq xg
    exact out (same ▸ yg)


omit part bc cc in
/-- In the short arc between the two rays, a low black center of the
middle face cannot join the exceptional flank to the other old ear. -/
theorem doubleCut_no_low_bridge {s h} (cut : BoundaryAt s (level P r) h)
    {q p b g : Face G} (qA : q.val ∈ A) (pA : p.val ∈ A) (ne : q ≠ p)
    {u z x y m : Fin n} (fan : Fan P r p u) (arr : Arrival P r p u b z)
    (ph : height P r (corner p) = 6*h)
    (xq : x ∈ q.val) (xy : y ∈ G.neighbors x) (yq : y ∉ q.val)
    (xm : m ∈ G.neighbors x) (zm : m ∈ G.neighbors z)
    (yg : y ∈ g.val) (mg : m ∈ g.val)
    (high : highShore P r s h y = true) (low : highShore P r s h m = false) : False := by
  classical
  have my : m ≠ y := fun eq => by rw [eq,high] at low; contradiction
  have mq := (touch_ends (external_touch xq xy yq xm my)).2
  have l : level P r m ≤ h := by
    by_contra! tooHigh
    have faceSide := (of_decide_eq_true high).2 g yg
    have pure := faceSide ▸ strict_off_level cut tooHigh.ne' mg
    have hm : highShore P r s h m = true := decide_eq_true ⟨tooHigh,pure⟩
    simp [hm] at low
  have mu : m = u := by
    apply Classical.byContradiction
    intro no
    have highM := (arrival_levels P r fan arr).2.2.2 m zm no
    rw [ph] at highM
    omega
  have mp : m ∈ p.val := mu ▸ fan.2.1
  exact ne (Subtype.ext (common_vertex_unique (cover_separates ac) qA pA mq mp))

end HeZhang.FacialMap.Sphere.Branch411

#print axioms HeZhang.FacialMap.Sphere.Branch411.doubleCut_wing_gate

#print axioms HeZhang.FacialMap.Sphere.Branch411.doubleCut_no_low_bridge
