import HeZhangSphere.Branch411FaceCutForcing

namespace HeZhang.FacialMap.Sphere.Branch411
open Site TriangleRoot Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)
variable {q : Face G} {f : Fin n → ℚ}

/-- Anchoring the unchanged residual flat peak adds exactly two real
edges and yields a completely forcing support. -/
theorem FaceCutRepair.forcing_peak_of_preserved (rep : FaceCutRepair P o q f)
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
    (white : P.part o = true) {i j : Face G} (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j)
    (si : i.val.length = 4) (sj : j.val.length = 4) (saddle : 2 < faceDegree P o q)
    {p : Face G} (flat : flatFace P o p)
    (preserved : ∀ x ∈ p.val, ∀ e, atVertex x e →
      load P f e = load P (fun y => (triangleLevel P o y : ℚ)) e)
    (full : ∀ g : Face G, g ≠ p → occupancyQ P f g ≠ 0) :
    ∃ x ∈ p.val, P.part x = false ∧
      (supp P (anchorPotential P f x)).card = (supp P f).card + 2 ∧
      HeZhang.FacialMap.forcing G (primalEdges G (supp P (anchorPotential P f x))) := by
  classical
  obtain ⟨x,xp,black,v,xv,diff⟩ := descent_port P o white oi oj ij si sj flat
  have pm := List.mem_toFinset.mp p.property
  obtain ⟨u,w,uw,tu,tw⟩ := two_neighbors pm xp
  let E {y} (xy : y ∈ G.neighbors x) := undirected (dartOf G xy)
  have pair {y} (xy : y ∈ G.neighbors x) : (E xy).val.val = edge x y := edge_pair _
  have inc {y} (xy : y ∈ G.neighbors x) : atVertex x (E xy) := by
    unfold atVertex src dst
    rw [pair]
    unfold edge
    split <;> simp
  have load_old {y} (xy : y ∈ G.neighbors x) :
      load P f (E xy) = if triangleLevel P o x = triangleLevel P o y then 0 else 1 := by
    rw [preserved x xp (E xy) (inc xy),unit_load P o white]
    unfold src dst
    rw [pair]
    unfold edge
    split <;> simp [eq_comm]
  let a := E (touch_adj pm tu)
  let d := E (touch_adj pm tw)
  let b := E xv
  have ia : atVertex x a := inc _
  have id : atVertex x d := inc _
  have ib : atVertex x b := inc _
  have load_a : load P f a = 0 := by rw [load_old (touch_adj pm tu),if_pos (flat _ xp _ (Fold.touch_ends tu).2)]
  have load_d : load P f d = 0 := by rw [load_old (touch_adj pm tw),if_pos (flat _ xp _ (Fold.touch_ends tw).2)]
  have load_b : load P f b = 1 := by rw [load_old xv,if_neg diff.symm]
  have missing_a : a ∉ supp P f := by simp [supp,load_a]
  have missing_d : d ∉ supp P f := by simp [supp,load_d]
  have present_b : b ∈ supp P f := by simp [supp,load_b]
  have ne : a ≠ d := by
    intro same
    have eq := congrArg (fun e : Edge G => e.val.val) same
    change (E (touch_adj pm tu)).val.val = (E (touch_adj pm tw)).val.val at eq
    rw [pair,pair] at eq
    unfold edge at eq
    split at eq <;> split at eq <;> simp_all
  have nn (e : Edge G) : 0 ≤ load P f e := by rcases rep.binary e with z|z <;> simp [z]
  have shape := attach_star P nn ia id ib missing_a missing_d present_b ne
  refine ⟨x,xp,black,?_,rep.forcing P o part ac bc cc qa qb qc white oi oj ij si sj saddle xp black full ib (by simp [load_b])⟩
  rw [shape,Finset.card_insert_of_not_mem (by simp [ne,missing_a]),Finset.card_insert_of_not_mem missing_d]

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.FaceCutRepair.forcing_peak_of_preserved
