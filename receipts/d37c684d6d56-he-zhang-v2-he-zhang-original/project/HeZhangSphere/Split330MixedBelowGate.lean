import HeZhangSphere.Split330MixedBelowRollback

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- If the source plus A-arm cut meets the next lowered black tip, it
crosses both original lower legs. The lowered white tip is strictly on
one shore, and the source ray fixes the lower white endpoints. -/
theorem mixed_next_black_gate_has_two_lower_legs
    {m : ℕ} {u a d : Face G} {f g : Fin n → ℚ}
    (ray : Branch411.Repaired P r m u f) (arm : InwardBands P r g)
    {s : Face G → Bool} {k : ℕ}
    (cut : MixedLevelCut (Branch222.combine (initial P r) f g) s (k : ℚ))
    {b w : Fin n} (mv : Inward P r a d b w) (bk : level P r b = k+1)
    (values : ∀ v, level P r v = k+1 →
      g v = initial P r v - (if v = b then 1 else 0) - (if v = w then 1 else 0))
    (hit : ∃ e : Edge G, atVertex b e ∧ BondEdge s e) :
    (∀ q, w ∈ q.val → Strict s (s q) w) ∧
    ∃ x y : Fin n, x ≠ y ∧
      ∀ v, v = x ∨ v = y → v ∈ G.neighbors b ∧ v ≠ w ∧ level P r v = k ∧
        f v = initial P r v ∧
        ∃ e : Edge G, atVertex b e ∧ atVertex v e ∧ selected P r e ∧ BondEdge s e := by
  classical
  have wk := mv.flat.symm.trans bk
  obtain ⟨noWhite,strict⟩ := mixed_next_inward_white_off_boundary P r ray arm cut mv wk values
  refine ⟨strict,?_⟩
  obtain ⟨e,be,cross⟩ := hit
  have mem : e ∈ incidentBondEdges s b := Finset.mem_filter.mpr ⟨Finset.mem_univ _,cross,be⟩
  have two : 1 < (incidentBondEdges s b).card := by
    have pos := Finset.card_pos.mpr ⟨e,mem⟩
    rcases even_boundary_degree s b with h|h <;> omega
  obtain ⟨e₀,e₀m,e₁,e₁m,distinct⟩ := Finset.one_lt_card.mp two
  have leg (i : Edge G) (hi : i ∈ incidentBondEdges s b) :
      ∃ v, v ∈ G.neighbors b ∧ v ≠ w ∧ level P r v = k ∧ f v = initial P r v ∧
        atVertex b i ∧ atVertex v i ∧ selected P r i ∧ BondEdge s i := by
    obtain ⟨_,cross,atB⟩ := Finset.mem_filter.mp hi
    have adj : dst G i ∈ G.neighbors (src G i) := adjacent G i.val
    obtain ⟨v,bv,atV,ends⟩ :
        ∃ v ∈ G.neighbors b, atVertex v i ∧
          ((src G i = b ∧ dst G i = v) ∨ (src G i = v ∧ dst G i = b)) := by
      rcases atB with e|e
      · exact ⟨dst G i,e ▸ adj,.inr rfl,.inl ⟨e,rfl⟩⟩
      · exact ⟨src G i,e ▸ G.symmetric _ _ adj,.inl rfl,.inr ⟨rfl,e⟩⟩
    all_goals
      have vw : v ≠ w := fun e => cross (noWhite i (e ▸ atV))
      have vk : level P r v = k := by have := mv.blackLegs v bv vw; omega
      have sel : selected P r i := by
        rcases ends with ⟨hs,hd⟩|⟨hs,hd⟩ <;> simp [selected,hs,hd,bk,vk]
      have value : Branch222.combine (initial P r) f g v = (k : ℚ) := by
        rcases atV with h|h
        · exact h ▸ (cut i cross).1
        · exact h ▸ (cut i cross).2
      have fixed : f v = initial P r v := by
        by_contra moved
        have vUp := (ray.range P r v).resolve_left moved
        have gFix := (mixed_vertex_disjoint P r ray arm v).resolve_left moved
        simp [Branch222.combine,gFix,vUp,Branch411.initial,initial,vk] at value
      exact ⟨v,bv,vw,vk,fixed,atB,atV,sel,cross⟩
  obtain ⟨x,bx,xw,xk,fx,b₀,x₀,s₀,c₀⟩ := leg e₀ e₀m
  obtain ⟨y,by',yw,yk,fy,b₁,y₁,s₁,c₁⟩ := leg e₁ e₁m
  have xy : x ≠ y := by
    rintro rfl
    exact distinct (primal_pair_unique (unequal G (dartOf G bx)) b₀ x₀ b₁ y₁)
  refine ⟨x,y,xy,?_⟩
  rintro v (rfl|rfl)
  · exact ⟨bx,xw,xk,fx,e₀,b₀,x₀,s₀,c₀⟩
  · exact ⟨by',yw,yk,fy,e₁,b₁,y₁,s₁,c₁⟩

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_next_black_gate_has_two_lower_legs
