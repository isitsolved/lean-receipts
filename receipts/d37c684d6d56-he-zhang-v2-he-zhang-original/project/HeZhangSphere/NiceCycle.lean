import HeZhangSphere.BondCycle
import HeZhangSphere.LowPorts
import HeZhangSphere.Branch330MatchedBond

namespace HeZhang.FacialMap.Sphere
variable {n : ℕ} {G : Map n}

theorem off_boundary_iff_strict (s : Face G → Bool) (x : Fin n) :
    (¬∃ e : Edge G, BondEdge s e ∧ atVertex x e) ↔ Strict s true x ∨ Strict s false x := by
  constructor
  · intro no
    obtain ⟨y,hy⟩ := List.exists_mem_of_length_pos (l := G.neighbors x) (by rw [G.cubic]; decide)
    obtain ⟨f,_,_,xf,_,_,_⟩ := Fold.edge_faces hy
    have all {g : Face G} (xg : x ∈ g.val) : s g = s f := by
      by_cases eq : g = f
      · exact congrArg s eq
      · obtain ⟨d,dx,de⟩ := incident_dual_edge xg xf eq
        apply Classical.byContradiction
        intro diff
        apply no
        have l : left G d = g ∨ left G d = f := by
          simpa [de] using (show left G d ∈ sides d by simp [sides])
        have r : right G d = g ∨ right G d = f := by
          simpa [de] using (show right G d ∈ sides d by simp [sides])
        obtain ⟨c,pr⟩ := face_three_color G
        have ne : left G d ≠ right G d := fun h => pr d (congrArg c h)
        refine ⟨d,?_,dx⟩
        change s (left G d) ≠ s (right G d)
        rcases l with l|l <;> rcases r with r|r
        · exact False.elim (ne (l.trans r.symm))
        · simpa [l,r] using diff
        · simpa [l,r] using Ne.symm diff
        · exact False.elim (ne (l.trans r.symm))
    cases h : s f
    · exact Or.inr (fun g xg => (all xg).trans h)
    · exact Or.inl (fun g xg => (all xg).trans h)
  · rintro (strict|strict) ⟨d,diff,dx⟩ <;>
      exact diff ((strict _ (Disk.end_on_side dx (by simp [sides]))).trans
        (strict _ (Disk.end_on_side dx (by simp [sides]))).symm)

private theorem support_is_boundary {s : Face G → Bool} {r : Fin n}
    {p : (boundaryGraph s).Walk r r} (pc : p.IsCycle)
    (edges : ∀ d : Edge G, BondEdge s d ↔ s(src G d,dst G d) ∈ p.edges)
    (x : Fin n) : x ∈ p.support ↔ ∃ e : Edge G, BondEdge s e ∧ atVertex x e := by
  constructor
  · intro h
    have two := pc.ncard_neighborSet_toSubgraph_eq_two h
    have hn : (p.toSubgraph.neighborSet x).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨v,hv⟩ := hn
    obtain ⟨e,hit,ends⟩ := p.toSubgraph.adj_sub hv
    exact ⟨e,hit,ends.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)⟩
  · rintro ⟨e,hit,h|h⟩
    · exact h ▸ p.fst_mem_support_of_mem_edges ((edges e).mp hit)
    · exact h ▸ p.snd_mem_support_of_mem_edges ((edges e).mp hit)

private theorem matching_of_closed {X : Set (Fin n)} (M : Perfect G)
    (stay : ∀ v ∈ X, M.mate v ∈ X) :
    ∃ N : ((GraphModel.graph G).induce X).Subgraph, N.IsPerfectMatching := by
  let mate (v : ↥X) : ↥X := ⟨M.mate v,stay _ v.property⟩
  let N : ((GraphModel.graph G).induce X).Subgraph := {
    verts := Set.univ
    Adj v w := mate v = w
    adj_sub := by rintro u _ rfl; exact M.adjacent u
    edge_vert := fun _ => Set.mem_univ _
    symm := by rintro u _ rfl; exact Subtype.ext (M.invol u) }
  exact ⟨N,SimpleGraph.Subgraph.isPerfectMatching_iff.mpr (fun u =>
    ⟨mate u,rfl,fun v h => Eq.symm (show mate u = v from h)⟩)⟩

/-- A missed bond of the original forcing definition has an actual simple
cycle with a perfect matching on its vertex complement. The missed
orientation is the actual one given by the matching potential. -/
theorem nice_cycle_of_not_forcing (P : Bipartition G) (S : List (Fin n × Fin n))
    (failure : ¬forcing G S) :
    ∃ (s : Face G → Bool) (b : Fin n) (p : (boundaryGraph s).Walk b b),
      p.IsCycle ∧
      (∀ e : Edge G, BondEdge s e ↔ s(src G e,dst G e) ∈ p.edges) ∧
      (∀ e : Edge G, edge (src G e) (dst G e) ∈ S → s (tail P e) = true → s (head P e) = true) ∧
      ∃ N : ((GraphModel.graph G).induce {x | x ∉ p.support}).Subgraph, N.IsPerfectMatching := by
  classical
  obtain ⟨M,s,⟨u,ut⟩,⟨v,vf⟩,ct,cf,miss,_,internal⟩ := Branch330.matched_bond_of_not_forcing P S failure
  obtain ⟨e,gate⟩ : ∃ e, BondEdge s e := by
    apply Classical.byContradiction
    intro no
    have same : ∀ e : Edge G, s (left G e) = s (right G e) :=
      fun e => Classical.byContradiction (fun diff => no ⟨e,diff⟩)
    have diff := dual_connected G s same u v
    simp [ut,vf] at diff
  obtain ⟨p,pc,edges⟩ := bond_is_simple_cycle s ct cf gate
  refine ⟨s,src G e,p,pc,edges,miss,matching_of_closed M (fun x hx => ?_)⟩
  have out : ¬∃ e : Edge G, BondEdge s e ∧ atVertex x e := fun h => hx ((support_is_boundary pc edges x).2 h)
  have strict := (off_boundary_iff_strict s x).1 out
  have m : Strict s true (M.mate x) ∨ Strict s false (M.mate x) :=
    strict.imp (internal true x) (internal false x)
  exact fun h => (off_boundary_iff_strict s (M.mate x)).2 m ((support_is_boundary pc edges _).1 h)

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.nice_cycle_of_not_forcing
