import HeZhangSphere.SeamPeel
import HeZhangSphere.SeamMatching

namespace HeZhang.FacialMap.Sphere.Seam
variable {n : Nat} {G : Map n} {R : Fin n → Bool}

private theorem orbit_three {α : Type} [Fintype α] (size : Fintype.card α = 3)
    (r : α ≃ α) (nf : ∀ a, r a ≠ a) {T : α → Prop} {a : α} (start : T a)
    (step : ∀ d, T d → T (r d)) : ∀ d, T d := by
  classical
  have existsThird : ∃ c : α, c ≠ a ∧ c ≠ r a := by
    by_contra! no
    have sub : Finset.univ ⊆ ({a,r a} : Finset α) := by
      intro z _; by_cases h : z = a
      · simp [h]
      · simp [no z h]
    have le := Finset.card_le_card sub
    simp [size,Ne.symm (nf a)] at le
  obtain ⟨c,ca,cr⟩ := existsThird
  have eq : ({a,r a,c} : Finset α) = Finset.univ := Finset.eq_univ_of_card _ (by
    simp [size,Ne.symm (nf a),Ne.symm ca,Ne.symm cr])
  have cases' (d : α) : d = a ∨ d = r a ∨ d = c := by
    have m : d ∈ ({a,r a,c} : Finset α) := eq ▸ Finset.mem_univ d
    simpa only [Finset.mem_insert,Finset.mem_singleton] using m
  have nxt : r (r a) = c := by
    rcases cases' (r (r a)) with h|h|h
    · rcases cases' (r c) with e|e|e
      · exact False.elim (cr (r.injective (e.trans h.symm)))
      · exact False.elim (ca (r.injective e))
      · exact False.elim (nf c e)
    · exact False.elim (nf _ h)
    · exact h
  intro d
  rcases cases' d with e|e|e
  · exact e ▸ start
  · exact e ▸ step _ start
  · exact e ▸ nxt ▸ step _ (step _ start)

private theorem differing_neighbors {M N : Perfect G} {u ext i j : Fin n}
    (opts : ∀ z ∈ G.neighbors u, z = ext ∨ z = i ∨ z = j)
    (wall : M.mate u = ext ↔ N.mate u = ext) (diff : M.mate u ≠ N.mate u) :
    M.mate i ≠ N.mate i ∧ M.mate j ≠ N.mate j := by
  have m : M.mate u ≠ ext := fun e => diff (e.trans (wall.mp e).symm)
  have n' : N.mate u ≠ ext := fun e => diff ((wall.mpr e).trans e.symm)
  have neigh {v : Fin n} (h : M.mate u = v ∨ N.mate u = v) : M.mate v ≠ N.mate v := by
    intro same
    rcases h with e|e
    · obtain z : N.mate v = u := same.symm.trans (e ▸ M.invol u)
      exact diff (e.trans (z ▸ N.invol v).symm)
    · obtain z : M.mate v = u := same.trans (e ▸ N.invol u)
      exact diff ((z ▸ M.invol v).trans e.symm)
  rcases (opts _ (M.adjacent u)).resolve_left m with hi|hj <;>
    rcases (opts _ (N.adjacent u)).resolve_left n' with gi|gj
  · exact False.elim (diff (hi.trans gi.symm))
  · exact ⟨neigh (Or.inl hi),neigh (Or.inr gj)⟩
  · exact ⟨neigh (Or.inr gi),neigh (Or.inl hj)⟩
  · exact False.elim (diff (hj.trans gj.symm))

/-- Agreement at the matched gate propagates all the way round the
unselected six-cycle once the choices at the next seam have been fixed. -/
theorem extend_agreement (P : Bipartition G) (three : boundaryLength (G := G) R = 3)
    (big : largeShore R) (t : ∀ d : Gate G R, Strip d) {M N : Perfect G}
    (onGates : ∀ d : Gate G R, M.mate (x d) = y d → N.mate (x d) = y d)
    (deeper : ∀ v, deepShore t v = true → M.mate v = N.mate v) :
    ∀ v, R v = true → M.mate v = N.mate v := by
  classical
  let agree (v : Fin n) := M.mate v = N.mate v
  have even (d : Gate G R) (diff : ¬agree (x d)) :=
    differing_neighbors (fun _ hz => port_neighbors three t d hz) (gate_status P R three onGates d) diff
  have odd (d : Gate G R) (diff : ¬agree (t d).inner) :
      ¬agree (x d) ∧ ¬agree (x (t d).next) := by
    let w := deepNeighbor t d
    have same : M.mate w = N.mate w := deeper _ (deepNeighbor_mem P three big t d)
    have iff' (m : Perfect G) : m.mate (t d).inner = w ↔ m.mate w = (t d).inner :=
      ⟨fun h => h ▸ m.invol _,fun h => h ▸ m.invol _⟩
    apply differing_neighbors (ext := w) _ ((iff' M).trans ((show (M.mate w = _) ↔ (N.mate w = _) by rw [same]).trans (iff' N).symm)) diff
    intro z hz; rcases inner_neighbors P three big t d hz with h|h|h <;> tauto
  have follows (d : Gate G R) (ax : agree (x d)) : agree (x ((rotation t) d)) := by
    have mid : agree (t d).inner := by_contra (fun ne => (odd d ne).1 ax)
    by_contra ne
    have bad := (even ((rotation t) d) ne).2
    rw [(rotation t).symm_apply_apply] at bad
    exact bad mid
  obtain ⟨a,ma,_⟩ := gate_choice P R three M
  have seed : agree (x a) := ma.trans (onGates a ma).symm
  have card : Fintype.card (Gate G R) = 3 := (Fintype.card_coe _).trans three
  have all := orbit_three card (rotation t) (fun d => (t d).moved) seed follows
  intro v hv
  by_cases hx : ∃ d : Gate G R, v = x d
  · obtain ⟨d,rfl⟩ := hx; exact all d
  by_cases hi : ∃ d : Gate G R, v = (t d).inner
  · obtain ⟨d,rfl⟩ := hi; exact by_contra (fun ne => (odd d ne).1 (all d))
  exact deeper _ (decide_eq_true ⟨hv,fun d eq => hx ⟨d,eq⟩,fun d eq => hi ⟨d,eq⟩⟩)

end HeZhang.FacialMap.Sphere.Seam
#print axioms HeZhang.FacialMap.Sphere.Seam.extend_agreement
