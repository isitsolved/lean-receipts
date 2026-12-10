import HeZhangSphere.BondHalf

namespace HeZhang.FacialMap.Sphere
variable {n : ℕ} {G : Map n}

private def rimOther (x : Fin n) (e : Edge G) :=
  if src G e = x then dst G e else src G e

private theorem rim_other_cross {e : Edge G} {x : Fin n}
    (h : atVertex x e) :
    rimOther x e ∈ G.neighbors x ∧ atVertex (rimOther x e) e ∧
      rimOther (rimOther x e) e = x ∧ e.val.val = edge x (rimOther x e) := by
  have lt : src G e < dst G e := e.property
  have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
  have leftOut : rimOther (src G e) e = dst G e := by simp [rimOther]
  have rightOut : rimOther (dst G e) e = src G e := by simp [rimOther,lt.ne]
  rcases h with a|b
  · subst x
    rw [leftOut,rightOut]
    refine ⟨adj,Or.inr rfl,rfl,?_⟩
    change (src G e,dst G e) = _
    simp [edge,lt.le]
  · subst x
    rw [rightOut,leftOut]
    refine ⟨G.symmetric _ _ adj,Or.inl rfl,rfl,?_⟩
    change (src G e,dst G e) = _
    simp [edge,not_le_of_gt lt]

/-- With the complement already matched, either oriented half extends it to
a perfect matching of the entire graph. -/
theorem forcing_contradiction_of_missed_half (P : Bipartition G) (S : List (Fin n × Fin n))
    (s : Face G → Bool) (atLeast : ∃ e, BondEdge s e) (M : Perfect G)
    (internal : ∀ b x, Strict s b x → Strict s b (M.mate x))
    (missed : ∀ e, orientedCrossing P s true e → edge (src G e) (dst G e) ∉ S) :
    ¬forcing G S := by
  classical
  let live (x : Fin n) := ∃ e : Edge G, BondEdge s e ∧ atVertex x e
  have available (b : Bool) (x : Fin n) (h : live x) : ∃ w : Edge G, incidentHalf P s b x = {w} :=
    Finset.card_eq_one.mp (exactly_one_incident_half P s b x h)
  let gate (b : Bool) (x : Fin n) (h : live x) := (available b x h).choose
  have selected (b x) (h : live x) :
      atVertex x (gate b x h) ∧ orientedCrossing P s b (gate b x h) := by
    have mem : gate b x h ∈ incidentHalf P s b x := (available b x h).choose_spec.symm ▸ Finset.mem_singleton_self _
    exact (Finset.mem_filter.mp mem).2
  have unique {b x} (h : live x) {d : Edge G} (dx : atVertex x d) (db : orientedCrossing P s b d) :
      d = gate b x h := by
    have mem : d ∈ incidentHalf P s b x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,dx,db⟩
    exact Finset.mem_singleton.mp ((available b x h).choose_spec ▸ mem)
  let mate (b : Bool) (x : Fin n) := if h : live x then rimOther x (gate b x h) else M.mate x
  have preserves {x : Fin n} (h : ¬live x) : ¬live (M.mate x) := by
    have pure := (off_boundary_iff_strict s x).1 h
    exact (off_boundary_iff_strict s (M.mate x)).2 (pure.imp (internal true x) (internal false x))
  let N (b : Bool) : Perfect G := {
    mate := mate b
    adjacent := fun x => by
      by_cases h : live x
      · rw [show mate b x = rimOther x (gate b x h) by simp [mate,h]]
        exact (rim_other_cross (selected b x h).1).1
      · simpa [mate,h] using M.adjacent x
    invol := fun x => by
      by_cases h : live x
      · let d := gate b x h
        have t := (selected b x h).2
        have cross := (oriented_is_crossing P s d).2 (by
          cases b
          · exact Or.inr t
          · exact Or.inl t)
        have both := rim_other_cross (selected b x h).1
        have z : live (rimOther x d) := ⟨d,cross,both.2.1⟩
        have eq := unique z both.2.1 t
        rw [show mate b x = rimOther x d by simp [mate,h,d],
          show mate b (rimOther x d) = rimOther (rimOther x d) (gate b (rimOther x d) z) by simp [mate,z],
          ←eq]
        exact both.2.2.1
      · simpa [mate,h,preserves h] using M.invol x }
  have disj {d : Edge G} (a : orientedCrossing P s true d) (b : orientedCrossing P s false d) : False :=
    Bool.noConfusion (a.1.symm.trans b.1)
  intro forcing
  have agree := forcing (N true) (N false) (fun x hit => by
    by_cases h : live x
    · let d := gate true x h
      have sel := (selected true x h).2
      have edgeD : d.val.val = edge x ((N true).mate x) := by
        have a := (rim_other_cross (selected true x h).1).2.2.2
        change _ = edge x (mate true x)
        rw [show mate true x = rimOther x d by simp [mate,h,d]]
        exact a
      have pair : d.val.val = edge (src G d) (dst G d) := by
        change (src G d,dst G d) = _
        have l : src G d < dst G d := d.property
        simp only [edge,if_pos l.le]
      exact False.elim (missed d sel ((edgeD.symm.trans pair) ▸ hit))
    · change mate false x = mate true x
      simp [mate,h])
  obtain ⟨e,ec⟩ := atLeast
  let x := src G e
  have hx : live x := ⟨e,ec,Or.inl rfl⟩
  let t := gate true x hx
  let f := gate false x hx
  have th : atVertex x t ∧ orientedCrossing P s true t := selected true x hx
  have fh : atVertex x f ∧ orientedCrossing P s false f := selected false x hx
  have same : rimOther x f = rimOther x t := by simpa [N,mate,x,hx,t,f] using agree x
  have ne : x ≠ rimOther x t := by
    intro eq
    have a := (rim_other_cross th.1).1
    change rimOther x t ∈ G.neighbors x at a
    rw [←eq] at a
    exact (G.simple x).2 a
  have tf : t = f := primal_pair_unique ne th.1 (rim_other_cross th.1).2.1 fh.1
    (same ▸ (rim_other_cross fh.1).2.1)
  exact disj th.2 (tf.symm ▸ fh.2)

/-- The omitted-half condition is equivalent to failure of the original
inclusion definition. Both directions refer to actual perfect matchings
of the same graph. -/
theorem not_forcing_iff_missed_half (P : Bipartition G) (S : List (Fin n × Fin n)) :
    ¬forcing G S ↔ ∃ (M : Perfect G) (s : Face G → Bool),
      (∃ e, BondEdge s e) ∧
      (∀ b x, Strict s b x → Strict s b (M.mate x)) ∧
      (∀ e, orientedCrossing P s true e → edge (src G e) (dst G e) ∉ S) := by
  constructor
  · intro failure
    obtain ⟨M,s,⟨f,sf⟩,⟨g,sg⟩,_,_,coverage,_,internal⟩ :=
      Branch330.matched_bond_of_not_forcing P S failure
    have h : ∃ e, BondEdge s e := by
      apply Classical.byContradiction
      intro no
      have eq := dual_connected G s (fun e => Classical.byContradiction (fun diff => no ⟨e,diff⟩)) f g
      simp [sf,sg] at eq
    refine ⟨M,s,h,internal,fun e cross selected => ?_⟩
    have bad := coverage e selected cross.1
    have no := cross.2
    simp [bad] at no
  · rintro ⟨M,s,live,internal,missed⟩
    exact forcing_contradiction_of_missed_half P S s live M internal missed


end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.forcing_contradiction_of_missed_half
#print axioms HeZhang.FacialMap.Sphere.not_forcing_iff_missed_half
