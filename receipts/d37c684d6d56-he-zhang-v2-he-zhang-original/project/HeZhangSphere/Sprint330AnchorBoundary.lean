import HeZhangSphere.NiceCycle

namespace HeZhang.FacialMap.Sphere.Branch330

open scoped Classical

variable {n : ℕ} {G : Map n} (P : Bipartition G)

/-- An anchor on a level cut requires two distinct zero-load edges incident to it.
The cubic boundary parity applies even when the two shores are disconnected. -/
theorem level_anchor_boundary_requires_two_zero_loads {x : Fin n} {F : Fin n → ℚ}
    {s : Face G → Bool} {k : ℚ}
    (boundary : ∀ e : Edge G, BondEdge s e → F (src G e) = k ∧ F (dst G e) = k)
    (onBoundary : ∃ e : Edge G, BondEdge s e ∧ atVertex x e) :
    ∃ e d : Edge G, e ≠ d ∧ BondEdge s e ∧ BondEdge s d ∧
      atVertex x e ∧ atVertex x d ∧ load P F e = 0 ∧ load P F d = 0 := by
  obtain ⟨e, crossing, incident⟩ := onBoundary
  have mem : e ∈ incidentBondEdges s x :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ e, crossing, incident⟩
  have two := (even_boundary_degree s x).resolve_left
    (Finset.card_pos.mpr ⟨e, mem⟩).ne'
  obtain ⟨a, d, distinct, pair⟩ := Finset.card_eq_two.mp two
  have crossingAt {f : Edge G} (hf : f ∈ incidentBondEdges s x) :
      BondEdge s f ∧ atVertex x f ∧ load P F f = 0 := by
    obtain ⟨_, cross, atX⟩ := Finset.mem_filter.mp hf
    obtain ⟨srcValue, dstValue⟩ := boundary f cross
    exact ⟨cross, atX, by simp [load, srcValue, dstValue]⟩
  have aMem : a ∈ incidentBondEdges s x := by rw [pair]; simp
  have dMem : d ∈ incidentBondEdges s x := by rw [pair]; simp
  obtain ⟨ac, ai, az⟩ := crossingAt aMem
  obtain ⟨dc, di, dz⟩ := crossingAt dMem
  exact ⟨a, d, distinct, ac, dc, ai, di, az, dz⟩

/-- With at most one zero-load edge at the anchor, every incident face
has the same shore label and every incident edge stays on that shore. -/
theorem level_anchor_off_boundary_of_at_most_one_zero_load {x : Fin n} {F : Fin n → ℚ}
    {s : Face G → Bool} {k : ℚ}
    (boundary : ∀ e : Edge G, BondEdge s e → F (src G e) = k ∧ F (dst G e) = k)
    (uniqueZero : ∀ e d : Edge G, atVertex x e → atVertex x d →
      load P F e = 0 → load P F d = 0 → e = d) :
    (∀ e : Edge G, atVertex x e → s (left G e) = s (right G e)) ∧
      (∀ u : Face G, x ∈ u.val → Strict s (s u) x) := by
  have off : ¬∃ e : Edge G, BondEdge s e ∧ atVertex x e := by
    intro onBoundary
    obtain ⟨e, d, distinct, _, _, ei, di, ez, dz⟩ :=
      level_anchor_boundary_requires_two_zero_loads P boundary onBoundary
    exact distinct (uniqueZero e d ei di ez dz)
  refine ⟨fun e incident => Classical.byContradiction (fun cross => off ⟨e, cross, incident⟩), ?_⟩
  intro u xu
  rcases (off_boundary_iff_strict s x).mp off with strict | strict
  all_goals rw [strict u xu]; exact strict

/-- At a missed junction, the full anchor load determines the shore of
the anchor from any incident face and rules out every incident cut edge. -/
theorem fractional_junction_anchor_strict {x : Fin n} {F : Fin n → ℚ}
    {s : Face G → Bool} {k : ℕ}
    (full : ∀ e : Edge G, atVertex x e → load P F e = 1)
    (boundary : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      F (src G e) = (k : ℚ) ∧ F (dst G e) = (k : ℚ)) :
    (∀ e : Edge G, s (left G e) ≠ s (right G e) → ¬atVertex x e) ∧
      (∀ u : Face G, x ∈ u.val → Strict s (s u) x) := by
  obtain ⟨off, strict⟩ := level_anchor_off_boundary_of_at_most_one_zero_load P boundary
    (fun e _ ei _ ez _ => False.elim (zero_ne_one (ez.symm.trans (full e ei))))
  exact ⟨fun e crossing incident => crossing (off e incident), strict⟩

/-- The fully loaded fractional anchor cannot lie on a junction cut edge
or be incident to faces on opposite shores. -/
theorem fractional_junction_anchor_boundary_excluded {x : Fin n} {F : Fin n → ℚ}
    {s : Face G → Bool} {k : ℕ}
    (full : ∀ e : Edge G, atVertex x e → load P F e = 1)
    (boundary : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      F (src G e) = (k : ℚ) ∧ F (dst G e) = (k : ℚ)) :
    ¬((∃ e : Edge G, BondEdge s e ∧ atVertex x e) ∨
      ∃ f g : Face G, x ∈ f.val ∧ x ∈ g.val ∧ s f ≠ s g) := by
  obtain ⟨off, strict⟩ := fractional_junction_anchor_strict P full boundary
  rintro (⟨e, crossing, incident⟩ | ⟨f, g, xf, xg, opposite⟩)
  · exact off e crossing incident
  · exact opposite (strict f xf g xg).symm

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.level_anchor_boundary_requires_two_zero_loads
#print axioms HeZhang.FacialMap.Sphere.Branch330.level_anchor_off_boundary_of_at_most_one_zero_load
#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_junction_anchor_strict
#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_junction_anchor_boundary_excluded
