import HeZhangSphere.Parallel330MixedCut
import HeZhangSphere.Parallel330MixedIntegerRim

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} {P : Bipartition G} {r s u : Face G}

/-- At a positive omitted level below the fractional splice, including the
integer saddle's own level in the integer-first order, the actual A
rhombus of the current band is strictly on the root shore. All originally
selected crossings use a common outgoing white gate or a common inward
black gate from the adjacent original bands. -/
theorem MixedRepairs.below_junction_gate_profile {f h z : Fin n → ℚ}
    (rep : MixedRepairs P r s u f h z) {F : Fin n → ℚ} {x : Fin n}
    (eq : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) h z)) x)
    (full : ∀ e, atVertex x e → load P F e = 1)
    {d : Face G → Bool} {k : ℕ} (positive : 0 < k)
    (belowSplice : k < height P r (corner u)/6) (bd : MixedLevelCut F d (k : ℚ)) :
    (∀ v, level P r v = k → h v ≠ initial P r v → Strict d (d r) v) ∧
    ∃ L U : Finset (Fin n), L.card ≤ 1 ∧ U.card ≤ 1 ∧
      (∀ v ∈ L, P.part v = true ∧ level P r v+1 = k ∧ f v = initial P r v+1) ∧
      (∀ v ∈ U, P.part v = false ∧ level P r v = k+1 ∧ h v = initial P r v-1) ∧
      ∀ e : Edge G, selected P r e → d (left G e) ≠ d (right G e) →
        (∃ v ∈ L, atVertex v e) ∨ ∃ v ∈ U, atVertex v e := by
  have cut := (rep.boundary_reductions (eq ▸ full) (eq ▸ bd)).1
    (show (k : ℚ) < (height P r (corner u)/6 : ℕ) by exact_mod_cast belowSplice)
  obtain ⟨_,ray⟩ := rep.source
  refine ⟨?_,mixed_source_inward_crossings P r ray rep.aBands cut⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  intro v band moved
  exact mixed_current_inward_root P r ray rep.aBands (by simpa [MixedLevelCut] using cut) band moved

/-- Below the splice, an exceptional low face on the far shore forces
the fractional source terminal onto that same shore. -/
theorem MixedRepairs.low_exception_takes_splice {f h z F : Fin n → ℚ}
    (rep : MixedRepairs P r s u f h z) {x : Fin n}
    (eq : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) h z)) x)
    (full : ∀ e, atVertex x e → load P F e = 1)
    {d : Face G → Bool} {j : ℕ}
    (below : j+1 < height P r (corner u)/6)
    (cut : MixedLevelCut F d ((j : ℚ)+1))
    {g : Face G} (low : height P r (corner g) ≤ 6*(j+1)) (far : d g ≠ d r) :
    d g = d u := by
  have projected := (rep.boundary_reductions (eq ▸ full) (eq ▸ cut)).1
    (by exact_mod_cast below)
  obtain ⟨_,ray⟩ := rep.source
  exact mixed_low_exception_takes_terminal P r ray rep.aBands projected low far

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.MixedRepairs.below_junction_gate_profile

#print axioms HeZhang.FacialMap.Sphere.Branch330.MixedRepairs.low_exception_takes_splice
