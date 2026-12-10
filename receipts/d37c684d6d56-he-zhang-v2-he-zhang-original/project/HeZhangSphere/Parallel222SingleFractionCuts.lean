import HeZhangSphere.Parallel222SingleFractionBands

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem junction_pos {u : Face G} (ur : u ≠ r) : 0 < height P r (corner u)/6 := by
  obtain ⟨v,_,small⟩ := lower_incident_center P r ur
  have md := height_mod P r (corner u)
  simp only [phase] at md
  omega

/-- The two local splices and the inward and outward moves keep the
potential natural-valued. The starting corner is strictly above the root. -/
theorem TracedCommonBands.natural_values {u i j : Face G} {F : Fin n → ℚ}
    (data : TracedCommonBands P r u i j F) (ur : u ≠ r)
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    (ij : c i ≠ c j) (v : Fin n) : ∃ k : ℕ, F v = k := by
  classical
  obtain ⟨m,f,H,rep,bands,_,_,lo,hi,_⟩ := data.potentials
  let d := height P r (corner u)/6
  have pos : 0 < d := junction_pos P r ur
  rcases lt_trichotomy (level P r v) d with lt|eq|gt
  · rw [lo v lt]
    rcases rep.range P r v with same|shift
    · exact ⟨level P r v,same⟩
    · exact ⟨level P r v+1,by simpa [Branch411.initial] using shift⟩
  · have levPos : 1 ≤ level P r v := by omega
    rcases data.junction with ⟨b,x,y,z,_,_,_,_,_,_,_,_,_,_,_,values⟩|⟨b,w,t,_,_,_,_,values⟩
    · rw [values v eq,initial]
      split
      · exact ⟨level P r v-1,(Nat.cast_sub levPos).symm⟩
      · exact ⟨level P r v,by simp⟩
    · rw [values v eq,initial]
      split
      · exact ⟨level P r v+1,by push_cast; rfl⟩
      · exact ⟨level P r v,by simp⟩
  · rw [hi v gt]
    rcases bands.range P r c proper ij v with same|shift
    · exact ⟨level P r v,same⟩
    · exact ⟨level P r v-1,by rw [Nat.cast_sub (by omega)]; exact shift⟩

/-- At every missed level above the junction, both endpoints of each cut
edge lie strictly above the old junction band. The raised full star of
the two-thirds splice cannot contribute an endpoint. -/
theorem TracedCommonBands.upper_boundary {u i j : Face G} {F : Fin n → ℚ}
    (data : TracedCommonBands P r u i j F) {s : Face G → Bool} {k : ℕ}
    (high : height P r (corner u)/6 < k)
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      F (src G e) = (k : ℚ) ∧ F (dst G e) = (k : ℚ)) :
    ∃ H : Fin n → ℚ, PairBands P r i j H ∧ Binary P H ∧
      (∀ v, level P r v ≤ height P r (corner u)/6 → H v = initial P r v) ∧
      (∀ v, height P r (corner u)/6 < level P r v → F v = H v) ∧
      ∀ e : Edge G, s (left G e) ≠ s (right G e) →
        H (src G e) = (k : ℚ) ∧ H (dst G e) = (k : ℚ) := by
  classical
  obtain ⟨m,f,H,rep,bands,bin,fixed,lo,hi,_⟩ := data.potentials
  let d := height P r (corner u)/6
  have strict : (d : ℚ) < k := by exact_mod_cast high
  refine ⟨H,bands,bin,fixed,hi,?_⟩
  intro e diff
  have bd := cut e diff
  have lowImpossible {v} (vk : F v = (k : ℚ)) (old : level P r v < d) : False := by
    have small : (level P r v : ℚ)+1 ≤ d := by exact_mod_cast old
    rw [lo v old] at vk
    rcases rep.range P r v with h|h <;> unfold Branch411.initial at h <;> linarith
  have stays {v} (endpt : atVertex v e) (vk : F v = (k : ℚ)) : d < level P r v := by
    rcases lt_trichotomy (level P r v) d with old|eq|gt
    · exact (lowImpossible vk old).elim
    · have eqF := data.cut_unchanged s k cut e diff v endpt eq
      rw [initial,eq] at eqF
      exact False.elim (strict.ne (eqF.symm.trans vk))
    · exact gt
  exact ⟨(hi _ (stays (.inl rfl) bd.1)).symm.trans bd.1,
    (hi _ (stays (.inr rfl) bd.2)).symm.trans bd.2⟩

/-- Every missed level below either junction is a missed level of the
outgoing repair. The proof also covers the band immediately below the splice. -/
theorem TracedCommonBands.lower_boundary {u i j : Face G} {F : Fin n → ℚ}
    (data : TracedCommonBands P r u i j F)
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    (ij : c i ≠ c j) {s : Face G → Bool} {k : ℕ}
    (low : k < height P r (corner u)/6)
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      F (src G e) = (k : ℚ) ∧ F (dst G e) = (k : ℚ)) :
    ∃ (m : ℕ) (f : Fin n → ℚ), Branch411.Repaired P r m u f ∧
      (∀ v, level P r v < height P r (corner u)/6 → F v = f v) ∧
      ∀ e : Edge G, s (left G e) ≠ s (right G e) →
        f (src G e) = (k : ℚ) ∧ f (dst G e) = (k : ℚ) := by
  obtain ⟨m,f,H,rep,bands,_,_,lo,hi,_⟩ := data.potentials
  let d := height P r (corner u)/6
  have strict : (k : ℚ) < d := by exact_mod_cast low
  refine ⟨m,f,rep,lo,?_⟩
  intro e diff
  have stays {v} (endpt : atVertex v e) (vk : F v = (k : ℚ)) : f v = (k : ℚ) := by
    rcases lt_trichotomy (level P r v) d with old|eq|gt
    · exact (lo v old).symm.trans vk
    · have eqF := data.cut_unchanged s k cut e diff v endpt eq
      rw [initial,eq] at eqF
      exact False.elim (strict.ne (vk.symm.trans eqF))
    · have lev : (d : ℚ)+1 ≤ level P r v := by exact_mod_cast gt
      rw [hi v gt] at vk
      rcases bands.range P r c proper ij v with same|shift <;> unfold initial at * <;> linarith
  exact ⟨stays (.inl rfl) (cut e diff).1,stays (.inr rfl) (cut e diff).2⟩

/-- A missed junction boundary can meet its original level only at
unmoved centroids. Every other endpoint is an actual outward or inward
port in one of the two neighboring original levels. -/
theorem TracedCommonBands.junction_boundary_endpoints {u i j : Face G} {F : Fin n → ℚ}
    (data : TracedCommonBands P r u i j F)
    (c : Face G → ZMod 3) (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e))
    (ij : c i ≠ c j) (s : Face G → Bool)
    (cut : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      F (src G e) = (height P r (corner u)/6 : ℕ) ∧ F (dst G e) = (height P r (corner u)/6 : ℕ)) :
    let d := height P r (corner u)/6
    ∀ e : Edge G, s (left G e) ≠ s (right G e) → ∀ v, atVertex v e →
      (level P r v + 1 = d ∧ F v = initial P r v + 1) ∨
      (level P r v = d ∧ F v = initial P r v) ∨
      (level P r v = d + 1 ∧ F v = initial P r v - 1) := by
  obtain ⟨_,f,H,rep,bands,_,_,lo,hi,_⟩ := data.potentials
  dsimp only
  let d := height P r (corner u)/6
  intro e diff v atV
  have fv : F v = (d : ℚ) := atV.elim (· ▸ (cut e diff).1) (· ▸ (cut e diff).2)
  rcases lt_trichotomy (level P r v) d with lt|eq|gt
  · have low : (level P r v : ℚ) < d := by exact_mod_cast lt
    rcases rep.range P r v with same|raised
    · rw [lo v lt,same,Branch411.initial] at fv
      linarith
    · have eq : F v = initial P r v + 1 := (lo v lt).trans raised
      exact .inl ⟨by exact_mod_cast (show (level P r v : ℚ)+1 = d by simp only [initial] at eq; linarith),eq⟩
  · exact .inr (.inl ⟨eq, data.cut_unchanged s d cut e diff v atV eq⟩)
  · have high : (d : ℚ) < level P r v := by exact_mod_cast gt
    rcases bands.range P r c proper ij v with same|lowered
    · rw [hi v gt,same,initial] at fv
      linarith
    · have eq : F v = initial P r v - 1 := (hi v gt).trans lowered
      exact .inr (.inr ⟨by exact_mod_cast (show (level P r v : ℚ) = (d : ℚ)+1 by simp only [initial] at eq; linarith),eq⟩)

#print axioms TracedCommonBands.natural_values
#print axioms TracedCommonBands.upper_boundary
#print axioms TracedCommonBands.lower_boundary
#print axioms TracedCommonBands.junction_boundary_endpoints
end HeZhang.FacialMap.Sphere.Branch222
