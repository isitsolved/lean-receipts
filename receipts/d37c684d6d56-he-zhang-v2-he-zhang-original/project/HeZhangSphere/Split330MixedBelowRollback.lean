import HeZhangSphere.Branch330MixedRemaining
import HeZhangSphere.Parallel330MixedIntegerRim

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam Branch411

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Below the splice, a cut that avoids the next-band lowered black tip
rolls back to the source potential. Every far face still has a strictly
high witness for that potential. The paired white tip cannot be on the cut. -/
theorem MixedRepairs.rollback_below_anchor
    {t u : Face G} {f g p F : Fin n → ℚ} (rep : MixedRepairs P r t u f g p)
    {x : Fin n} (anchor : level P r x = height P r (corner u)/6)
    (join : F = anchorPotential P (Branch222.combine (Branch600.initial P r) f
      (Branch222.combine (Branch600.initial P r) g p)) x)
    (full : ∀ e, atVertex x e → load P F e = 1) (occ : ∀ q, 0 < occupancyQ P F q)
    {s : Face G → Bool} {j : ℕ} (below : j+1 < level P r x)
    (bound : MissedLevel (G := G) F j s)
    (avoid : ∀ v, P.part v = false → level P r v = j+2 →
      g v ≠ Branch600.initial P r v → ∀ e : Edge G, atVertex v e →
      s (left G e) = s (right G e)) :
    ∃ m, Repaired P r m u f ∧ MissedLevel (G := G) f j s ∧
      ∀ q : Face G, s q = !s r ↔ ∃ v ∈ q.val, repairedHigh r f s (j+1) v = true := by
  classical
  let k : ℚ := (j : ℚ)+1
  let H := Branch222.combine (Branch600.initial P r) f g
  obtain ⟨m,ray⟩ := rep.source
  have projected : MixedLevelCut H s k :=
    (rep.boundary_reductions (join ▸ full) (join ▸ bound)).1
      (by rw [←anchor]; dsimp [k]; exact_mod_cast below)
  have nextWhite (v : Fin n) (white : P.part v = true) (hv : level P r v = j+2)
      (moved : g v ≠ Branch600.initial P r v) :
      ∀ e : Edge G, atVertex v e → s (left G e) = s (right G e) := by
    rcases rep.aBands (j+1+1) with fixed|⟨a,d,b,w,mv,bk,wk,values⟩
    · exact (moved (fixed v (by omega))).elim
    have vb : v ≠ b := fun e => by simp [e,mv.start.black] at white
    have vw : v = w := by
      by_contra ne
      exact moved (by simpa [vb,ne] using values v (by omega))
    subst v
    have cut' : MixedLevelCut H s ((j+1 : ℕ) : ℚ) := by
      rw [Nat.cast_add,Nat.cast_one]
      exact projected
    exact (mixed_next_inward_white_off_boundary P r ray rep.aBands cut' mv wk values).1
  have noShift (v : Fin n) (h : H v = k) (moved : g v ≠ Branch600.initial P r v) :
      level P r v = j+2 := by
    have vf := (mixed_vertex_disjoint P r ray rep.aBands v).resolve_right moved
    have vg := (rep.aBands.range P r v).resolve_left moved
    have eq : (level P r v : ℚ) = (j : ℚ)+2 := by
      unfold H Branch222.combine at h
      rw [vf,vg,Branch600.initial] at h
      dsimp [k] at h
      linarith
    exact_mod_cast eq
  have cut : MissedLevel (G := G) f j s := by
    intro e cross
    have undo (v : Fin n) (atV : atVertex v e) (hv : H v = k) : f v = k := by
      by_cases fixed : g v = Branch600.initial P r v
      · simpa [H,Branch222.combine,fixed] using hv
      have band := noShift v hv fixed
      cases color : P.part v
      · exact (cross (avoid v color band fixed e atV)).elim
      · exact (cross (nextWhite v color band fixed e atV)).elim
    exact ⟨undo _ (.inl rfl) (projected e cross).1,undo _ (.inr rfl) (projected e cross).2⟩
  refine ⟨m,ray,cut,fun q => ⟨?_,?_⟩⟩
  · intro side
    obtain ⟨v,vq,pure,off⟩ := occupied_strict P bound q (occ q)
    have high : k < f v := by
      by_contra! low
      have fBound : (level P r v : ℚ) ≤ f v := by
        rcases ray.range P r v with a|a <;> unfold Branch411.initial at a <;> linarith
      have vBand : level P r v ≤ j+1 := by
        have := fBound.trans low
        dsimp [k] at this
        exact_mod_cast this
      have vx : v ≠ x := fun e => by subst v; omega
      have pFix := rep.bLow v (by rw [←anchor]; omega)
      have FH : F v = H v := by simp [join,H,anchorPotential,Branch222.combine,vx,pFix]
      have hf : H v ≤ f v := by
        rcases rep.aBands.range P r v with a|a <;> unfold H Branch222.combine <;> linarith
      have hlt : H v < k := lt_of_le_of_ne (hf.trans low) (FH ▸ off)
      have sr := mixed_source_inward_low_shore P r ray rep.aBands projected v hlt q vq
      cases co : s r <;> simp [co,sr] at side
    exact ⟨v,vq,decide_eq_true ⟨by simpa [k,Nat.cast_add,Nat.cast_one] using high,side ▸ pure⟩⟩
  · rintro ⟨v,vq,hv⟩
    exact (of_decide_eq_true hv).2 q vq

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.MixedRepairs.rollback_below_anchor
