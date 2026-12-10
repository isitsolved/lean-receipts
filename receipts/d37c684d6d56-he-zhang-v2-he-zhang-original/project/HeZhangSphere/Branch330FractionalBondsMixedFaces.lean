import HeZhangSphere.Branch330FractionalBondsLower
import HeZhangSphere.Parallel330MixedRepairs

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Branch411
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Below both mixed repairs and their one-band overlaps, the actual
filled support has the repaired source cut. Every far-side face has a
high witness for the source potential, including those at the anchor. -/
theorem mixed_lowest_band_faces {t u : Face G} {f g p : Fin n → ℚ}
    (rep : MixedRepairs P r t u f g p) {x : Fin n}
    (anchor : level P r x = height P r (corner u)/6)
    {F : Fin n → ℚ}
    (join : F = anchorPotential P
      (Branch222.combine (Branch600.initial P r) f (Branch222.combine (Branch600.initial P r) g p)) x)
    (full : ∀ e, atVertex x e → load P F e = 1) (occ : ∀ q, 0 < occupancyQ P F q)
    {s : Face G → Bool} {j : ℕ} (belowT : j+2 < height P r (corner t)/6)
    (belowU : j+1 < level P r x) (bound : MissedLevel (G := G) F j s) :
    MissedLevel (G := G) f j s ∧
    ∀ q : Face G, s q = !s r ↔ ∃ v ∈ q.val, repairedHigh r f s (j+1) v = true := by
  classical
  let h := j+1
  let Q := (h : ℚ)
  obtain ⟨m,source⟩ := rep.source
  have signedJoin (v : Fin n) : F v =
      f v + (g v - Branch600.initial P r v) + (p v - Branch600.initial P r v) + if v = x then signed P x else 0 := by
    rw [join,anchorPotential]
    simp only [Branch222.combine]
    by_cases vx : v = x <;> simp [vx] <;> ring
  have decideLower (v : Fin n) :
      (g v = Branch600.initial P r v ∧ p v = Branch600.initial P r v) ∨
      (g v - Branch600.initial P r v + (p v - Branch600.initial P r v) = -1 ∧ h+2 ≤ level P r v) := by
    rcases rep.inwardDisjoint v with ga|pa
    · by_cases pb : p v = Branch600.initial P r v
      · exact .inl ⟨ga,pb⟩
      have lv : height P r (corner u)/6 < level P r v :=
        lt_of_not_ge (fun hv => pb (rep.bLow v hv))
      have eq := (rep.bBands.range P r v).resolve_left pb
      exact .inr ⟨by rw [ga,eq]; ring,by omega⟩
    · by_cases ga : g v = Branch600.initial P r v
      · exact .inl ⟨ga,pa⟩
      have lv : height P r (corner t)/6 ≤ level P r v :=
        le_of_not_gt (fun hv => ga (rep.aLow v hv))
      have eq := (rep.aBands.range P r v).resolve_left ga
      exact .inr ⟨by rw [pa,eq]; ring,by omega⟩
  have equivalent {v : Fin n} (vx : v ≠ x) : F v = f v ∨ (Q < F v ∧ Q < f v) := by
    have fv := signedJoin v
    rw [if_neg vx,add_zero] at fv
    rcases decideLower v with ⟨ga,pa⟩|⟨one,lev⟩
    · exact .inl (by rw [fv,ga,pa]; ring)
    have lower : Q+2 ≤ (level P r v : ℚ) := by
      dsimp only [Q]
      exact_mod_cast lev
    have initLow : Branch600.initial P r v ≤ f v := by
      rcases source.range P r v with ev|ev <;> unfold Branch600.initial Branch411.initial at * <;> linarith
    change Q + 2 ≤ Branch600.initial P r v at lower
    exact .inr ⟨by linarith,by linarith⟩
  have noX {e : Edge G} (cross : s (left G e) ≠ s (right G e)) : ¬atVertex x e := by
    intro xe
    have bad := full e xe
    obtain ⟨a,b⟩ := bound e cross
    simp [load,a,b] at bad
  have cut : MissedLevel (G := G) f j s := by
    intro e cross
    have off := noX cross
    obtain ⟨a,b⟩ := bound e cross
    have transfer {v : Fin n} (vx : v ≠ x) (atH : F v = (j : ℚ)+1) : f v = (j : ℚ)+1 := by
      rcases equivalent vx with same|⟨gt,_⟩
      · exact same ▸ atH
      · change ((j+1 : ℕ) : ℚ) < F v at gt
        rw [atH,Nat.cast_add,Nat.cast_one] at gt
        exact False.elim ((lt_irrefl _) gt)
    exact ⟨transfer (fun eq => off (.inl eq)) a,transfer (fun eq => off (.inr eq)) b⟩
  have oldAnchor : Q < f x := by
    have init := (source.invariants P r).2.1 x (by omega)
    rw [init,Branch411.initial]
    dsimp [Q,h]
    exact_mod_cast belowU
  refine ⟨cut,fun q => ?_⟩
  constructor
  · intro side
    have flat (e : Edge G) (cross : s (left G e) ≠ s (right G e)) :
        F (src G e) = Q ∧ F (dst G e) = Q := by
      simpa only [Q,h,Nat.cast_add,Nat.cast_one] using bound e cross
    obtain ⟨v,vq,pure,off⟩ := occupied_strict P flat q (occ q)
    have highV : Q < f v := by
      by_cases vx : v = x
      · exact vx ▸ oldAnchor
      rcases equivalent vx with same|⟨_,high⟩
      · apply lt_of_le_of_ne _ (same ▸ off).symm
        apply le_of_not_gt
        intro fLow
        have below : f v < (j : ℚ)+1 := by simpa only [Q,h,Nat.cast_add,Nat.cast_one] using fLow
        have clash := (source.low_shore P r j s cut v below q vq).symm.trans side
        cases b : s r <;> simp [b] at clash
      · exact high
    exact ⟨v,vq,decide_eq_true ⟨highV,side ▸ pure⟩⟩
  · rintro ⟨v,vq,m⟩
    exact (of_decide_eq_true m).2 q vq

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_lowest_band_faces
