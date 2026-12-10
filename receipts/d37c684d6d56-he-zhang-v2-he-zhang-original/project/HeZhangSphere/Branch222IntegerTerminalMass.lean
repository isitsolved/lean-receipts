import HeZhangSphere.Branch222IntegerTerminal

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch411
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- On the unmodified shore there are no pure black centroids at the
threshold. A black centroid at that threshold always meets a lower
corner on the root shore. -/
theorem original_plateau_white {s k} (cut : BoundaryAt s (level P r) k)
    {v : Fin n} (atK : level P r v = k) (pure : Strict s (!s r) v) : P.part v = true := by
  cases b : P.part v
  · obtain ⟨q,vq,hq⟩ := black_has_low_corner P r b
    have mod := height_mod P r (corner q)
    simp only [phase] at mod
    have qh : height P r (corner q) = 6*k := by unfold level at atK; omega
    have wrong := (low_corner_root P r cut qh.le).symm.trans (pure q vq)
    cases c : s r <;> simp [c] at wrong
  · rfl

/-- The original high perimeter records the restored charge and the
exact number of white ears. -/
theorem original_ear_mass {s k} (cut : BoundaryAt s (level P r) k) :
    (boundaryLength (G := G) (highShore P r s k) : ℤ) =
      3*((lowWhites P r s k).card - charge P s (!s r)) := by
  classical
  let R := highShore P r s k
  have closed (x y) (hx : R x = true) (adj : y ∈ G.neighbors x) (hy : k+1 ≤ level P r y) : R y = true := by
    obtain ⟨f,_,_,xf,yf,_,_⟩ := edge_faces adj
    have sx := (of_decide_eq_true hx).2 f xf
    exact decide_eq_true ⟨by omega,fun t yt => (strict_off_level cut (by omega : level P r y ≠ k)
      (f := f) yf t yt).trans sx⟩
  have mass := corrected_charge_of_order P (level P r) (fun x y xy xb => by
    rcases level_step r xy xb with e|e <;> omega) (k+1) R s (!s r)
      (fun _ h => (of_decide_eq_true h).1) closed
  have count : ((lowWhites P r s k).card : ℤ) =
      ∑ x : Fin n, if P.part x = true ∧ level P r x = k ∧ Strict s (!s r) x then 1 else 0 := by
    simp [lowWhites,plateauWhites]
  have corr : correction P s (!s r) R = -((lowWhites P r s k).card : ℤ) := by
    rw [count,←Finset.sum_neg_distrib]
    unfold correction
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : Strict s (!s r) x
    · have ge : k ≤ level P r x := by
        apply le_of_not_gt
        intro low
        obtain ⟨y,adj⟩ := List.exists_mem_of_length_pos (l := G.neighbors x) (by rw [G.cubic]; decide)
        obtain ⟨g,_,_,xg,_,_,_⟩ := edge_faces adj
        have bad := (low_strict_root P r cut low g xg).symm.trans (h g xg)
        cases b : s r <;> simp [b] at bad
      rcases eq_or_lt_of_le ge with eq|gt
      · have white := original_plateau_white P r cut eq.symm h
        simp [R,highShore,highPart,spin,white,h,←eq]
      · cases col : P.part x <;> simp [R,highShore,highPart,spin,col,h,gt,gt.ne']
    · simp [R,highShore,highPart,h]
  rw [corr] at mass
  change (boundaryLength (G := G) R : ℤ) = _
  linarith

#print axioms original_plateau_white
#print axioms original_ear_mass

end HeZhang.FacialMap.Sphere.Branch222
