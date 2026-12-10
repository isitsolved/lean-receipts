import HeZhangSphere.Takeover330MixedUpperRimLocal

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r : Face G}

/-- The shifted black of an inward move identifies its old source
face. The paired white is its unique neighbor in the same band. -/
theorem Inward.source_eq_of_same_black
    {a t a' t' : Face G} {b y y' : Fin n}
    (move : Inward P r a t b y) (move' : Inward P r a' t' b y') : a = a' := by
  classical
  have sameWhite : y' = y := by
    by_contra ne
    have step := move.blackLegs y' move'.across ne
    have flat := move'.flat
    omega
  subst y'
  have yOut := ((move.tips P r a).1.mpr rfl).2
  have yOut' := ((move'.tips P r a').1.mpr rfl).2
  obtain ⟨g,h,gh,bg,yg,bh,yh⟩ := edge_faces move.across
  rcases triangle_faces move.start.onFace bg bh (fun e => yOut (e.symm ▸ yg))
      (fun e => yOut (e.symm ▸ yh)) gh move'.start.onFace with same|same|same
  · exact same.symm
  · exact (yOut' (same.symm ▸ yg)).elim
  · exact (yOut' (same.symm ▸ yh)).elim

/-- A surviving ordinary ear at the mixed integer rim makes the
lowered saddle black strict. It is a different shifted black from a
port whose source face is elsewhere. -/
theorem mixed_ordinary_ear_strict_integer_port
    {h z : Fin n → ℚ} (ah : InwardBands P r h) (az : InwardBands P r z)
    (disj : ∀ v, h v = initial P r v ∨ z v = initial P r v)
    {s t : Face G} {b y v w : Fin n} (mv : Inward P r s t b y)
    (sq : r.val.length = 4) (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w))
    {k : ℕ} (rim : k+1 = height P r (corner s)/6)
    (bk : level P r b = k+1)
    (values : ∀ v, level P r v = k+1 →
      h v = initial P r v - (if v = b then 1 else 0) - (if v = y then 1 else 0))
    {S : Face G → Bool} (ear : v ∈ Branch411.ordinaryEars P r S k) (above : level P r w ≤ k)
    (cut : MixedLevelCut (Branch222.combine (initial P r) h z) S (k : ℚ)) :
    P.part b = false ∧ Branch222.combine (initial P r) h z b = (k : ℚ) ∧ Strict S (!S r) b := by
  classical
  obtain ⟨low,pure⟩ := mixed_integer_rim_ear_is_low_wedge P r sq saddle frac rim above ear
  have repairedCut := upper_rim_rollback_saddle_move P r ah az disj mv sq saddle frac rim bk values ear above cut
  have byNe : b ≠ y := fun e => by have c := mv.start.black; rw [e,mv.white] at c; contradiction
  have down : h b = initial P r b - 1 := by simp [values b bk,byNe]
  have fixed : z b = initial P r b := (disj b).resolve_left (by rw [down]; linarith)
  have zNe : z b ≠ (k : ℚ) := by simp [fixed,initial,bk,Nat.cast_add]
  let mask (v : Fin n) : ℕ := if z v = (k : ℚ) then 0 else 1
  have bd : BoundaryAt S mask 0 := fun e cr => by
    simp [mask,(repairedCut e cr).1,(repairedCut e cr).2]
  have bStrict := strict_off_level bd (show mask b ≠ 0 by simp [mask,zNe]) mv.start.onFace
  refine ⟨mv.start.black,?_,pure s low.1 ▸ bStrict⟩
  simp [Branch222.combine,down,fixed,initial,bk,Nat.cast_add]

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.Inward.source_eq_of_same_black
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_ordinary_ear_strict_integer_port
