import HeZhangSphere.Branch330MainPathNarrowPorts

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n}

/-- The actual saddle-free main path can protect every narrow layer
with its A ear and its previous layer with a B high wedge. -/
theorem saddle_free_protected_main_path (P : Bipartition G) (r : Face G)
    {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (free : ∀ z : Site G, ¬Critical P r z)
    (separate : ¬Disk.AdjacentSquares G) :
    ∃ (Q : Bipartition G) (p : Face G) (k : ℕ) (d : LayerLinks P Q r p k)
      (path : EndPath Q (d.faces.length-1)),
      path.arcs.card = 2*A.length+B.length ∧
      (Q = P ∨ Q = reverseMainOrientation P) ∧ p.val ∈ B ∧
      (∀ (i : ℕ) (hi : i < d.faces.length), (path.rank d.faces[i]).val = i) ∧
      (∀ g : Face G, arity P r g = if g = r ∨ g = p then 0 else 1) ∧
      (∀ j : Fin k, (tail Q (d.removed j)).val ∈ A ∧ (head Q (d.removed j)).val ∈ B ∧
        0 < load P (layerPotential P r (j.val+1)) (d.removed j)) ∧
      ∀ j : Fin k,
        (originalLevelDifference P r (j.val+1) = 1 →
          ∃ w, FullEar P r (j.val+1) w ∧ w ∈ (tail Q (d.removed j)).val) ∧
        (originalLevelDifference P r (j.val+2) = 1 →
          ∃ b, HighWedge P r (head Q (d.removed j)) b) := by
  classical
  obtain ⟨p,k,pB,pr,kp,ph,above,slots⟩ :=
    saddle_free_top_level P r part ac bc cc qa qb qc ra sq free
  have p0 : arity P r p = 0 := by simp [slots]
  have only (g : Face G) (hg : 6*(k+1) ≤ height P r (corner g)) : g = p := by
    by_contra neq
    have lt := above g neq
    omega
  have top : originalLevelDifference P r (k+1) = 0 := by
    unfold originalLevelDifference
    rw [full_level_charge_zero_of_unique_corner P r only,neg_zero]
  have first : originalLevelDifference P r 1 = 0 := by
    unfold originalLevelDifference
    simpa using congrArg Neg.neg (full_level_first_charge_zero P r)
  have next := saddle_free_original_difference_two P r part ac bc cc qa qb qc ra sq free separate
  have k2 : 2 ≤ k := by
    by_contra! small
    have eq : k+1 = 2 := by omega
    rw [eq] at top
    omega
  have atNarrow {h : ℕ} (pos : 0 < h) (upto : h ≤ k+1)
      (one : originalLevelDifference P r h = 1) : h = k := by
    have h2 : 2 ≤ h := by
      by_contra! lt
      have eq : h = 1 := by omega
      rw [eq,first] at one
      contradiction
    have below : h < k+1 := by
      by_contra! hi
      have eq : h = k+1 := by omega
      rw [eq,top] at one
      contradiction
    have last := (saddle_free_original_narrow_terminal P r part ac bc cc qa qb qc ra sq free
      pr p0 ph only separate h2 below one).1
    omega
  by_cases narrow : originalLevelDifference P r k = 1
  · obtain ⟨Q,d,path,cost,orient,rank,ports,ear,wedge⟩ :=
      saddle_free_narrow_main_path P r part ac bc cc qa qb qc ra sq free pB pr k2 ph above slots separate narrow
    refine ⟨Q,p,k,d,path,cost,orient,pB,rank,slots,ports,fun j => ⟨?_,?_⟩⟩
    · intro one
      have eq := atNarrow (show 0 < j.val+1 by omega) (by have := j.isLt; omega) one
      have idx : (⟨k-1,by omega⟩ : Fin k) = j  := Fin.ext (by change k-1 = j.val; omega)
      simpa only [idx,eq] using ear
    · intro one
      have eq := atNarrow (show 0 < j.val+2 by omega) (by have := j.isLt; omega) one
      have idx : (⟨k-2,by omega⟩ : Fin k) = j  := Fin.ext (by change k-2 = j.val; omega)
      simpa only [idx] using wedge
  · obtain ⟨Q,p',k',d,path,cost,orient,rank,ports⟩ :=
      saddle_free_augmented_main_path P r part ac bc cc qa qb qc ra sq free
    have pp : p' = p := by
      apply only
      have le := d.belowPeak p
      have eq := d.peakLevel
      omega
    subst p'
    have kk : k' = k := by have := d.peakLevel; omega
    subst k'
    refine ⟨Q,p,k,d,path,cost,orient,pB,rank,slots,ports,fun j => ⟨?_,?_⟩⟩
    · intro one
      have eq := atNarrow (show 0 < j.val+1 by omega) (by have := j.isLt; omega) one
      rw [eq] at one
      exact (narrow one).elim
    · intro one
      have eq := atNarrow (show 0 < j.val+2 by omega) (by have := j.isLt; omega) one
      rw [eq] at one
      exact (narrow one).elim

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.saddle_free_protected_main_path
