import HeZhangSphere.Branch330IntegerLargeCapPairCharge
import HeZhangSphere.Branch330IntegerLowCharge
import HeZhangSphere.Branch330MainPathAlmostFullCharge

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)
variable {A B C : List (List (Fin n))}

private theorem lower_slice_threshold {h : ℕ} {s : Face G → Bool} (L : Finset (Face G))
    (atH : ∀ g ∈ L, height P r (corner g) = 6*h)
    (low : ∀ g, height P r (corner g) < 6*h → s g = false)
    (high : ∀ g, 6*h < height P r (corner g) → s g = true)
    (kept : ∀ g, height P r (corner g) = 6*h → (s g = true ↔ g ∈ L)) :
    s = fun g => decide (g ∈ L ∨ 6*(h+1) ≤ height P r (corner g)) := by
  classical
  funext g
  rw [Bool.eq_iff_iff,decide_eq_true_eq]
  rcases lt_trichotomy (height P r (corner g)) (6*h) with lt|eq|gt
  · have nm : g ∉ L := fun mem => lt.ne (atH g mem)
    simp [low g lt,nm,show ¬6*(h+1) ≤ height P r (corner g) by omega]
  · simp [kept g eq,eq,show ¬6*(h+1) ≤ 6*h by omega]
  · have hm := height_mod P r (corner g)
    simp [phase] at hm
    simp [high g gt,show 6*(h+1) ≤ height P r (corner g) by omega]

/-- A lower-band singleton or terminal C--A pair cannot balance a
cut that keeps the whole next high shore. The estimate applies to
the first layer as well as every layer strictly below the saddle. -/
theorem pure_integer_short_lower_suffix_negative
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (sep : ¬Disk.AdjacentSquares G)
    {t : Face G} (saddle : 2 ≤ arity P r t) (none : ∀ x : Fin n, ¬Critical P r (center x))
    {h : ℕ} (positive : 0 < h) (before : 6*(h+1) ≤ height P r (corner t))
    {s : Face G → Bool}
    (low : ∀ g, height P r (corner g) < 6*h → s g = false)
    (high : ∀ g, 6*h < height P r (corner g) → s g = true)
    (shape : (∃ a : Face G, height P r (corner a) = 6*h ∧
      ∀ g, height P r (corner g) = 6*h → (s g = true ↔ g = a)) ∨
      (∃ (a c : Face G) (e : Edge G), a.val ∈ A ∧ c.val ∈ C ∧
        height P r (corner a) = 6*h ∧ sides e = {a,c} ∧ selected P r e ∧
        ∀ g, height P r (corner g) = 6*h → (s g = true ↔ g = a ∨ g = c))) :
    charge P s true < 0 := by
  classical
  obtain ⟨peaks⟩ := pure_integer_peak_components P r part ac bc cc qa qb qc ra sq saddle none
  have reg {a : Face G} (aH : height P r (corner a) = 6*h) : 0 < arity P r a := by
    refine Nat.pos_of_ne_zero (fun zero => ?_)
    rcases (peaks.vacancies a).mp zero with rfl|rfl|rfl
    · rw [root_height] at aH
      omega
    · have := peaks.aAbove
      omega
    · have := peaks.bAbove
      omega
  have delta := pure_integer_low_difference_ge_two P r part ac bc cc qa qb qc ra sq
    sep saddle none (by omega : 2 ≤ h+1) before
  unfold originalLevelDifference at delta
  rcases shape with ⟨a,aH,keep⟩|⟨a,c,e,aA,cC,aH,es,sel,keep⟩
  · have exactS := lower_slice_threshold P r {a}
      (fun g gm => (Finset.mem_singleton.mp gm).symm ▸ aH) low high
      (fun g gh => by simpa using keep g gh)
    have estimate := add_single_corner_high_charge_le P r aH (reg aH)
    rw [exactS]
    simpa using (show charge P (fun g => decide (g = a ∨ 6*(h+1) ≤ height P r (corner g))) true < 0 by
      omega)
  · have aSide : a ∈ sides e := by rw [es]; simp
    have cSide : c ∈ sides e := by rw [es]; simp
    have cH := (selected_at_height P r sel cSide).trans ((selected_at_height P r sel aSide).symm.trans aH)
    have exactS := lower_slice_threshold P r {a,c}
      (fun g gm => ((Finset.mem_insert.mp gm).imp id Finset.mem_singleton.mp).elim
        (fun eq => eq.symm ▸ aH) (fun eq => eq.symm ▸ cH)) low high
      (fun g gh => by simpa using keep g gh)
    have estimate := add_selected_CA_pair_high_charge_le P r part ac bc cc qa qb qc ra sq aA cC
      aH (reg aH) es sel
    rw [exactS]
    simpa only [Finset.mem_insert,Finset.mem_singleton] using (show
      charge P (fun g => decide ((g = a ∨ g = c) ∨ 6*(h+1) ≤ height P r (corner g))) true < 0 by omega)

/-- If only one corner of a lower cutoff layer is missing, at most
one unit of the full-layer imbalance is lost. -/
theorem pure_integer_almost_full_lower_negative
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (sep : ¬Disk.AdjacentSquares G)
    {t : Face G} (saddle : 2 ≤ arity P r t) (none : ∀ x : Fin n, ¬Critical P r (center x))
    {h : ℕ} (h2 : 2 ≤ h) (before : 6*h < height P r (corner t))
    {s : Face G → Bool} {b : Face G}
    (bh : height P r (corner b) = 6*h)
    (low : ∀ g, height P r (corner g) < 6*h → s g = false)
    (high : ∀ g, 6*h < height P r (corner g) → s g = true)
    (shape : ∀ g, height P r (corner g) = 6*h → (s g = true ↔ g ≠ b)) :
    charge P s true < 0 := by
  classical
  obtain ⟨peaks⟩ := pure_integer_peak_components P r part ac bc cc qa qb qc ra sq saddle none
  obtain ⟨_,_,_,_,_,unique⟩ := no_fractional_integer_kind P r part ac bc cc qa qb qc ra sq none saddle
  have unit : arity P r b = 1 := by
    have nonzero : arity P r b ≠ 0 := by
      intro zero
      rcases (peaks.vacancies b).mp zero with rfl|rfl|rfl
      · rw [root_height] at bh
        omega
      · have := peaks.aAbove
        omega
      · have := peaks.bAbove
        omega
    have lt : arity P r b < 2 := by
      apply Nat.lt_of_not_ge
      intro s
      rw [unique b s] at bh
      omega
    omega
  have d := pure_integer_low_difference_ge_two P r part ac bc cc qa qb qc ra sq
    sep saddle none h2 before.le
  unfold originalLevelDifference at d
  have exactS : s = fun g => decide (6*h ≤ height P r (corner g) ∧ g ≠ b) := by
    funext g
    rw [Bool.eq_iff_iff,decide_eq_true_eq]
    rcases lt_trichotomy (height P r (corner g)) (6*h) with lt|eq|gt
    · simp [low g lt,not_le_of_gt lt]
    · simp [shape g eq,eq]
    · have ne : g ≠ b := fun e => by rw [e,bh] at gt; omega
      simp [high g gt,gt.le,ne]
  rw [exactS,full_level_delete_corner_charge P r bh unit]
  omega

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.pure_integer_short_lower_suffix_negative
#print axioms HeZhang.FacialMap.Sphere.Branch330.pure_integer_almost_full_lower_negative
