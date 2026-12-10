import HeZhangSphere.Branch330FractionalBondsRollback
import HeZhangSphere.Branch330Above

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Branch411 Seam
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private noncomputable def incidentCenterFace (v : Fin n) : Face G :=
  (Classical.choice (link_exists (G := G) v)).face 0

private theorem has_center_face (v : Fin n) : v ∈ (incidentCenterFace (G := G) v).val :=
  (Classical.choice (link_exists (G := G) v)).incident 0

private noncomputable def siteSide (s : Face G → Bool) : Site G → Bool
  | corner g => s g
  | center v => s (incidentCenterFace v)

/-- At a missed old band, a path strictly above its next integer value
preserves the side of its first corner. Such a path runs only through
centres outside the boundary band, even when its first corner is
exactly at the next integer value. -/
theorem old_cut_side_along_high {s : Face G → Bool} {h : ℕ} {a d : Face G}
    (cut : BoundaryAt s (level P r) h)
    (path : Via (fun t => 6*h+5 < height P r t) (corner a) (corner d)) :
    s a = s d := by
  have centerSide {x : Fin n} (high : 6*h+5 < height P r (center x))
      {g : Face G} (xg : x ∈ g.val) : siteSide s (center x) = s g := by
    have off : level P r x ≠ h := by unfold level; omega
    exact strict_off_level cut off xg _ (has_center_face x)
  have step {i j : Site G} (adj : Spoke i j) (iHi : 6*h+5 < height P r i)
      (jHi : 6*h+5 < height P r j) : siteSide s i = siteSide s j := by
    cases adj with
    | out xg => exact (centerSide jHi xg).symm
    | back xg => exact centerSide iHi xg
    | across xy =>
      obtain ⟨g,_,_,xg,yg,_⟩ := edge_faces xy
      exact (centerSide iHi xg).trans (centerSide jHi yg).symm
  have same {w : Site G}
      (path : Relation.ReflTransGen
        (fun i j => Spoke i j ∧ 6*h+5 < height P r i ∧ 6*h+5 < height P r j) (corner a) w) :
      s a = siteSide s w := by
    induction path with
    | refl => rfl
    | tail _ last ih => exact ih.trans (step last.1 last.2.1 last.2.2)
  exact same path.2

/-- In a mixed lower band, the actual integer saddle and the A peak
which fills its overfull slot lie on the same restored shore. -/
theorem old_cut_integer_repair_same_side {s : Face G → Bool} {h : ℕ} {t p : Face G}
    (cut : BoundaryAt s (level P r) h) (higher : 6*h < height P r (corner t))
    (path : Strand P r t (corner p)) : s t = s p := by
  have mod := height_mod P r (corner t)
  simp only [phase] at mod
  have hi : 6*h+5 < height P r (corner t) := by omega
  exact old_cut_side_along_high P r cut (strand_above P r path hi)

variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B)
include part ac bc

/-- In a mixed lower band, removing the exceptional A corner again
forces the original B peak to stay on the restored far shore. The
integer repair contributes equal and opposite units on its shore. -/
theorem restored_mixed_side_has_b_peak {s : Face G → Bool} {h : ℕ} {q p t a : Face G}
    (qa : q.val ∈ A) (ta : t.val ∈ A) (aa : a.val ∈ A)
    (slots : ∀ g : Face G, occupancyQ P (Branch411.initial P r) g =
      1 - (if g = r then 1 else 0) - (if g = p then 1 else 0) +
        (if g = t then 1 else 0) - (if g = a then 1 else 0))
    (cut : BoundaryAt (restoreRoot r s q) (level P r) h)
    (higher : 6*h < height P r (corner t)) (path : Strand P r t (corner a))
    (qs : s q = !s r) (tally : shoreCount s (!s r) A = shoreCount s (!s r) B) :
    restoreRoot r s q p = !s r := by
  classical
  let S := restoreRoot r s q
  let b := !s r
  have same := old_cut_integer_repair_same_side P r cut higher path
  change S t = S a at same
  have asym : s r ≠ b := by cases z : s r <;> simp [b,z]
  have sRoot : S r ≠ b := by simpa [S,restoreRoot] using asym
  have sQ : S q ≠ b := by simpa [S,restoreRoot] using asym
  have dis := (List.pairwise_append.mp (List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))).1).2.2
  have neB (g : Face G) (ga : g.val ∈ A) : g.val ∉ B := fun gb => dis _ ga _ gb rfl
  have restoredA : shoreCount s b A = shoreCount S b A + 1 := by
    let T := Finset.univ.filter (fun g : Face G => g.val ∈ A ∧ S g = b)
    have eq : Finset.univ.filter (fun g : Face G => g.val ∈ A ∧ s g = b) = insert q T := by
      ext g
      by_cases gq : g = q
      · subst g
        simp [T,qa,qs,b]
      · simp [T,S,restoreRoot,gq]
    show (Finset.univ.filter (fun g : Face G => g.val ∈ A ∧ s g = b)).card = T.card+1
    rw [eq,Finset.card_insert_of_not_mem (by simp [T,sQ])]
  have restoredB : shoreCount s b B = shoreCount S b B := by
    unfold shoreCount
    congr 1
    ext g
    by_cases gq : g = q
    · subst g; simp [neB q qa]
    · simp [S,restoreRoot,gq]
  apply Classical.byContradiction
  intro nope
  have flat (e : Edge G) (cross : S (left G e) ≠ S (right G e)) :
      Branch411.initial P r (src G e) = (h : ℚ) ∧ Branch411.initial P r (dst G e) = (h : ℚ) := by
    obtain ⟨z,w⟩ := cut e cross
    simp [Branch411.initial,z,w]
  have mass (X : List (List (Fin n))) :
      (∑ g : Face G, if g.val ∈ X ∧ S g = b then occupancyQ P (Branch411.initial P r) g else 0) =
      (shoreCount S b X : ℚ) + (if t.val ∈ X ∧ S t = b then 1 else 0) -
        (if a.val ∈ X ∧ S a = b then 1 else 0) := by
    have elem (g : Face G) :
        (if g.val ∈ X ∧ S g = b then occupancyQ P (Branch411.initial P r) g else 0) =
        (if g.val ∈ X ∧ S g = b then (1 : ℚ) else 0) +
          (if g = t then if t.val ∈ X ∧ S t = b then 1 else 0 else 0) -
          (if g = a then if a.val ∈ X ∧ S a = b then 1 else 0 else 0) := by
      have localize (d : Face G) :
          (if g = d then if d.val ∈ X ∧ S d = b then (1 : ℚ) else 0 else 0) =
          if g.val ∈ X ∧ S g = b then (if g = d then 1 else 0) else 0 := by
        by_cases gd : g = d <;> simp [gd]
      rw [localize t,localize a]
      by_cases good : g.val ∈ X ∧ S g = b
      · have gr : g ≠ r := fun eq => sRoot (eq ▸ good.2)
        have gp : g ≠ p := fun eq => nope (eq ▸ good.2)
        simp only [if_pos good,slots,if_neg gr,if_neg gp,sub_zero]
      · simp [good]
    conv_lhs =>
      enter [2,g]
      rw [elem g]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib]
    simp [shoreCount,Finset.sum_boole]
  have aSum := shore_sum P (Branch411.initial P r) h S b flat A
    (fun l la => part.mem_iff.mp (by simp [la])) ac
  have bSum := shore_sum P (Branch411.initial P r) h S b flat B
    (fun l lb => part.mem_iff.mp (by simp [lb])) bc
  rw [mass] at aSum bSum
  simp [ta,aa,same] at aSum
  simp [neB t ta,neB a aa] at bSum
  have eq : shoreCount S b A = shoreCount S b B := by
    exact_mod_cast aSum.trans bSum.symm
  change shoreCount s b A = shoreCount s b B at tally
  omega

omit part ac bc in
/-- Restoring the exceptional face preserves high coverage of every
remaining far face. For a nonroot flat peak, its high witness in the
repaired shore was already strictly high before the repair. -/
theorem mixed_restored_high_faces {s : Face G → Bool} {j m : ℕ}
    {u q : Face G} {f : Fin n → ℚ} (rep : Repaired P r m u f)
    (cut : MissedLevel (G := G) f j s)
    (qh : height P r (corner q) ≤ 6*(j+1)) (qs : s q = !s r)
    (faces : ∀ g : Face G, s g = !s r ↔ ∃ v ∈ g.val, repairedHigh r f s (j+1) v = true) :
    let S := restoreRoot r s q
    ∀ g : Face G, S g = !S r → ∃ v ∈ g.val, highShore P r S (j+1) v = true := by
  classical
  let S := restoreRoot r s q
  obtain ⟨oldCut,_⟩ := rep.rollback_exception P r cut qh qs
  have root : S r = s r := by simp [S,restoreRoot]
  change ∀ g : Face G, S g = !S r → ∃ v ∈ g.val, highShore P r S (j+1) v = true
  intro g sg
  have ne : s r ≠ !s r := by cases z : s r <;> decide
  have side : S g = !s r := sg.trans (congrArg (fun z : Bool => !z) root)
  have gr : g ≠ r := fun eq => ne (root.symm.trans (eq ▸ side))
  have gq : g ≠ q := fun eq => ne (by simpa [S,restoreRoot,eq] using side)
  have sa : s g = !s r := by simpa [S,restoreRoot,gq] using side
  by_cases sign : arity P r g = 0
  · have high := repaired_peak_above P r rep gr sign ((faces g).mp sa)
    have len := (G.facial _ (List.mem_toFinset.mp g.property)).2
    obtain ⟨v,vg⟩ := List.exists_mem_of_length_pos (show 0 < g.val.length by omega)
    exact ⟨v,vg,decide_eq_true ⟨high v vg,sg ▸ strict_off_level oldCut (high v vg).ne' vg⟩⟩
  apply Classical.byContradiction
  intro missed
  have flat (v : Fin n) (vg : v ∈ g.val) : Branch411.initial P r v = ((j+1 : ℕ) : ℚ) := by
    have lo : j+1 ≤ level P r v := by
      apply le_of_not_gt
      intro below
      exact ne (root.symm.trans ((low_strict_root P r oldCut below g vg).symm.trans side))
    have hi : level P r v ≤ j+1 := by
      apply le_of_not_gt
      intro above
      exact missed ⟨v,vg,decide_eq_true ⟨above,sg ▸ strict_off_level oldCut above.ne' vg⟩⟩
    unfold Branch411.initial
    exact_mod_cast (le_antisymm hi lo)
  have empty := flat_occupancy P g _ ((j+1 : ℕ) : ℚ) flat
  have occ : occupancyQ P (Branch411.initial P r) g = arity P r g := initial_occ P r g
  rw [empty] at occ
  exact sign (by exact_mod_cast occ.symm)

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.old_cut_side_along_high
#print axioms HeZhang.FacialMap.Sphere.Branch330.old_cut_integer_repair_same_side
#print axioms HeZhang.FacialMap.Sphere.Branch330.restored_mixed_side_has_b_peak
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_restored_high_faces
