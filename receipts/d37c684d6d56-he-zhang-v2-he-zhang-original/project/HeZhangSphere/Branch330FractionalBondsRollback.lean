import HeZhangSphere.Branch330FractionalBondsLower
import HeZhangSphere.Branch411DoubleCutCharge
import HeZhangSphere.Branch222IntegerTerminal
import HeZhangSphere.Branch330Terminals

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam Branch411
open private intersect_two from HeZhangSphere.Branch330SmallShore

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem peak_corner_levels {p : Face G} (pr : p ≠ r) (pzero : arity P r p = 0) :
    ∀ v ∈ p.val, level P r v + 1 = height P r (corner p) / 6 := by
  intro v vp
  have low := zero_arity_centers P r pr pzero v vp
  have mod := height_mod P r (corner p)
  have rad := height_of_radius P r vp
  cases b : P.part v <;> simp [phase,b] at mod rad <;> unfold level <;> omega

/-- A flat nonroot peak covered by a repaired high shore was strictly
above its threshold already. A bumped tip can only meet a higher face,
apart from the departure corner, which has positive arity. -/
theorem repaired_peak_above {m u f} (rep : Repaired P r m u f) {s : Face G → Bool} {h : ℕ}
    {p : Face G} (pr : p ≠ r) (pzero : arity P r p = 0)
    (hit : ∃ v ∈ p.val, repairedHigh r f s h v = true) :
    ∀ v ∈ p.val, h < level P r v := by
  classical
  obtain ⟨v,vp,high⟩ := hit
  have vf := (of_decide_eq_true high).1
  have vOld : h < level P r v := by
    by_contra! le
    have hv : level P r v = h := by
      by_contra! ne
      have b : (level P r v : ℚ)+1 ≤ h := by exact_mod_cast (show level P r v+1 ≤ h by omega)
      rcases rep.range P r v with z|z <;> unfold Branch411.initial at z <;> linarith
    have changed : f v ≠ Branch411.initial P r v := by simpa [Branch411.initial,hv] using vf.ne'
    rcases rep.band P r h with fixed|⟨a,d,b,w,fan,arr,lb,lw,values⟩
    · exact changed (fixed v hv)
    have lev := (arrival_levels P r fan arr)
    have base : height P r (corner a) / 6 = h := lev.1.symm.trans lb
    have wOff : w ∉ p.val := by
      intro wp
      obtain ⟨i,j,ij,ti,tj⟩ := two_neighbors (List.mem_toFinset.mp p.property) wp
      obtain ⟨z,t,zb⟩ : ∃ z, Touch p.val w z ∧ z ≠ b := by
        by_cases ib : i = b
        · exact ⟨j,tj,fun jb => ij (ib.trans jb.symm)⟩
        · exact ⟨i,ti,ib⟩
      have high := lev.2.2.2 z (touch_adj (List.mem_toFinset.mp p.property) t) zb
      have oldZ := peak_corner_levels P r pr pzero z (touch_ends t).2
      have oldW := peak_corner_levels P r pr pzero w wp
      omega
    have bOff : b ∉ p.val := by
      intro bp
      have pa : p ≠ a := by
        intro ep
        have low := zero_arity_centers P r pr pzero b bp
        have hi := fan_black_high P r fan b fan.2.1 fan.1
        rw [←ep] at hi
        omega
      exact wOff (other_corners_shared arr.across fan.2.1 arr.leftOld bp pa)
    have vb : v ≠ b := fun e => bOff (e ▸ vp)
    have vw : v ≠ w := fun e => wOff (e ▸ vp)
    exact changed (by simpa [vb,vw] using values v hv)
  intro z zp
  have zOld := peak_corner_levels P r pr pzero z zp
  have vLevel := peak_corner_levels P r pr pzero v vp
  omega

variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
include part ac bc

/-- Putting the unique exceptional A corner back on the root side
exposes exactly one less old A face than B faces. At the original
constant level this difference must be the unfilled B peak. -/
theorem restored_side_has_b_peak {s : Face G → Bool} {h : ℕ} {q p : Face G}
    (qa : q.val ∈ A)
    (slots : ∀ g : Face G, arity P r g = if g = r ∨ g = p then 0 else 1)
    (cut : BoundaryAt (restoreRoot r s q) (level P r) h)
    (qs : s q = !s r) (tally : shoreCount s (!s r) A = shoreCount s (!s r) B) :
    restoreRoot r s q p = !s r := by
  classical
  let S := restoreRoot r s q
  let b := !s r
  have asym : s r ≠ b := by cases t : s r <;> simp [b,t]
  have nd := List.pairwise_append.mp (List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))).1
  have qB : q.val ∉ B := fun m => nd.2.2 _ qa _ m rfl
  have rOutside : S r ≠ b := by simpa [S,restoreRoot] using asym
  have os : S q ≠ b := by simpa [S,restoreRoot] using asym
  have restoredA : shoreCount s b A = shoreCount S b A + 1 := by
    let T := Finset.univ.filter (fun g : Face G => g.val ∈ A ∧ S g = b)
    have eq : Finset.univ.filter (fun g : Face G => g.val ∈ A ∧ s g = b) = insert q T := by
      ext g
      by_cases gq : g = q
      · subst g
        simp [T,qa,qs,b]
      · simp [T,S,restoreRoot,gq]
    show (Finset.univ.filter (fun g : Face G => g.val ∈ A ∧ s g = b)).card = T.card+1
    rw [eq,Finset.card_insert_of_not_mem (by simp [T,os])]
  have restoredB : shoreCount s b B = shoreCount S b B := by
    unfold shoreCount
    congr 1
    ext g
    by_cases gq : g = q
    · subst g; simp [qB]
    · simp [S,restoreRoot,gq]
  by_contra missed
  have flat (e : Edge G) (diff : S (left G e) ≠ S (right G e)) :
      Branch411.initial P r (src G e) = (h : ℚ) ∧ Branch411.initial P r (dst G e) = (h : ℚ) := by
    obtain ⟨a,d⟩ := cut e diff
    simp [Branch411.initial,a,d]
  have old (g : Face G) (gs : S g = b) : occupancyQ P (Branch411.initial P r) g = 1 := by
    have gr : g ≠ r := fun eq => rOutside (eq ▸ gs)
    have gp : g ≠ p := fun eq => missed (eq ▸ gs)
    simpa [Branch411.initial,Branch600.initial,slots,gr,gp] using initial_occ P r g
  have sums (X : List (List (Fin n))) :
      (shoreCount S b X : ℚ) =
        ∑ g : Face G, if g.val ∈ X ∧ S g = b then occupancyQ P (Branch411.initial P r) g else 0 := by
    have elem (g : Face G) :
        (if g.val ∈ X ∧ S g = b then occupancyQ P (Branch411.initial P r) g else 0) =
        (if g.val ∈ X ∧ S g = b then (1 : ℚ) else 0) := by
      by_cases hit : g.val ∈ X ∧ S g = b
      · simp [hit,old g hit.2]
      · simp [hit]
    simp_rw [elem]
    simp [shoreCount,Finset.sum_boole]
  have a := shore_sum P (Branch411.initial P r) h S b flat A
    (fun l la => part.mem_iff.mp (by simp [la])) ac
  have d := shore_sum P (Branch411.initial P r) h S b flat B
    (fun l lb => part.mem_iff.mp (by simp [lb])) bc
  rw [←sums A] at a
  rw [←sums B] at d
  have count : shoreCount S b A = shoreCount S b B := by exact_mod_cast a.trans d.symm
  change shoreCount s b A = shoreCount s b B at tally
  omega

include cc

omit part ac bc cc in
private theorem root_class_of_color {q : Face G} (ra : r.val ∈ A)
    (color : classColor A B q = classColor A B r) : q.val ∈ A := by
  by_contra qa
  by_cases qb : q.val ∈ B
  · simp [classColor,ra,qa,qb] at color
  · have eq : (2 : ZMod 3) = 0 := by simpa [classColor,ra,qa,qb] using color
    exact (by decide : (2 : ZMod 3) ≠ 0) eq

/-- The original cut recovered below the fractional junction has charge
exactly minus one. Balance in the recovered cut would put the whole B peak
inside a square of the A colour. -/
theorem fractional_below_restored_negative {s : Face G → Bool} {j m : ℕ} {u q a : Face G} {f : Fin n → ℚ}
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separated : ¬Disk.AdjacentSquares G)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v))
    (rep : Repaired P r m u f) (cut : MissedLevel (G := G) f j s)
    (faces : ∀ g : Face G, s g = !s r ↔ ∃ v ∈ g.val, repairedHigh r f s (j+1) v = true)
    (zero : charge P s (!s r) = 0) (tally : shoreCount s (!s r) A = shoreCount s (!s r) B)
    {b w : Fin n} (fan : Fan P r a b) (arr : Arrival P r a b q w)
    (qh : height P r (corner q) = 6*(j+1)) (qs : s q = !s r)
    (width : 6 ≤ boundaryLength (G := G) (highShore P r s (j+1)))
    {p : Face G} (pb : p.val ∈ B) (pr : p ≠ r)
    (slots : ∀ g : Face G, arity P r g = if g = r ∨ g = p then 0 else 1) :
    let S := restoreRoot r s q
    BoundaryAt S (level P r) (j+1) ∧ S p = !S r ∧
      highShore P r S (j+1) = highShore P r s (j+1) ∧
      charge P S (!S r) = -1 ∧
      (doubleCut_removed P r s q true).card = (doubleCut_removed P r s q false).card + 1 := by
  classical
  let S := restoreRoot r s q
  have sr : S r = s r := by simp [S,restoreRoot]
  let col : Face G → ZMod 3 := classColor A B
  have proper := classColor_proper part ac bc cc
  have qa : q.val ∈ A := root_class_of_color r ra (arrival_color P r col proper fan arr)
  have nd := List.pairwise_append.mp (List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))).1
  have pq : p ≠ q := fun e => nd.2.2 _ qa _ pb (congrArg Subtype.val e.symm)
  obtain ⟨oldCut,same⟩ := rep.rollback_exception P r cut qh.le qs
  have peak := restored_side_has_b_peak P r part ac bc qa slots oldCut qs tally
  have oldPeak : s p = !s r := by simpa [restoreRoot,pq] using peak
  have pZero : arity P r p = 0 := by simp [slots]
  have inHigh := repaired_peak_above P r rep pr pZero ((faces p).mp oldPeak)
  have negative : charge P S (!S r) = -1 := by
    rcases Branch222.restored_negative_or_balanced_six P r rep cut qh qs zero sq width with neg|⟨bZero,six⟩
    · exact neg
    obtain ⟨cap,capLen,_,inside,cColor⟩ :=
      Disk.cap_of_balanced_six P r sq oldCut bZero (by omega) six separated noThree
    have ca : cap.val ∈ A := root_class_of_color r ra (cColor col proper)
    have pc : p ≠ cap := fun e => nd.2.2 _ ca _ pb (congrArg Subtype.val e.symm)
    have sub : p.val.toFinset ⊆ cap.val.toFinset := by
      intro v vp
      have vi := List.mem_toFinset.mp vp
      have lv := inHigh v vi
      have hi : highShore P r S (j+1) v = true := decide_eq_true
        ⟨lv,(show S p = !S r by rw [sr]; exact peak) ▸ strict_off_level oldCut lv.ne' vi⟩
      exact List.mem_toFinset.mpr (inside v hi)
    have intersection := intersect_two p cap pc
    rw [Finset.inter_eq_left.mpr sub,
      List.toFinset_card_of_nodup (G.facial _ (List.mem_toFinset.mp p.property)).1] at intersection
    have len := (G.facial _ (List.mem_toFinset.mp p.property)).2
    omega
  have mass := doubleCut_restore_charge P r qs
  change charge P S (!S r) = _ at mass
  rw [negative,zero] at mass
  exact ⟨oldCut,show S p = !S r by rw [sr]; exact peak,same,negative,by omega⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.repaired_peak_above
#print axioms HeZhang.FacialMap.Sphere.Branch330.restored_side_has_b_peak
#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_below_restored_negative
