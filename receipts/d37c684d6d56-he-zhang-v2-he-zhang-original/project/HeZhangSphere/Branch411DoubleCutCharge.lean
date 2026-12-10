import HeZhangSphere.Branch411DoubleCutSix

namespace HeZhang.FacialMap.Sphere.Branch411

open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- For the original distance, the old white ears are the entire
correction: a black center of the boundary height always sees a low face. -/
theorem doubleCut_old_charge {s h} (cut : BoundaryAt s (level P r) h) :
    (boundaryLength (G := G) (highShore P r s h) : ℤ) =
      -3 * charge P s (!s r) + 3 * (lowWhites P r s h).card := by
  classical
  let R := highShore P r s h
  have closed (x y) (hx : R x = true) (adj : y ∈ G.neighbors x) (hy : h+1 ≤ level P r y) :
      R y = true := by
    obtain ⟨g,_,_,xg,yg,_⟩ := edge_faces adj
    have side := (of_decide_eq_true hx).2 g xg
    exact decide_eq_true ⟨hy,side ▸ strict_off_level cut (by omega : level P r y ≠ h) yg⟩
  have mass := corrected_charge P r (h+1) R s (!s r)
    (fun _ hh => (of_decide_eq_true hh).1) closed
  have ge (x) (pure : Strict s (!s r) x) : h ≤ level P r x := by
    apply le_of_not_gt
    intro lt
    obtain ⟨L⟩ := link_exists (G := G) x
    have t := (low_strict_root P r cut lt (L.face 0) (L.incident 0)).symm.trans (pure _ (L.incident 0))
    cases b : s r <;> simp [b] at t
  have white (x) (pure : Strict s (!s r) x) (eq : level P r x = h) : P.part x = true := by
    cases b : P.part x
    · obtain ⟨g,xg,lo⟩ := black_has_low_corner P r b
      have mod := height_mod P r (center x)
      simp [phase,b] at mod
      have bound : height P r (corner g) ≤ 6*h := by unfold level at eq; omega
      have t := (low_corner_root P r cut bound).symm.trans (pure g xg)
      cases c : s r <;> simp [c] at t
    · rfl
  have point (x : Fin n) :
      ((if Strict s (!s r) x ∧ !R x then spin P x else 0) -
       (if R x ∧ ¬Strict s (!s r) x then spin P x else 0)) =
        -(if x ∈ lowWhites P r s h then (1 : ℤ) else 0) := by
    by_cases pure : Strict s (!s r) x
    · rcases eq_or_lt_of_le (ge x pure) with eq|gt
      · have hw := white x pure eq.symm
        simp [R,highShore,highPart,pure,←eq,hw,spin,lowWhites,plateauWhites]
      · simp [R,highShore,highPart,pure,gt,gt.ne',lowWhites,plateauWhites]
    · simp [R,highShore,highPart,pure,lowWhites,plateauWhites]
  have corr : correction P s (!s r) R = -((lowWhites P r s h).card : ℤ) := by
    unfold correction
    simp_rw [point]
    rw [Finset.sum_neg_distrib,Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter]
  rw [corr] at mass
  exact (by linarith)

private theorem doubleCut_restore_pure {s : Face G → Bool} {q : Face G}
    (sq : s q = !s r) (v : Fin n) :
    Strict (restoreRoot r s q) (!restoreRoot r s q r) v ↔ Strict s (!s r) v ∧ v ∉ q.val := by
  have root : restoreRoot r s q r = s r := by simp [restoreRoot]
  constructor
  · intro hs
    have out : v ∉ q.val := by
      intro vq
      have ht := hs q vq
      rw [root,show restoreRoot r s q q = s r by simp [restoreRoot]] at ht
      cases b : s r <;> simp [b] at ht
    exact ⟨fun g vg => by simpa [restoreRoot,root,show g ≠ q from fun e => out (e ▸ vg)] using hs g vg,out⟩
  · rintro ⟨pure,out⟩ g vg
    simpa [restoreRoot,root,show g ≠ q from fun e => out (e ▸ vg)] using pure g vg

noncomputable def doubleCut_removed (s : Face G → Bool) (q : Face G) (b : Bool) : Finset (Fin n) := by
  classical exact q.val.toFinset.filter (fun x => P.part x = b ∧ Strict s (!s r) x)

/-- Restoring the one face changes the charge only through its originally
pure primal vertices. Their signs are computed on its actual boundary. -/
theorem doubleCut_restore_charge {s : Face G → Bool} {q : Face G}
    (sq : s q = !s r) :
    charge P (restoreRoot r s q) (!restoreRoot r s q r) =
      charge P s (!s r) + ((doubleCut_removed P r s q false).card : ℤ) - (doubleCut_removed P r s q true).card := by
  classical
  let T := doubleCut_removed P r s q false
  let W := doubleCut_removed P r s q true
  have point (x : Fin n) :
      (if Strict (restoreRoot r s q) (!restoreRoot r s q r) x then (if P.part x then (1 : ℤ) else -1) else 0) =
        (if Strict s (!s r) x then (if P.part x then 1 else -1) else 0) +
        (if x ∈ T then 1 else 0) - (if x ∈ W then 1 else 0) := by
    rw [doubleCut_restore_pure r sq x]
    by_cases pure : Strict s (!s r) x <;> by_cases xq : x ∈ q.val <;> cases col : P.part x <;>
      simp [T,W,doubleCut_removed,pure,xq,col]
  unfold charge
  simp_rw [point]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter]

variable {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
include part ac bc cc

theorem doubleCut_nine_restores_charge (ra : r.val ∈ A) (sq : r.val.length = 4)
    (separate : ¬Disk.AdjacentSquares G) {k t f z w} (rep : Repaired P r k t f)
    (saddle : 2 ≤ arity P r t) (a : LowWedge P r t z) (b : LowWedge P r t w) (diff : z ≠ w)
    (unit : ∀ g, occupancyQ P f g ≤ 1) {s j} (cut : MissedLevel (G := G) f j s)
    (lower : 6*(j+1) < height P r (corner t)) (zero : charge P s (!s r) = 0)
    (nine : boundaryLength (G := G) (highShore P r s (j+1)) = 9) :
    ∃ q : Face G, height P r (corner q) ≤ 6*(j+1) ∧ s q = !s r ∧
      let S := restoreRoot r s q
      BoundaryAt S (level P r) (j+1) ∧ S t = !S r ∧
      highShore P r S (j+1) = highShore P r s (j+1) ∧ (lowWhites P r S (j+1)).card = 2 ∧
      charge P S (!S r) = -1 ∧ (doubleCut_removed P r s q true).card = (doubleCut_removed P r s q false).card + 1 := by
  have eq := (rep.perimeter P r s (j+1) (by
    intro e hg; simpa only [Nat.cast_add,Nat.cast_one] using cut e hg)).1
  have substantial : 6 ≤ boundaryLength (G := G) (repairedHigh r f s (j+1)) := by rw [eq,nine]; omega
  obtain ⟨q,qh,qs⟩ := repaired_cut_has_exception P r part ac bc cc ra sq separate rep unit cut zero substantial
  obtain ⟨bound,sameOld⟩ := rep.rollback_exception P r cut qh qs
  obtain ⟨opposite,count⟩ := doubleCut_rollback_ears P r rep sq saddle a b diff cut lower (by omega) zero qh qs
  let S := restoreRoot r s q
  have mass := doubleCut_old_charge P r bound
  rw [sameOld,nine,count] at mass
  have minus : charge P S (!S r) = -1 := by
    change (9 : ℤ) = -3 * charge P S (!S r) + 3 * 2 at mass
    omega
  have tally := doubleCut_restore_charge P r qs
  change charge P S (!S r) = _ at tally
  rw [minus,zero] at tally
  exact ⟨q,qh,qs,bound,opposite,sameOld,count,minus,by omega⟩

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.doubleCut_old_charge
#print axioms HeZhang.FacialMap.Sphere.Branch411.doubleCut_nine_restores_charge
