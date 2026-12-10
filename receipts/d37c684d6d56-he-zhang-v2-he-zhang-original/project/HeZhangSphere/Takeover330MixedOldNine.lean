import HeZhangSphere.Takeover330MixedPeakSeparation
import HeZhangSphere.Takeover330MixedRegularStrand

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam
open private mixed_a_peak_unique from HeZhangSphere.Branch330MixedPeakAbove
open private root_zero from HeZhangSphere.Branch600Assembly

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem balance_after_exchanging_A
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    {d : Face G → Bool} {a q : Face G} (ar : a ≠ r) (aq : a ≠ q)
    (aA : a.val ∈ A) (qA : q.val ∈ A) (aRoot : d a = d r) (qFar : d q = !d r)
    (tally : shoreCount d (!d r) A = shoreCount d (!d r) B) :
    let D : Face G → Bool := fun g => if g = a then !d r else d g
    let S := Branch411.restoreRoot r D q
    shoreCount S (!S r) A = shoreCount S (!S r) B := by
  classical
  let D : Face G → Bool := fun g => if g = a then !d r else d g
  let S := Branch411.restoreRoot r D q
  let b := !d r
  have DRoot : D r = d r := by simp [D,ar.symm]
  have root : S r = d r := by simp [S,Branch411.restoreRoot,DRoot]
  change shoreCount S (!S r) A = shoreCount S (!S r) B
  rw [root]
  let E := Finset.univ.filter (fun g : Face G => g.val ∈ A ∧ d g = b)
  have dst : Finset.univ.filter (fun g : Face G => g.val ∈ A ∧ S g = b) = insert a (E.erase q) := by
    ext g
    by_cases ga : g = a
    · subst g
      simp [S,Branch411.restoreRoot,D,aq,aA,b]
    by_cases gq : g = q
    · subst g
      cases co : d r <;> simp [S,Branch411.restoreRoot,DRoot,ga,b,co]
    simp [E,S,Branch411.restoreRoot,D,ga,gq]
  have xA : shoreCount S b A = shoreCount d b A := by
    unfold shoreCount
    rw [dst,Finset.card_insert_of_not_mem,Finset.card_erase_of_mem]
    · have qm : q ∈ E := by simp [E,qA,qFar,b]
      have pos := Finset.card_pos.mpr ⟨q,qm⟩
      change E.card - 1 + 1 = E.card
      omega
    · simp [E,qA,qFar,b]
    · cases co : d r <;> simp [E,aRoot,b,co]
  have xB : shoreCount S b B = shoreCount d b B := by
    unfold shoreCount
    congr 1
    ext g
    by_cases ga : g = a
    · subst g
      have off : a.val ∉ B := main_A_not_B part aA
      simp [off]
    by_cases gq : g = q
    · subst g
      have off : q.val ∉ B := main_A_not_B part qA
      simp [off]
    simp [S,Branch411.restoreRoot,D,ga,gq]
  exact xA.trans (tally.trans xB.symm)

private theorem restored_B_peak_far
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B)
    {S : Face G → Bool} {k : ℕ} {s p l : Face G}
    (old : BoundaryAt S (level P r) k)
    (slots : ∀ g : Face G, occupancyQ P (Branch411.initial P r) g =
      1 - (if g = r then 1 else 0) - (if g = p then 1 else 0) +
        (if g = s then 1 else 0) - (if g = l then 1 else 0))
    (sRoot : S s = S r) (lA : l.val ∈ A) (lFar : S l = !S r)
    (tally : shoreCount S (!S r) A = shoreCount S (!S r) B) :
    S p = !S r := by
  classical
  by_contra np
  let b := !S r
  have farRoot : S r ≠ b := by cases co : S r <;> simp [b,co]
  have flat (e : Edge G) (cross : S (left G e) ≠ S (right G e)) :
      Branch411.initial P r (src G e) = (k : ℚ) ∧ Branch411.initial P r (dst G e) = (k : ℚ) := by
    obtain ⟨x,y⟩ := old e cross
    simp [Branch411.initial,x,y]
  have mass (X : List (List (Fin n))) :
      (∑ g : Face G, if g.val ∈ X ∧ S g = b then occupancyQ P (Branch411.initial P r) g else 0) =
      (shoreCount S b X : ℚ) - (if l.val ∈ X then 1 else 0) := by
    have elem (g : Face G) :
        (if g.val ∈ X ∧ S g = b then occupancyQ P (Branch411.initial P r) g else 0) =
        (if g.val ∈ X ∧ S g = b then (1 : ℚ) else 0) -
          (if g = l then if l.val ∈ X then 1 else 0 else 0) := by
      by_cases good : g.val ∈ X ∧ S g = b
      · have gr : g ≠ r := fun eq => farRoot (eq ▸ good.2)
        have gp : g ≠ p := fun eq => np (eq ▸ good.2)
        have gs : g ≠ s := fun eq => farRoot (sRoot.symm.trans (eq ▸ good.2))
        simp only [if_pos good,slots,if_neg gr,if_neg gp,if_neg gs,sub_zero,add_zero]
        by_cases gl : g = l
        · subst g
          simp [good.1]
        · simp [gl]
      · by_cases gl : g = l
        · subst g
          have off : l.val ∉ X := fun mem => good ⟨mem,lFar⟩
          simp [good,off]
        · simp [good,gl]
    simp_rw [elem]
    rw [Finset.sum_sub_distrib]
    simp [shoreCount,Finset.sum_boole]
  have a := shore_sum P (Branch411.initial P r) k S b flat A
    (fun l mem => part.mem_iff.mp (by simp [mem])) ac
  have b' := shore_sum P (Branch411.initial P r) k S b flat B
    (fun l mem => part.mem_iff.mp (by simp [mem])) bc
  rw [mass,if_pos lA] at a
  rw [mass,if_neg (main_A_not_B part lA),sub_zero] at b'
  have eq : (shoreCount S b A : ℚ) = (shoreCount S b B : ℚ) := by exact_mod_cast tally
  linarith

variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
variable (ra : r.val ∈ A) (sq : r.val.length = 4)
include part ac bc cc qa qb qc ra sq

/-- An original nine-edge high shore at or above the integer saddle
and below the fractional saddle cannot contain both integer peaks. -/
theorem mixed_old_nine_cannot_contain_both_integer_peaks
    {S : Face G → Bool} {k : ℕ} {s p l : Face G} {w : Fin n}
    (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w))
    (sk : height P r (corner s)/6 ≤ k) (kw : k < level P r w)
    (old : BoundaryAt S (level P r) k)
    (width : boundaryLength (G := G) (highShore P r S k) = 9)
    (pB : p.val ∈ B) (p0 : arity P r p = 0)
    (lA : l.val ∈ A) (lr : l ≠ r) (l0 : arity P r l = 0)
    (lAbove : height P r (corner s) < height P r (corner l))
    (pFull : ∀ v ∈ p.val, highShore P r S k v = true)
    (lFull : ∀ v ∈ l.val, highShore P r S k v = true) : False := by
  classical
  let R := highShore P r S k
  let U (t : Site G) := height P r (corner s) < height P r t
  have sHeight : height P r (corner s) = 6*(height P r (corner s)/6) := by
    have mod := height_mod P r (corner s)
    simp [phase] at mod
    omega
  have noThree : ¬∃ T : Fin n → Bool, boundaryLength (G := G) T = 3 ∧
      largeShore T ∧ largeShore (fun v => !T v) := by
    rintro ⟨T,len,ta,tb⟩
    exact no_three_seam part ac bc cc qa qb qc T len ⟨ta,tb⟩
  have outside : ∃ v, R v = false := by
    obtain ⟨v,vr⟩ := List.exists_mem_of_length_pos (show 0 < r.val.length by omega)
    have root : ¬Strict S (!S r) v := by
      intro hv
      have := hv r vr
      cases co : S r <;> simp [co] at this
    exact ⟨v,by simp [R,highShore,highPart,root]⟩
  obtain ⟨w',peak,high,unique⟩ := mixed_fractional_peak_above_saddle P r part ac bc cc qa qb qc ra sq saddle frac
  have conn : (Disk.shoreGraph G R).Preconnected := by
    apply Classical.byContradiction
    intro disc
    obtain ⟨v,vPeak,hv⟩ := disconnected_old_nine_has_first_peak P r old width outside noThree disc
    have atW := height_mod P r (center w)
    cases color : P.part w <;> simp [phase,color] at atW <;>
      rw [unique v vPeak] at hv <;> unfold level at kw <;> omega
  have before : height P r (corner s) < 6*level P r w := by omega
  obtain ⟨v,vPeak,fromB⟩ := mixed_B_peak_reaches_fractional_peak P r part ac bc cc qa qb qc ra sq
    saddle frac pB p0 before
  have upper {v : Fin n} (hv : R v = true) : U (center v) := by
    have lev : k < level P r v := (of_decide_eq_true hv).1
    unfold U level at *
    omega
  obtain ⟨i,il⟩ := List.exists_mem_of_length_pos
    (show 0 < l.val.length by
      have := (G.facial _ (List.mem_toFinset.mp l.property)).2
      omega)
  obtain ⟨j,jp⟩ := List.exists_mem_of_length_pos
    (show 0 < p.val.length by
      have := (G.facial _ (List.mem_toFinset.mp p.property)).2
      omega)
  have iR := lFull i il
  have jR := pFull j jp
  obtain ⟨walk⟩ := conn ⟨i,iR⟩ ⟨j,jR⟩
  have follow {v w : {v : Fin n // R v = true}} (path : (Disk.shoreGraph G R).Walk v w) :
      Via U (center v.val) (center w.val) := by
    induction path with
    | @nil v => exact ⟨upper v.property,.refl⟩
    | @cons v w _ step _ rest =>
      exact ⟨upper v.property,(Relation.ReflTransGen.single
        ⟨Spoke.across step,upper v.property,upper w.property⟩).trans rest.2⟩
  have join : Via U (corner l) (center v) := ⟨lAbove,
    ((Relation.ReflTransGen.single ⟨Spoke.out il,lAbove,upper iR⟩).trans
      (follow walk).2).trans ((Relation.ReflTransGen.single
        ⟨Spoke.back jp,upper jR,fromB.1⟩).trans fromB.2)⟩
  exact mixed_integer_and_fractional_peaks_separate P r part ac bc cc qa qb qc ra sq
    saddle frac lA lr l0 vPeak join

/-- The actual negative regular rollback below the anchor cannot
restore to width nine. Its exchanged A face puts the integer peak
on the restored high shore, and the restored face balance then puts
the B peak on that same shore. -/
theorem no_mixed_negative_regular_nine
    {s u extra a t : Face G} {w x b y : Fin n} {f h z F : Fin n → ℚ}
    (rep : MixedRepairs P r s u f h z)
    (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w))
    (anchor : level P r x = height P r (corner u)/6) (xu : x ∈ u.val) (ur : u ≠ r)
    (wBand : level P r w = level P r x)
    (join : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) h z)) x)
    (full : ∀ e, atVertex x e → load P F e = 1)
    (occ : ∀ q, occupancyQ P F q = 1 + (if q = extra then 1 else 0))
    (extraC : extra.val ∈ C)
    {d : Face G → Bool} {k : ℕ} (pos : 0 < k)
    (above : height P r (corner s)/6 ≤ k) (below : k < level P r x)
    (cut : MixedLevelCut F d (k : ℚ))
    (tally : shoreCount d (!d r) A = shoreCount d (!d r) B)
    (mv : Inward P r a t b y) (bk : level P r b = k+1)
    (hit : ∃ e : Edge G, atVertex b e ∧ BondEdge d e) (aRoot : d a = d r)
    {q : Face G} (qh : height P r (corner q) = 6*k)
    (rolled : let D : Face G → Bool := fun g => if g = a then !d r else d g
      MixedLevelCut f D (k : ℚ) ∧
      (∀ g : Face G, D g = !D r ↔ ∃ v ∈ g.val, Branch411.repairedHigh r f D k v = true) ∧
      boundaryLength (G := G) (highShore P r D k) = 9 ∧ D q = !D r) : False := by
  classical
  let col := classColor (G := G) A B
  let D : Face G → Bool := fun g => if g = a then !d r else d g
  let S := Branch411.restoreRoot r D q
  obtain ⟨source,faces,dNine,qFar⟩ := rolled
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have proper := classColor_proper part ac bc cc
  have extraNotA : extra.val ∉ A := fun ea =>
    (List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))).2.2
      _ (List.mem_append_left _ ea) _ extraC rfl
  have extraDifferent : col extra ≠ col r := fun eq =>
    extraNotA (main_class_A_iff.mp (eq.trans (main_class_A_iff.mpr ra)))
  have sColor := saddle_root_color P r col proper saddle
  have atS : occupancyQ P F s = 1 := by
    have se : s ≠ extra := fun eq => extraDifferent (eq ▸ sColor)
    rw [occ,if_neg se,add_zero]
  have atU : 1 ≤ occupancyQ P F u := by rw [occ]; split_ifs <;> norm_num
  have uReg : arity P r u ≤ 1 := by
    by_contra! hReg
    have same := mixed_integer_saddle_unique P r sq saddle frac u hReg
    rw [same] at anchor
    omega
  obtain ⟨m,ray⟩ := rep.source
  have Hcut := (rep.boundary_reductions (join ▸ full) (join ▸ cut)).1
    (show ((j+1 : ℕ) : ℚ) < (height P r (corner u)/6 : ℕ) by
      rw [←anchor]; exact_mod_cast below)
  obtain ⟨e,be,cross⟩ := hit
  have bValue : Branch222.combine (initial P r) f h b = ((j+1 : ℕ) : ℚ) := by
    rcases be with eq|eq
    · exact eq ▸ (Hcut e cross).1
    · exact eq ▸ (Hcut e cross).2
  have moved : h b ≠ initial P r b := by
    intro fixed
    rw [Branch222.combine,fixed,add_sub_cancel_right] at bValue
    rcases ray.range P r b with eq|eq <;>
      unfold Branch411.initial at eq <;> rw [bk] at eq <;> push_cast at eq bValue <;> linarith
  have aColor := rep.regular_gate_root_color P r saddle sq uReg ur anchor (by omega)
    join atS atU mv moved col proper
  have aA : a.val ∈ A := main_class_A_iff.mp (aColor.trans (main_class_A_iff.mpr ra))
  have sourceCut : Branch411.MissedLevel (G := G) f j D := by
    intro e cross
    simpa only [Nat.cast_succ] using source e cross
  obtain ⟨old,sameHigh⟩ := ray.rollback_exception P r sourceCut qh.le qFar
  obtain ⟨_,_,_,fan,arr,_,_,_,_⟩ := ray.exception_band P r sourceCut qh.le qFar
  have qA : q.val ∈ A := main_class_A_iff.mp
    ((Branch411.arrival_color P r col proper fan arr).trans (main_class_A_iff.mpr ra))
  have ah := (mv.band P r).1
  have ar : a ≠ r := by intro eq; rw [eq,root_height] at ah; omega
  have aq : a ≠ q := by intro eq; rw [eq,qh] at ah; omega
  have Droot : D r = d r := by simp [D,ar.symm]
  have root : S r = d r := by simp [S,Branch411.restoreRoot,Droot]
  have qFar' : d q = !d r := by
    change D q = !D r at qFar
    simpa [D,aq.symm,Droot] using qFar
  have restoredBalance := balance_after_exchanging_A r part ar aq aA qA aRoot qFar' tally
  have restoredA : S a = !S r := by simp [S,Branch411.restoreRoot,D,aq,root]
  have aBand : j+1 < height P r (corner a)/6 := by omega
  have sRoot : S s = S r := by
    by_cases sr : s = r
    · simp [sr]
    obtain ⟨v,vs,vh⟩ := lower_incident_center P r sr
    have modS := height_mod P r (corner s)
    simp [phase] at modS
    have vk : level P r v < j+1 := by unfold level; omega
    exact low_strict_root P r old vk s vs
  have vals : ∀ v, level P r v = j+1+1 → h v = initial P r v -
      (if v = b then 1 else 0) - (if v = y then 1 else 0) := by
    rcases rep.aBands (j+1+1) with fixed|⟨a',t',b',y',mv',bb,bw,values⟩
    · exact (moved (fixed b bk)).elim
    have notWhite : b ≠ y' := fun eq => by
      have color := mv.start.black
      simp [eq,mv'.white] at color
    have bEq : b = b' := Classical.byContradiction (fun ne =>
      moved (by simpa [ne,notWhite] using values b bk))
    subst b'
    have yEq : y = y' := by
      apply Classical.byContradiction
      intro ne
      have leg := mv'.blackLegs y mv.across ne
      have yk := mv.flat.symm.trans bk
      omega
    simpa [yEq] using values
  obtain ⟨l,path⟩ := rep.regular_strand_after_move P r col proper extraDifferent xu
    aColor mv bk vals join occ
  have trail := Strand.extend mv path
  have data := trail.endpoint P r col proper
  have lA : l.val ∈ A := main_class_A_iff.mp (data.1.trans (main_class_A_iff.mpr aA))
  have aAbove : height P r (corner s) < height P r (corner a) := by omega
  have lAbove := (via_symm (strand_above P r trail aAbove)).1
  have lr : l ≠ r := by intro eq; rw [eq,root_height] at lAbove; omega
  obtain ⟨p,l',pB,pr,p0,_,l'A,start,slots⟩ :=
    mixed_initial_profile P r part ac bc cc qa qb qc ra sq saddle frac
  have l'0 := (start.endpoint P r col proper).2
  have l'r : l' ≠ r := by
    intro eq
    have sr : s ≠ r := by
      intro e
      rw [e,root_zero P r] at saddle
      omega
    obtain ⟨v,_,hv⟩ := lower_incident_center P r sr
    have hs : 0 < height P r (corner s) := by omega
    have hl := (via_symm (strand_above P r start hs)).1
    rw [eq,root_height] at hl
    omega
  have same := mixed_a_peak_unique P r part ac bc cc qa qb qc ra sq saddle frac l'A lA l'r lr l'0 data.2
  subst l'
  have lFar := (old_cut_integer_repair_same_side P r old (by omega) trail).symm.trans restoredA
  have pFar := restored_B_peak_far P r part ac bc old slots sRoot lA lFar restoredBalance
  have allHigh {g : Face G} (gr : g ≠ r) (g0 : arity P r g = 0) (gFar : S g = !S r) :
      ∀ v ∈ g.val, highShore P r S (j+1) v = true := by
    have gq : g ≠ q := by
      intro eq
      subst g
      cases co : D r <;> simp [S,Branch411.restoreRoot,co] at gFar
    have gFar' : D g = !D r := by simpa [S,Branch411.restoreRoot,gq] using gFar
    have inHigh := repaired_peak_above P r ray gr g0 ((faces g).mp gFar')
    intro v vg
    exact decide_eq_true ⟨inHigh v vg,gFar ▸ strict_off_level old (inHigh v vg).ne' vg⟩
  exact mixed_old_nine_cannot_contain_both_integer_peaks P r part ac bc cc qa qb qc ra sq
    saddle frac above (wBand.symm ▸ below) old (sameHigh.symm ▸ dNine) pB p0 lA lr data.2
    lAbove (allHigh pr p0 pFar) (allHigh lr data.2 lFar)

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_old_nine_cannot_contain_both_integer_peaks
#print axioms HeZhang.FacialMap.Sphere.Branch330.no_mixed_negative_regular_nine
