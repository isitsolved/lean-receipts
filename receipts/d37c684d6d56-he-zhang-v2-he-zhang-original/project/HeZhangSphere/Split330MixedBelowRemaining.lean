import HeZhangSphere.Split330MixedBelow
import HeZhangSphere.Split330MixedBelowGate

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam Branch411
open private arrival_determined from HeZhangSphere.FoldSaddle

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Two old low ears immediately below the integer saddle force the
saddle onto the far shore. Each ear traces to a different root ray,
and one of these is the ray that terminates at the saddle. -/
theorem restored_two_ears_predecessor_contains_saddle
    {s : Face G → Bool} {k : ℕ} {t : Face G} (sq : r.val.length = 4)
    (integer : 2 ≤ arity P r t) (kt : height P r (corner t)/6 = k+1)
    (cut : BoundaryAt s (level P r) k) (two : (lowWhites P r s k).card = 2) :
    s t = !s r := by
  classical
  obtain ⟨x,hx,y,hy,xy⟩ := Finset.one_lt_card.mp (show 1 < (lowWhites P r s k).card by omega)
  obtain ⟨ox,a,d,b,ax,dx,sd⟩ := fractional_old_ear_arrival P r sq cut hx hy xy
  obtain ⟨oy,c,e,w,ay,dy,se⟩ := fractional_old_ear_arrival P r sq cut hy hx xy.symm
  have rootsDistinct : ox ≠ oy := by
    intro same
    subst oy
    obtain ⟨rfl,rfl⟩ := ax.deterministic P r ay
    exact xy (arrival_determined P r (ax.fan P r) dx dy).2
  obtain ⟨z,wedge⟩ := saddle_has_wedge P r integer
  obtain ⟨o,oroot,black,j,p,v,arm,arr,_⟩ := saddle_wedge_on_terminal_arm P r integer wedge
  have jk : j = k := by
    have rise := arr.unitRise
    have ph := arm_height P r arm
    omega
  subst j
  let roots := r.val.filter (fun u => !P.part u)
  have len : roots.length = 2 := by
    have total := (List.filter_append_perm P.part r.val).length_eq
    have white := face_whites P r
    simp only [List.length_append] at total
    unfold roots
    omega
  have rootX := ax.base_fan P r
  have rootY := ay.base_fan P r
  have sameRoot : o = ox ∨ o = oy := by
    by_contra ne
    have bound := packing_length [o,ox,oy] roots
      (by simp [(not_or.mp ne).1,(not_or.mp ne).2,rootsDistinct])
      (by simp [roots,oroot,black,rootX.1,rootX.2.1,rootY.1,rootY.2.1])
    simp [len] at bound
  rcases sameRoot with rfl|rfl
  · obtain ⟨rfl,rfl⟩ := arm.deterministic P r ax
    rw [(arrival_determined P r (arm.fan P r) arr dx).1]
    exact sd
  · obtain ⟨rfl,rfl⟩ := arm.deterministic P r ay
    rw [(arrival_determined P r (arm.fan P r) arr dy).1]
    exact se

/-- The two residual configurations of a matched omission below the
fractional anchor. The shore and the matching are those of the original
omission. -/
def BelowAnchorObstruction (t u : Face G) (f g : Fin n → ℚ)
    (M : Perfect G) (s : Face G → Bool) (k : ℕ) : Prop :=
    (∃ (a d : Face G) (b w : Fin n), Inward P r a d b w ∧ level P r b = k+1 ∧
      g b = Branch600.initial P r b - 1 ∧
      (∀ q, w ∈ q.val → Strict s (s q) w) ∧
      ∃ y z : Fin n, y ≠ z ∧ (M.mate b = y ∨ M.mate b = z) ∧
        ∀ l, l = y ∨ l = z → l ∈ G.neighbors b ∧ l ≠ w ∧ level P r l = k ∧
          f l = Branch600.initial P r l ∧
          ∃ e : Edge G, atVertex b e ∧ atVertex l e ∧ selected P r e ∧ BondEdge s e) ∨
    (height P r (corner t)/6 = k+1 ∧
      ∃ (m : ℕ) (q : Face G), Repaired P r m u f ∧ MixedLevelCut f s (k : ℚ) ∧
        height P r (corner q) = 6*k ∧ s q = !s r ∧
        let S := restoreRoot r s q
        BoundaryAt S (level P r) k ∧ charge P S (!S r) = -1 ∧
        boundaryLength (G := G) (highShore P r S k) = 9 ∧
        (lowWhites P r S k).card = 2 ∧
        (Disk.shoreGraph G (highShore P r S k)).Preconnected ∧ S t = !S r)

/-- The strictly lower part of an actual remaining mixed omission.
Either its next A rhombus contributes both descending legs to the
actual cut, or the cut is immediately below the saddle and rolls back
to an original negative nine-boundary with two ears. -/
theorem mixed_remaining_below_anchor
    {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (separate : ¬Disk.AdjacentSquares G)
    {t u c : Face G} {x v : Fin n} (integer : 2 ≤ arity P r t)
    (fractional : Critical P r (center v))
    {f g p F : Fin n → ℚ} (rep : MixedRepairs P r t u f g p)
    (anchor : level P r x = height P r (corner u)/6) (fractionBand : level P r v = level P r x)
    (join : F = anchorPotential P (Branch222.combine (Branch600.initial P r) f
      (Branch222.combine (Branch600.initial P r) g p)) x)
    (full : ∀ e, atVertex x e → load P F e = 1)
    (occ : ∀ q, 0 < occupancyQ P F q)
    {M : Perfect G} {s : Face G → Bool} {k : ℕ}
    (positive : 0 < k) (below : k < level P r x)
    (remaining : height P r (corner t)/6 ≤ k+1)
    (bound : MixedLevelCut F s (k : ℚ)) (yes : ∃ q, s q = true) (no : ∃ q, s q = false)
    (zero : charge P s (!s r) = 0)
    (internal : ∀ b w, Strict s b w → Strict s b (M.mate w))
    (tally : ∀ b, shoreCount s b A = shoreCount s b B ∧
      shoreCount s b A = shoreCount s b C + (if s c = b then 1 else 0)) :
    BelowAnchorObstruction P r t u f g M s k := by
  classical
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  have cut : MissedLevel (G := G) F j s := by
    simpa only [Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one] using bound
  have far : ∃ q : Face G, s q = !s r := by
    cases side : s r
    · simpa [side] using yes
    · simpa [side] using no
  have many := fractional_matched_shore_many P part ac bc cc M internal bound occ c tally _ far
  rcases mixed_below_anchor_next_black_or_restored_nine P r part ac bc cc qa qb qc ra sq
    separate integer fractional rep anchor join full occ below cut yes no zero many (tally _).1
    with ⟨b,e,black,bk,moved,be,cross⟩|⟨before,m,q,ray,sourceCut,qh,qs,old,neg,nine,ears⟩
  · obtain ⟨m,ray⟩ := rep.source
    have projected : MixedLevelCut (Branch222.combine (Branch600.initial P r) f g) s
        (j.succ : ℚ) :=
      (rep.boundary_reductions (join ▸ full) (join ▸ bound)).1
        (by rw [←anchor]; exact_mod_cast below)
    rcases rep.aBands (j.succ+1) with fixed|⟨a,d,b',w,mv,bb,wb,values⟩
    · exact (moved (fixed b (by omega))).elim
    have bw : b ≠ w := fun e => by simp [e,mv.white] at black
    have hit : b = b' := by
      by_contra ne
      exact moved (by simpa [ne,bw] using values b (by omega))
    subst b'
    obtain ⟨strict,y,z,yz,legs⟩ := mixed_next_black_gate_has_two_lower_legs P r ray rep.aBands
      projected mv bb values ⟨e,be,cross⟩
    have mateW : M.mate b ≠ w := by
      intro eq
      have mateB : M.mate w = b := by rw [←eq,M.invol]
      have pure := internal (s d) w (strict d mv.target)
      rw [mateB] at pure
      have left := Branch222.endpoints_on_face be
        (show left G e ∈ sides e by simp [sides])
      have right := Branch222.endpoints_on_face be
        (show right G e ∈ sides e by simp [sides])
      exact cross ((pure _ left).trans (pure _ right).symm)
    have mateLeg : M.mate b = y ∨ M.mate b = z := by
      by_contra ne
      have nd : [M.mate b,w,y,z].Nodup := by
        simp [mateW,(not_or.mp ne).1,(not_or.mp ne).2,
          (legs y (.inl rfl)).2.1.symm,(legs z (.inr rfl)).2.1.symm,yz]
      have cap := packing_length [M.mate b,w,y,z] (G.neighbors b) nd
        (by simp [M.adjacent b,mv.across,(legs y (.inl rfl)).1,(legs z (.inr rfl)).1])
      simp [G.cubic] at cap
    exact .inl ⟨a,d,b,w,mv,bb,by simpa [bw] using values b bb,strict,y,z,yz,mateLeg,legs⟩
  · have sourceCut' : MixedLevelCut f s (j.succ : ℚ) := by
      simpa only [Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one] using sourceCut
    let S := restoreRoot r s q
    let R := highShore P r S (j+1)
    have outside : ∃ w, R w = false := by
      obtain ⟨w,wr⟩ := List.exists_mem_of_length_pos (l := r.val) (by omega)
      have radius := incident_height (P := P) wr
      have wl : level P r w = 0 := by
        unfold level
        cases co : P.part w <;> simp [phase,co] at radius <;> omega
      exact ⟨w,by simp [R,highShore,highPart,wl]⟩
    have noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
        largeShore R ∧ largeShore (fun w => !R w) := by
      rintro ⟨R,e,left,right⟩
      exact no_three_seam part ac bc cc qa qb qc R e ⟨left,right⟩
    have connected : (Disk.shoreGraph G R).Preconnected := by
      by_contra disconnected
      obtain ⟨w,peak,low⟩ := disconnected_old_nine_has_first_peak P r old nine outside noThree disconnected
      obtain ⟨a,_,rise,unique⟩ := mixed_fractional_peak_above_saddle P r part ac bc cc
        qa qb qc ra sq integer fractional
      rw [←unique w peak,low] at rise
      have residue := height_mod P r (center v)
      have beforeV : j+1 < level P r v := fractionBand.symm ▸ below
      unfold level at beforeV
      cases co : P.part v <;> simp [phase,co] at residue <;> omega
    have predecessor : height P r (corner t)/6 = j+1+1 := by omega
    have saddleFar := restored_two_ears_predecessor_contains_saddle P r sq integer predecessor old ears
    exact .inr ⟨by omega,m,q,ray,sourceCut',qh,qs,old,neg,nine,ears,connected,saddleFar⟩

/-- Retain the original construction, matching and cut while refining
the below-anchor outcome of the mixed forcing entry point. -/
theorem mixed_forcing_or_remaining_bands_with_below_obstruction (P : Bipartition G) (r : Face G)
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {t : Face G} {v : Fin n}
    (integer : 2 ≤ arity P r t) (fractional : Critical P r (center v))
    (separate : ¬Disk.AdjacentSquares G) :
    cfSize G (2*A.length+B.length) ∨
      ∃ (x : Fin n) (c u : Face G) (f g p F : Fin n → ℚ)
        (M : Perfect G) (s : Face G → Bool) (k : ℕ),
      c.val ∈ C ∧ x ∈ c.val ∧ MixedRepairs P r t u f g p ∧
      EndedRay P r (level P r x) ∧ level P r x = height P r (corner u)/6 ∧
      level P r v = level P r x ∧
      F = anchorPotential P (Branch222.combine (Branch600.initial P r) f
        (Branch222.combine (Branch600.initial P r) g p)) x ∧
      Binary P F ∧ (supp P F).card = 2*A.length+B.length ∧
      (∀ e, atVertex x e → load P F e = 1) ∧
      (∀ a, occupancyQ P F a = 1 + (if a = c then 1 else 0)) ∧
      (∃ a, s a = true) ∧ (∃ a, s a = false) ∧
      ConnectedSide (fun a => s a = true) ∧ ConnectedSide (fun a => s a = false) ∧
      MixedLevelCut F s (k : ℚ) ∧ (∀ b, charge P s b = 0) ∧
      (∀ b w, Strict s b w → Strict s b (M.mate w)) ∧
      (∀ b, shoreCount s b A = shoreCount s b B ∧
        shoreCount s b A = shoreCount s b C + (if s c = b then 1 else 0)) ∧
      0 < k ∧ (k ≤ level P r x ∨ k < height P r (corner t)/6) ∧
      (level P r x ≤ k ∨ height P r (corner t)/6 ≤ k+1) ∧
      (level P r x ≤ k ∨ BelowAnchorObstruction P r t u f g M s k) := by
  rcases mixed_forcing_or_remaining_bands P r part ac bc cc qa qb qc ra sq integer fractional separate
    with done|⟨x,c,u,f,g,p,F,M,s,k,cm,cx,rep,ended,anchor,fracBand,join,bin,size,full,slots,
      yes,no,ct,cf,cut,zero,internal,counts,pos,upper,lower⟩
  · exact .inl done
  refine .inr ⟨x,c,u,f,g,p,F,M,s,k,cm,cx,rep,ended,anchor,fracBand,join,bin,size,full,slots,
    yes,no,ct,cf,cut,zero,internal,counts,pos,upper,lower,?_⟩
  by_cases below : k < level P r x
  · have lowerT := lower.resolve_left (Nat.not_le_of_gt below)
    have occ (q : Face G) : 0 < occupancyQ P F q := by rw [slots]; split_ifs <;> norm_num
    exact .inr (mixed_remaining_below_anchor P r part ac bc cc qa qb qc ra sq separate
      integer fractional rep anchor fracBand join full occ pos below lowerT cut yes no (zero _) internal counts)
  · exact .inl (Nat.le_of_not_gt below)

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.restored_two_ears_predecessor_contains_saddle
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_remaining_below_anchor
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_forcing_or_remaining_bands_with_below_obstruction
