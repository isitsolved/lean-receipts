import HeZhangSphere.Branch330MixedRecordedWidth
import HeZhangSphere.Split330MixedBelowGateCharge

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- Immediately below the integer saddle, moving the exceptional low
arrival to the root side removes the source repair from the cut. -/
theorem mixed_first_gate_rollback_low_face
    {s u q : Face G} {m k : ℕ} {f h : Fin n → ℚ} {d : Face G → Bool}
    (ray : Branch411.Repaired P r m u f) (arm : InwardBands P r h)
    (pos : 0 < k) (before : k+1 = height P r (corner s)/6)
    (fixed : ∀ v, level P r v < height P r (corner s)/6 → h v = initial P r v)
    (cut : MixedLevelCut (Branch222.combine (initial P r) f h) d (k : ℚ))
    (qh : height P r (corner q) ≤ 6*k) (qs : d q ≠ d r) :
    height P r (corner q) = 6*k ∧ d q = d u ∧
      MixedLevelCut h (Branch411.restoreRoot r d q) (k : ℚ) := by
  classical
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have proj : MixedLevelCut (Branch222.combine (initial P r) f h) d ((j : ℚ)+1) := by
    simpa [Nat.cast_succ] using cut
  have lowF {v : Fin n} (lo : f v < (j : ℚ)+1) :
      Strict d (d r) v := by
    apply mixed_source_inward_low_shore P r ray arm proj
    rcases arm.range P r v with same|down <;> unfold Branch222.combine <;> linarith
  have tiny {v : Fin n} (lt : level P r v < j) : Strict d (d r) v := by
    apply lowF
    have le : (level P r v : ℚ)+1 ≤ j := by exact_mod_cast lt
    rcases ray.range P r v with val|val <;> unfold Branch411.initial at val <;> linarith
  have old {v : Fin n} (vk : level P r v = j) (fix : f v = initial P r v) :
      Strict d (d r) v := lowF (by rw [fix,initial,vk]; linarith)
  have qr : q ≠ r := fun eq => qs (congrArg d eq)
  obtain ⟨v,vq,vlo⟩ := lower_incident_center P r qr
  have vj : level P r v = j := by
    have le : level P r v ≤ j := by unfold level; omega
    exact le_antisymm le (le_of_not_gt (fun lt => qs (tiny lt q vq)))
  rcases ray.band P r j with unchanged|⟨p,a,b,z,fan,arr,bj,zj,changes⟩
  · exact (qs (old vj (unchanged v vj) q vq)).elim
  have unchanged {v : Fin n} (vj : level P r v = j) (vb : v ≠ b) (vz : v ≠ z) :
      f v = initial P r v := by
    have eq := changes v vj
    simpa [vb,vz,Branch411.initial,initial] using eq
  have blackRoot : Strict d (d r) b := by
    intro g bg
    obtain ⟨w,wp,wg⟩ := common_edge_at_vertex (List.mem_toFinset.mp p.property)
      (List.mem_toFinset.mp g.property) fan.2.1 bg
    have adj := touch_adj (List.mem_toFinset.mp p.property) wp
    have wz : w ≠ z := fun e => arr.leftOld (e ▸ (touch_ends wp).2)
    have wb : w ≠ b := fun e => (G.simple b).2 (e ▸ adj)
    have lev := Branch411.arrival_levels P r fan arr
    have wj := (lev.2.2.1 w adj wz).trans (lev.1.symm.trans bj)
    exact old wj (unchanged wj wb wz) g (touch_ends wg).2
  have whiteRoot (g : Face G) (zg : z ∈ g.val) (ga : g ≠ a) : d g = d r :=
    blackRoot g (other_corners_shared (G.symmetric _ _ arr.across) arr.wedge.1 arr.leftNew zg ga)
  have vb : v ≠ b := fun e => qs (blackRoot q (e ▸ vq))
  have vz : v = z := Classical.byContradiction (fun ne => qs (old vj (unchanged vj vb ne) q vq))
  have qa : q = a := Classical.byContradiction (fun ne => qs (whiteRoot q (vz ▸ vq) ne))
  subst a
  have ah : height P r (corner q) = 6*j.succ := by
    have rise := arr.unitRise
    have lev := (Branch411.arrival_levels P r fan arr).1
    have hm := height_mod P r (corner p)
    simp [phase] at hm
    omega
  have qLevel {v : Fin n} (vq : v ∈ q.val) : level P r v ≤ j.succ := by
    have rad := height_of_radius P r vq
    cases col : P.part v <;> simp [phase,col] at rad <;> unfold level <;> omega
  have atQ {v : Fin n} (vq : v ∈ q.val) (vz : v ≠ z) : h v = (j.succ : ℚ) := by
    have vb : v ≠ b := fun e => qs (blackRoot _ (e ▸ vq))
    have vf := fixed v (by have := qLevel vq; omega)
    have eq : level P r v = j.succ := by
      apply le_antisymm (qLevel vq)
      apply le_of_not_gt
      intro low
      by_cases band : level P r v = j
      · exact qs (old band (unchanged band vb vz) q vq)
      · exact qs (tiny (by omega : level P r v < j) q vq)
    simp [vf,initial,eq]
  refine ⟨ah,mixed_low_exception_takes_terminal P r ray arm proj qh qs,?_⟩
  intro e diff
  have lm := side_contains (e := e) (show left G e ∈ sides e by simp [sides])
  have rm := side_contains (e := e) (show right G e ∈ sides e by simp [sides])
  by_cases el : left G e = q
  · have er : right G e ≠ q := fun er => diff (congrArg _ (el.trans er.symm))
    have lr : d r ≠ d (right G e) := by simpa [Branch411.restoreRoot,el,er] using diff
    exact ⟨atQ (el ▸ lm.1) (fun eq => lr (whiteRoot _ (eq ▸ rm.1) er).symm),
      atQ (el ▸ lm.2) (fun eq => lr (whiteRoot _ (eq ▸ rm.2) er).symm)⟩
  by_cases er : right G e = q
  · have lr : d (left G e) ≠ d r := by simpa [Branch411.restoreRoot,el,er] using diff
    exact ⟨atQ (er ▸ rm.1) (fun eq => lr (whiteRoot _ (eq ▸ lm.1) el)),
      atQ (er ▸ rm.2) (fun eq => lr (whiteRoot _ (eq ▸ lm.2) el))⟩
  · have old : d (left G e) ≠ d (right G e) := by
      simpa [Branch411.restoreRoot,el,er] using diff
    have undo {v : Fin n} (vl : v ∈ (left G e).val) (vr : v ∈ (right G e).val)
        (val : Branch222.combine (initial P r) f h v = (j : ℚ)+1) : h v = (j.succ : ℚ) := by
      rcases ray.range P r v with eq|eq
      · simpa [Branch222.combine,eq,Branch411.initial,initial,Nat.cast_succ] using val
      · have lev : (level P r v : ℚ) ≤ (j : ℚ)+1 := by
          rcases arm.range P r v with same|down <;> unfold Branch411.initial at eq <;>
            unfold initial at * <;> unfold Branch222.combine at val <;> linarith
        have bound : level P r v ≤ j+1 := by
          have hl : (level P r v : ℚ) ≤ (j+1 : ℕ) := by push_cast; linarith
          exact_mod_cast hl
        by_cases top : level P r v = j+1
        · have fix := fixed v (by omega : level P r v < height P r (corner s)/6)
          simp only [Branch222.combine,fix,add_sub_cancel_right,eq,Branch411.initial,top,
            Nat.cast_add,Nat.cast_one] at val
          linarith
        have fix := fixed v (by omega : level P r v < height P r (corner s)/6)
        have band : level P r v = j := by
          simp only [Branch222.combine,fix,add_sub_cancel_right,eq,Branch411.initial] at val
          exact_mod_cast (show (level P r v : ℚ) = j by linarith)
        have vb : v ≠ b := fun e => old ((blackRoot _ (e ▸ vl)).trans (blackRoot _ (e ▸ vr)).symm)
        have vz : v ≠ z := fun e => old ((whiteRoot _ (e ▸ vl) el).trans (whiteRoot _ (e ▸ vr) er).symm)
        have fv := unchanged band vb vz
        simpa [Branch222.combine,fv,Nat.cast_succ] using val
    exact ⟨undo lm.1 rm.1 (proj e old).1,undo lm.2 rm.2 (proj e old).2⟩

/-- A balanced omission through the first lowered black tip gives a
cut for the integer arm alone after restoring the exceptional arrival.
The fractional maximum keeps the saddle's side, and the same matching
can fail to preserve the restored far shore only across that arrival. -/
theorem mixed_first_black_gate_actual_rollback
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    {s u extra : Face G} {w x : Fin n} {f h z F : Fin n → ℚ}
    (rep : MixedRepairs P r s u f h z)
    (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w))
    (uRegular : arity P r u ≤ 1) (ur : u ≠ r)
    (extraDifferent : classColor A B extra ≠ classColor A B r)
    (xsOcc : occupancyQ P F s = 1)
    (anchor : level P r x = height P r (corner u)/6) (xu : x ∈ u.val)
    (join : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) h z)) x)
    (full : ∀ e, atVertex x e → load P F e = 1)
    (occ : ∀ q, occupancyQ P F q = 1 + (if q = extra then 1 else 0))
    {d : Face G → Bool} {k : ℕ}
    (pos : 0 < k) (before : k+1 = height P r (corner s)/6)
    (below : k < level P r x) (cut : MixedLevelCut F d (k : ℚ))
    (yes : ∃ g, d g = true) (no : ∃ g, d g = false)
    (zero : charge P d (!d r) = 0)
    (M : Perfect G) (internal : ∀ b y, Strict d b y → Strict d b (M.mate y))
    {b : Fin n} (black : P.part b = false) (bk : level P r b = k+1)
    (moved : h b ≠ initial P r b)
    (hit : ∃ e : Edge G, atVertex b e ∧ BondEdge d e) :
    ∃ q : Face G, height P r (corner q) = 6*k ∧ d q = !d r ∧ d u = !d r ∧
      let D := Branch411.restoreRoot r d q
      MixedLevelCut h D (k : ℚ) ∧
      (∀ v, CenterPeak P r v → Strict D (D s) v) ∧
      (∃ e : Edge G, atVertex b e ∧ atVertex (M.mate b) e ∧
        s ∈ sides e ∧ selected P r e ∧ BondEdge d e ∧ BondEdge D e) ∧
      (∀ v, Strict D (!D r) v → (Strict D (!D r) (M.mate v) ↔ M.mate v ∉ q.val)) := by
  classical
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have covered (g : Face G) : 1 ≤ occupancyQ P F g := by rw [occ]; split_ifs <;> norm_num
  have order : height P r (corner s)/6 ≤ height P r (corner u)/6 := by omega
  obtain ⟨t,b',y,mv,bb,yb,vals,xs⟩ := rep.first_integer_rhombus P r c proper sq saddle
    uRegular ur order anchor join xsOcc (covered u)
  have byNe : b ≠ y := fun eq => by simp [eq,mv.white] at black
  have bEq : b = b' := Classical.byContradiction (fun ne =>
    moved (by simpa [ne,byNe] using vals b (bk.trans before)))
  subst b'
  obtain ⟨m,ray⟩ := rep.source
  have proj : MixedLevelCut (Branch222.combine (initial P r) f h) d (k : ℚ) :=
    (rep.boundary_reductions (join ▸ full) (join ▸ cut)).1
      (by rw [←anchor]; exact_mod_cast below)
  have values (v : Fin n) (vk : level P r v = k+1) := vals v (vk.trans before)
  obtain ⟨_,strict⟩ := mixed_next_inward_white_off_boundary P r ray rep.aBands
    proj mv (yb.trans before.symm) values
  have pureY := strict t mv.target
  have split : d s ≠ d t := by
    intro eq
    have all (g : Face G) (bg : b ∈ g.val) : d g = d t := by
      by_cases gs : g = s
      · simpa [gs] using eq
      exact pureY g (other_corners_shared mv.across mv.start.onFace
        (((mv.tips P r s).1.mpr rfl).2) bg gs)
    obtain ⟨e,be,cross⟩ := hit
    exact cross ((all _ (Branch222.endpoints_on_face be (by simp [sides]))).trans
      (all _ (Branch222.endpoints_on_face be (by simp [sides]))).symm)
  have noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v) := by
    rintro ⟨R,len,left,right⟩
    exact no_three_seam part ac bc cc qa qb qc R len ⟨left,right⟩
  obtain ⟨q,qh,qFar⟩ := mixed_first_gate_requires_low_corner P r rep c proper sq saddle
    frac uRegular noThree anchor xu xs join full (fun g => by linarith [covered g])
    mv pos below bk values cut pureY split yes no zero
  obtain ⟨qh',qu,rollback⟩ :=
    mixed_first_gate_rollback_low_face P r ray rep.aBands pos before rep.aLow proj qh qFar
  have far : d q = !d r := by cases hr : d r <;> cases hq : d q <;> simp_all
  let D := Branch411.restoreRoot r d q
  have root : D r = d r := by simp [D,Branch411.restoreRoot]
  have qLevel {v : Fin n} (vq : v ∈ q.val) : level P r v ≤ k := by
    have rad := height_of_radius P r vq
    cases col : P.part v <;> simp [phase,col] at rad <;> unfold level <;> omega
  have sq' : s ≠ q := fun e => by rw [e,qh'] at before; omega
  have sameS : D s = d s := by simp [D,Branch411.restoreRoot,sq']
  have flipStrict (v : Fin n) : Strict D (!D r) v ↔ Strict d (!d r) v ∧ v ∉ q.val := by
    constructor
    · intro hv
      have vq : v ∉ q.val := by
        intro mem
        have eq := hv q mem
        simp only [D,Branch411.restoreRoot,if_pos rfl,root] at eq
        cases co : d r <;> simp [co] at eq
      exact ⟨fun g vg => by
        have gq : g ≠ q := fun e => vq (e ▸ vg)
        simpa [D,Branch411.restoreRoot,gq,root] using hv g vg,vq⟩
    · rintro ⟨hv,vq⟩ g vg
      have gq : g ≠ q := fun e => vq (e ▸ vg)
      simpa [D,Branch411.restoreRoot,gq,root] using hv g vg
  refine ⟨q,qh',far,qu.symm.trans far,rollback,?_,?_,?_⟩
  · intro v peak
    have pure := mixed_integer_previous_band_fractional_peak P r part ac bc cc qa qb qc ra sq
      rep saddle frac extraDifferent xu join occ mv bk values proj v peak
    obtain ⟨v₀,_,_,hi,unique⟩ := mixed_fractional_peak_above_both_saddles P r part ac bc cc qa qb qc
      ra sq saddle frac
    have vHi : height P r (corner s) < height P r (center v) := (unique v peak).symm ▸ hi
    intro g vg
    have gq : g ≠ q := fun e => by have le := qLevel (e ▸ vg); unfold level at le; omega
    simpa [D,Branch411.restoreRoot,gq,sq'] using pure g vg
  · obtain ⟨_,_,_,_,_,_,e,be,me,se,sel,cross⟩ :=
      mixed_first_black_gate_matching_remainder P r rep c proper saddle frac sq uRegular
        ur anchor join full xsOcc (covered u) before below cut M internal black bk moved hit
    have lq : left G e ≠ q := fun eq => by
      have le := qLevel (eq ▸ Branch222.endpoints_on_face be (by simp [sides] : left G e ∈ sides e))
      omega
    have rq : right G e ≠ q := fun eq => by
      have le := qLevel (eq ▸ Branch222.endpoints_on_face be (by simp [sides] : right G e ∈ sides e))
      omega
    exact ⟨e,be,me,se,sel,cross,by simpa [BondEdge,D,Branch411.restoreRoot,lq,rq] using cross⟩
  · intro v hv
    have mate := internal _ _ ((flipStrict _).mp hv).1
    rw [flipStrict]
    exact ⟨And.right,fun out => ⟨mate,out⟩⟩

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_first_gate_rollback_low_face
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_first_black_gate_actual_rollback
