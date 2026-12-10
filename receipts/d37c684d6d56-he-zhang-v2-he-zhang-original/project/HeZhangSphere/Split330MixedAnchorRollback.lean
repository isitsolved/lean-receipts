import HeZhangSphere.Split330MixedAnchor
import HeZhangSphere.Parallel330MixedJunctionRollback
import HeZhangSphere.Branch330FractionalAnchorRollback

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam
open private ray_low_from_strict root_below_ray_tip from HeZhangSphere.Branch330FractionalJunction

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t u : Face G}

/-- At the anchor band with a two-band gap, deleting the integer arm
preserves the actual cut, the saturated star, the strict witnesses on
every face, and the pointwise strict high region. -/
theorem MixedRepairs.anchor_cut_rollback {x : Fin n} {f g p F : Fin n → ℚ}
    (rep : MixedRepairs P r t u f g p) (anchor : level P r x = height P r (corner u)/6)
    (gap : level P r x+2 ≤ height P r (corner t)/6)
    (join : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) g p)) x)
    (full : ∀ e, atVertex x e → load P F e = 1)
    (occ : ∀ a, 0 < occupancyQ P F a)
    {s : Face G → Bool} (cut : MixedLevelCut F s (level P r x : ℚ)) :
    let F₀ := anchorPotential P (Branch222.combine (initial P r) f p) x
    let k : ℚ := level P r x
    MixedLevelCut F₀ s k ∧
      (∀ e, atVertex x e → load P F₀ e = 1) ∧
      (∀ a : Face G, ∃ v ∈ a.val, Strict s (s a) v ∧ F₀ v ≠ k) ∧
      (∀ v, k < F v ↔ k < F₀ v) := by
  dsimp only
  obtain ⟨same,star⟩ := rep.junction_rollback anchor gap join
  let k : ℚ := level P r x
  let F₀ := anchorPotential P (Branch222.combine (initial P r) f p) x
  have levelIff (v : Fin n) : F v = k ↔ F₀ v = k := by
    rcases same v with eq|⟨high,high₀⟩
    · rw [eq]
    · exact iff_of_false high.ne' high₀.ne'
  have cut₀ : MixedLevelCut F₀ s k := by
    intro e diff
    obtain ⟨ls,ld⟩ := cut e diff
    exact ⟨(levelIff _).mp ls,(levelIff _).mp ld⟩
  refine ⟨cut₀,fun e hit => (star e hit).symm.trans (full e hit),?_,?_⟩
  · intro a
    obtain ⟨v,va,pure,off⟩ := occupied_strict P cut a (occ a)
    exact ⟨v,va,pure,fun atLevel => off ((levelIff v).mpr atLevel)⟩
  · intro v
    rcases same v with eq|⟨high,high₀⟩
    · rw [eq]
    · exact iff_of_true high high₀


set_option maxHeartbeats 800000 in
/-- If the integer arm begins at least two bands above the splice,
an omitted anchor-band cut has its saturated anchor on the far shore. -/
theorem MixedRepairs.anchor_cut_far_of_gap {x v : Fin n} {f g h H : Fin n → ℚ}
    (rep : MixedRepairs P r t u f g h)
    (integer : 2 ≤ arity P r t) (fractional : Critical P r (center v))
    (anchor : level P r x = height P r (corner u)/6)
    (ended : EndedRay P r (level P r x))
    (gap : level P r x+2 ≤ height P r (corner t)/6) (pos : 0 < level P r x)
    (join : H = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) g h)) x)
    (unit : ∀ e, atVertex x e → load P H e = 1)
    (covered : ∀ a, 1 ≤ occupancyQ P H a) (sq : r.val.length = 4)
    (separate : ¬Disk.AdjacentSquares G)
    {s : Face G → Bool} (yes : ∃ a, s a = true) (no : ∃ a, s a = false)
    (cut : MixedLevelCut H s (level P r x : ℚ)) (zero : charge P s (!s r) = 0)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v)) :
    Strict s (!s r) x := by
  classical
  let k := level P r x
  let F := anchorPotential P (Branch222.combine (initial P r) f h) x
  obtain ⟨boundary,full,witness,_⟩ := rep.anchor_cut_rollback anchor gap join unit
    (fun a => by linarith [covered a]) cut
  change MixedLevelCut F s (k : ℚ) at boundary
  obtain ⟨_,ray⟩ := rep.source
  obtain ⟨c,_,_,proper,_,_,_⟩ := rep.armColors
  have bands := rep.bBands
  have hBin := bands.binary P r
  have hu : height P r (corner u) = 6*k := by
    have modU := height_mod P r (corner u)
    simp [phase] at modU
    omega
  have ur : u ≠ r := by
    intro same
    rw [same,root_height] at anchor
    omega
  have noX {e : Edge G} (diff : s (left G e) ≠ s (right G e)) : ¬atVertex x e := by
    intro near
    have value : load P F e = 1 := full e near
    have eq := boundary e diff
    simp [load,eq.1,eq.2] at value
  let mask (v : Fin n) : ℕ := if v = x then 1 else 0
  have maskCut : BoundaryAt s mask 0 := fun e diff => by
    have a : src G e ≠ x := fun eq => noX diff (.inl eq)
    have b : dst G e ≠ x := fun eq => noX diff (.inr eq)
    simp [mask,a,b]
  obtain ⟨L⟩ := link_exists (G := G) x
  have pureX : Strict s (s (L.face 0)) x :=
    strict_off_level maskCut (by simp [mask] : mask x ≠ 0) (L.incident 0)
  by_cases anchorFar : s (L.face 0) = !s r
  · exact anchorFar ▸ pureX
  exfalso
  have rootX : Strict s (s r) x := by
    have same : s (L.face 0) = s r := by
      cases a : s r <;> cases b : s (L.face 0) <;> simp_all
    exact same ▸ pureX
  have hLow {v} (hv : level P r v ≤ k) : h v = initial P r v := rep.bLow v (by omega)
  have fHigh {v} (hv : k ≤ level P r v) : f v = initial P r v :=
    (ray.invariants P r).2.1 v (by omega)
  have offX {v : Fin n} (vx : v ≠ x) :
      (level P r v ≤ k → F v = f v) ∧ (k ≤ level P r v → F v = h v) := by
    have eq : F v = f v+h v-initial P r v := by simp [F,Branch222.combine,anchorPotential,vx]
    exact ⟨fun l => by rw [eq,hLow l,add_sub_cancel_right],
      fun l => by rw [eq,fHigh l,add_comm,add_sub_cancel_right]⟩
  have aboveOfSmall {v : Fin n} (small : f v < (k : ℚ)) : level P r v < k := by
    apply lt_of_not_ge
    intro high
    rw [fHigh high,initial] at small
    exact not_lt_of_ge (by exact_mod_cast high : (k : ℚ) ≤ level P r v) small
  obtain ⟨j,jk⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  have cutAtK {v : Fin n} (small : f v < (k : ℚ)) {q : Face G} (vq : v ∈ q.val) :
      Strict s (s q) v := by
    have old := aboveOfSmall small
    have vx : v ≠ x := fun eq => by subst v; exact (lt_irrefl _ old)
    let w (v : Fin n) : ℕ := if F v = (k : ℚ) then 0 else 1
    have wCut : BoundaryAt s w 0 := by
      intro e diff
      have eq := boundary e diff
      simp [w,eq.1,eq.2]
    refine strict_off_level wCut ?_ vq
    rw [show w v = if F v = (k : ℚ) then 0 else 1 from rfl, (offX vx).1 old.le]
    simp [small.ne]
  have lowF (v : Fin n) (small : f v < (k : ℚ)) : Strict s (s r) v := by
    apply ray_low_from_strict P r ray j s
    · intro z hz q zq
      apply cutAtK _ zq
      simpa [jk,Nat.cast_add,Nat.cast_one] using hz
    · simpa [jk,Nat.cast_add,Nat.cast_one] using small
  have rootU : s u = s r := by
    obtain ⟨z,zu,pure,off⟩ := witness u
    by_cases zx : z = x
    · exact rootX u (zx ▸ zu)
    have rad := height_of_radius P r zu
    have old : level P r z ≤ k := by
      rw [hu] at rad
      unfold level
      cases col : P.part z <;> simp [phase,col] at rad <;> omega
    have below : f z < (k : ℚ) := by
      have eq := (offX zx).1 old
      change F z ≠ (k : ℚ) at off
      rw [eq] at off
      refine lt_of_le_of_ne ?_ off
      by_cases same : level P r z = k
      · simp [fHigh (by omega : k ≤ level P r z),initial,same]
      · have bound : (level P r z : ℚ)+1 ≤ k := by
          exact_mod_cast (show level P r z+1 ≤ k by omega)
        rcases ray.range P r z with val|val <;> unfold Branch411.initial at val <;> linarith
    exact lowF z below u zu
  obtain ⟨_,z,zu,zw,zl,zRoot,altered,blackRoot⟩ := root_below_ray_tip P r ray pos hu lowF
  have allZ : Strict s (s r) z := fun q zq => by
    by_cases eq : q = u
    · exact eq ▸ rootU
    · exact zRoot q zq eq
  have preRoot {v : Fin n} (lv : level P r v < k) (atK : f v = (k : ℚ)) :
      Strict s (s r) v := by
    have lowBound : (k : ℚ) ≤ (level P r v : ℚ)+1 := by
      rcases ray.range P r v with a|a <;> unfold Branch411.initial at a <;> linarith
    have lev : level P r v+1 = k := by
      have : k ≤ level P r v+1 := by exact_mod_cast lowBound
      omega
    have change : f v ≠ initial P r v := by
      rw [atK,initial]
      exact (show (level P r v : ℚ) < k by exact_mod_cast lv).ne'
    cases pc : P.part v
    · exact blackRoot v pc lev change
    · exact (altered v pc lev change).symm ▸ allZ
  have inwardBoundary (e : Edge G) (diff : s (left G e) ≠ s (right G e)) :
      h (src G e) = (k : ℚ) ∧ h (dst G e) = (k : ℚ) := by
    obtain ⟨al,bl⟩ := dart_ends ((faceOf_eq G).mp (rfl : faceOf G e.val = left G e))
    obtain ⟨br,ar⟩ := dart_ends ((faceOf_eq G).mp (rfl : faceOf G (reverseDart G e.val) = right G e))
    have agree {v : Fin n} (incident : atVertex v e) (vl : v ∈ (left G e).val)
        (vr : v ∈ (right G e).val) (fK : F v = (k : ℚ)) : h v = (k : ℚ) := by
      have vx : v ≠ x := fun eq => noX diff (eq ▸ incident)
      by_cases high : k ≤ level P r v
      · exact ((offX vx).2 high).symm.trans fK
      have atK := ((offX vx).1 (by omega)).symm.trans fK
      have root := preRoot (by omega) atK
      exact False.elim (diff ((root _ vl).trans (root _ vr).symm))
    exact ⟨agree (.inl rfl) al ar (boundary e diff).1,agree (.inr rfl) bl br (boundary e diff).2⟩
  have fixedZero (v : Fin n) (z : level P r v = 0) : h v = 0 := by
    rw [hLow (by omega),initial,z]; rfl
  obtain ⟨p,cast,div,width,flatWidth⟩ := bands.width P r hBin fixedZero inwardBoundary zero
  have faces (q : Face G) : s q = !s r ↔ ∃ v ∈ q.val, highPart p s (!s r) k v = true := by
    refine ⟨fun sq => ?_,fun ⟨v,vq,hv⟩ => (of_decide_eq_true hv).2 q vq⟩
    obtain ⟨v,vq,pure,ne⟩ := witness q
    have vx : v ≠ x := fun eq => by
      have opp := (rootX q (eq ▸ vq)).symm.trans sq
      cases sr : s r <;> simp [sr] at opp
    have hs : (k : ℚ) < h v := by
      by_cases hk : k ≤ level P r v
      · have ne' : h v ≠ (k : ℚ) := ((offX vx).2 hk) ▸ ne
        apply lt_of_le_of_ne _ ne'.symm
        apply le_of_not_gt
        intro small
        have root := bands.low_shore P r inwardBoundary v small q vq
        have opp := root.symm.trans sq
        cases sr : s r <;> simp [sr] at opp
      · have fne : f v ≠ (k : ℚ) := ((offX vx).1 (by omega)) ▸ ne
        have lim : (level P r v : ℚ)+1 ≤ k := by
          exact_mod_cast (show level P r v+1 ≤ k by omega)
        have small : f v < (k : ℚ) := by
          apply lt_of_le_of_ne _ fne
          rcases ray.range P r v with h|h <;> unfold Branch411.initial at h <;> linarith
        have opp := (lowF v small q vq).symm.trans sq
        cases sr : s r <;> simp [sr] at opp
    have pHigh : k < p v := by rw [←cast] at hs; exact_mod_cast hs
    exact ⟨v,vq,decide_eq_true ⟨pHigh,sq ▸ pure⟩⟩
  obtain ⟨hi,lo,minimum⟩ := Branch222.high_shores P r sq yes no zero faces
  have differ : boundaryLength (G := G) (highPart p s (!s r) k) ≠ 3 :=
    fun three => noThree ⟨_,three,hi,lo⟩
  have ears := ended.ordinary_ear_count_at_or_above P r sq s (k := k) (by omega)
  have six : boundaryLength (G := G) (highPart p s (!s r) k) = 6 := by omega
  rcases bands (k+1) with flat|⟨a,d,b,w,mv,lb,lw,values⟩
  · have le := flatWidth flat
    omega
  have bw : b ≠ w := unequal G (dartOf G mv.across)
  have changed : h b ≠ initial P r b := by
    intro eq
    have move := values b lb
    simp [bw,eq] at move
    linarith
  have distinct := (rep.inward_nonroot_below_integer P r c proper sq integer fractional
    ur join covered changed (by omega)).2 a d b w mv changed
  exact no_six_inward_of_separation P r bands hBin cast inwardBoundary zero six sq pos ended
    (by omega) mv lb values c proper distinct separate noThree


set_option maxHeartbeats 800000 in
/-- In the lower-splice gap the actual low face can be restored after
removing the integer arm. The remaining strict high region is read from
the fractional inward potential with the same restored shore labels. -/
theorem MixedRepairs.anchor_restore_low_face {x : Fin n} {f g h H : Fin n → ℚ}
    (rep : MixedRepairs P r t u f g h) (xu : x ∈ u.val)
    (anchor : level P r x = height P r (corner u)/6)
    (gap : level P r x+2 ≤ height P r (corner t)/6)
    (pos : 0 < level P r x)
    (join : H = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) g h)) x)
    (unit : ∀ e, atVertex x e → load P H e = 1)
    (covered : ∀ a, 0 < occupancyQ P H a) {s : Face G → Bool}
    (cut : MixedLevelCut H s (level P r x : ℚ))
    (far : Strict s (!s r) x) :
    ∃ q : Fin n → ℕ, (∀ v, (q v : ℚ) = h v) ∧
      let S := Branch411.restoreRoot r s u
      MixedLevelCut h S (level P r x : ℚ) ∧
      (∀ b : Face G, height P r (corner b) ≤ 6 * level P r x → b ≠ u → s b = s r) ∧
      (∀ v, f v < (level P r x : ℚ) → Strict s (s r) v) ∧
      (∀ b : Face G, s b = !s r → x ∉ b.val →
        ∃ v ∈ b.val, highPart q S (!S r) (level P r x) v = true) ∧
      ∀ v, highPart q S (!S r) (level P r x) v = true ↔
        ((level P r x : ℚ) < H v ∧ Strict s (!s r) v) ∧ v ≠ x := by
  classical
  let k := level P r x
  let a := u
  let F := anchorPotential P (Branch222.combine (initial P r) f h) x
  let S := Branch411.restoreRoot r s a
  have rootFar : s r ≠ !s r := by cases sr : s r <;> simp [sr]
  have aFar := far a xu
  obtain ⟨bound,_,witness,highIff⟩ := rep.anchor_cut_rollback anchor gap join unit covered cut
  change MixedLevelCut F s (k : ℚ) at bound
  obtain ⟨_,ray⟩ := rep.source
  have bands := rep.bBands
  have ha : height P r (corner a) = 6*k := by
    have modU := height_mod P r (corner a)
    simp [phase] at modU
    change level P r x = height P r (corner a)/6 at anchor
    omega
  have junction : level P r x = k := rfl
  have hLow {v} (hv : level P r v ≤ k) : h v = initial P r v := rep.bLow v (by omega)
  have fHigh {v} (hv : k ≤ level P r v) : f v = initial P r v :=
    (ray.invariants P r).2.1 v (by omega)
  have offX {v : Fin n} (vx : v ≠ x) :
      (level P r v ≤ k → F v = f v) ∧ (k ≤ level P r v → F v = h v) := by
    have eq : F v = f v+h v-initial P r v := by simp [F,Branch222.combine,anchorPotential,vx]
    exact ⟨fun l => by rw [eq,hLow l,add_sub_cancel_right],
      fun l => by rw [eq,fHigh l,add_comm,add_sub_cancel_right]⟩
  have flowRoot (v : Fin n) (hf : f v < (k : ℚ)) : Strict s (s r) v := by
    obtain ⟨j,jk⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    let mask (v : Fin n) : ℕ := if F v = (k : ℚ) then 0 else 1
    have bd : BoundaryAt s mask 0 := fun e diff =>
      by simp [mask,(bound e diff).1,(bound e diff).2]
    refine ray_low_from_strict P r ray j s ?_ v ?_
    · intro w hw b wb
      have hf : f w < (k : ℚ) := by simpa [jk,Nat.cast_add,Nat.cast_one] using hw
      have low : level P r w < k := by
        apply lt_of_not_ge
        intro high
        rw [fHigh high,initial] at hf
        exact (not_lt_of_ge (by exact_mod_cast high : (k : ℚ) ≤ level P r w)) hf
      have wx : w ≠ x := by intro eq; rw [eq,junction] at low; omega
      have off : mask w ≠ 0 := by simp [mask,(offX wx).1 low.le,hf.ne]
      exact strict_off_level bd off wb
    · simpa [jk,Nat.cast_add,Nat.cast_one] using hf
  obtain ⟨small,w,wa,ww,wl,wOther,isW,blackRoot⟩ := root_below_ray_tip P r ray pos ha flowRoot
  have before {v : Fin n} (vl : level P r v < k) (fv : f v = (k : ℚ)) :
      v = w ∨ Strict s (s r) v := by
    have lim : (k : ℚ) ≤ (level P r v : ℚ)+1 := by
      rcases ray.range P r v with j|j <;> unfold Branch411.initial at j <;> linarith
    have near : level P r v+1 = k := by
      have h : k ≤ level P r v+1 := by exact_mod_cast lim
      omega
    have change : f v ≠ initial P r v := by
      rw [fv,initial]
      exact (show (level P r v : ℚ) < k by exact_mod_cast vl).ne'
    cases ht : P.part v
    · exact .inr (blackRoot v ht near change)
    · exact .inl (isW v ht near change)
  have onA {v} (va : v ∈ a.val) : level P r v ≤ k := by
    have hv := height_of_radius P r va
    cases cv : P.part v <;> simp [phase,cv,ha] at hv <;> unfold level <;> omega
  have valueOnA {v} (va : v ∈ a.val) (vx : v ≠ x) : F v = (k : ℚ) := by
    have atMost : F v ≤ (k : ℚ) := by
      by_cases old : level P r v = k
      · rw [(offX vx).2 old.ge,hLow old.le,initial,old]
      have lt : (level P r v : ℚ)+1 ≤ k := by
        exact_mod_cast (show level P r v+1 ≤ k from by have := onA va; omega)
      rw [(offX vx).1 (onA va)]
      rcases ray.range P r v with eq|eq <;> unfold Branch411.initial at eq <;> linarith
    apply le_antisymm atMost
    apply le_of_not_gt
    intro small
    have root := flowRoot v (by simpa [(offX vx).1 (onA va)] using small)
    exact rootFar ((root a va).symm.trans aFar)
  have cut (e : Edge G) (diff : S (left G e) ≠ S (right G e)) :
      h (src G e) = (k : ℚ) ∧ h (dst G e) = (k : ℚ) := by
    have neq {v} (vx : v ≠ x) (vL : v ∈ (left G e).val) (vR : v ∈ (right G e).val)
        (atK : F v = (k : ℚ)) : h v = (k : ℚ) := by
      by_cases high : k ≤ level P r v
      · exact ((offX vx).2 high).symm.trans atK
      rcases before (by omega) (((offX vx).1 (by omega)).symm.trans atK) with eq|root
      · subst v
        have wwRoot (q : Face G) (wq : w ∈ q.val) : S q = s r := by
          by_cases qa : q = a
          · simp [S,Branch411.restoreRoot,qa]
          · simpa [S,Branch411.restoreRoot,qa] using wOther q wq qa
        exact False.elim (diff ((wwRoot _ vL).trans (wwRoot _ vR).symm))
      · have bbRoot (q : Face G) (vq : v ∈ q.val) : S q = s r := by
          by_cases qa : q = a
          · simp [S,Branch411.restoreRoot,qa]
          · simpa [S,Branch411.restoreRoot,qa] using root q vq
        exact False.elim (diff ((bbRoot _ vL).trans (bbRoot _ vR).symm))
    have through {b : Face G} (ba : b ≠ a) (farB : s b ≠ s r) {v : Fin n}
        (va : v ∈ a.val) (vb : v ∈ b.val) : h v = (k : ℚ) := by
      by_cases vx : v = x
      · subst v
        rw [hLow junction.le,initial,junction]
      have atK := valueOnA va vx
      by_cases high : k ≤ level P r v
      · exact ((offX vx).2 high).symm.trans atK
      rcases before (by omega) (((offX vx).1 (by omega)).symm.trans atK) with rfl|root
      · exact False.elim (farB (wOther _ vb ba))
      · exact False.elim (farB (root _ vb))
    obtain ⟨al,bl⟩ := dart_ends ((faceOf_eq G).mp (rfl : faceOf G e.val = left G e))
    obtain ⟨br,ar⟩ := dart_ends ((faceOf_eq G).mp (rfl : faceOf G (reverseDart G e.val) = right G e))
    by_cases el : left G e = a
    · have er : right G e ≠ a := by
        intro er
        exact diff (congrArg S (el.trans er.symm))
      have side : s (right G e) ≠ s r := by simpa [S,Branch411.restoreRoot,el,er,ne_comm] using diff
      exact ⟨through er side (el ▸ al) ar,through er side (el ▸ bl) br⟩
    · by_cases er : right G e = a
      · have side : s (left G e) ≠ s r := by simpa [S,Branch411.restoreRoot,el,er] using diff
        exact ⟨through el side (er ▸ ar) al,through el side (er ▸ br) bl⟩
      · have old : s (left G e) ≠ s (right G e) := by simpa [S,Branch411.restoreRoot,el,er] using diff
        have ax : src G e ≠ x := fun ex => old ((far _ (ex ▸ al)).trans (far _ (ex ▸ ar)).symm)
        have bx : dst G e ≠ x := fun ex => old ((far _ (ex ▸ bl)).trans (far _ (ex ▸ br)).symm)
        exact ⟨neq ax al ar (bound e old).1,neq bx bl br (bound e old).2⟩
  have initZero (v : Fin n) (vl : level P r v = 0) : h v = 0 := by rw [hLow (by omega),initial,vl]; rfl
  have nat (v : Fin n) : ∃ d : ℕ, (d : ℚ) = h v := by
    by_cases vz : level P r v = 0
    · exact ⟨0,by simp [initZero v vz]⟩
    rcases bands.range P r v with eq|eq
    · exact ⟨_,eq.symm⟩
    · exact ⟨level P r v-1,by rw [Nat.cast_sub (by omega)]; exact eq.symm⟩
  choose q val using nat
  have sr : S r = s r := by simp [S,Branch411.restoreRoot]
  have pure {v : Fin n} (va : v ∉ a.val) : Strict S (!S r) v ↔ Strict s (!s r) v := by
    have notA (d : Face G) (vd : v ∈ d.val) : d ≠ a := fun e => va (e ▸ vd)
    constructor <;> intro h d vd <;> simpa [sr,S,Branch411.restoreRoot,notA d vd] using h d vd
  have shape (v : Fin n) : highPart q S (!S r) k v = true ↔
      ((k : ℚ) < H v ∧ Strict s (!s r) v) ∧ v ≠ x := by
    simp only [decide_eq_true_eq,highPart]
    constructor
    · rintro ⟨qHigh,strict⟩
      have va : v ∉ a.val := fun hit => by
        have contradiction := strict a hit
        change S a = !S r at contradiction
        rw [sr,show S a = s r by simp [S,Branch411.restoreRoot]] at contradiction
        exact rootFar contradiction
      have vx : v ≠ x := fun eq => va (eq ▸ xu)
      have hHigh : (k : ℚ) < h v := by rw [←val]; exact_mod_cast qHigh
      have old : k ≤ level P r v := by
        apply Nat.le_of_not_gt
        intro smallV
        rw [hLow smallV.le,initial] at hHigh
        exact (not_lt_of_ge (by exact_mod_cast smallV.le : (level P r v : ℚ) ≤ k)) hHigh
      rw [←((offX vx).2 old)] at hHigh
      exact ⟨⟨(highIff v).mpr hHigh,(pure va).mp strict⟩,vx⟩
    · rintro ⟨⟨pHigh,strict⟩,vx⟩
      have fV : (k : ℚ) < F v := (highIff v).mp pHigh
      have va : v ∉ a.val := fun hit => fV.ne' (valueOnA hit vx)
      have old : k ≤ level P r v := by
        apply Nat.le_of_not_gt
        intro smallV
        have lv : (level P r v : ℚ)+1 ≤ k := by exact_mod_cast (show level P r v+1 ≤ k by omega)
        rw [(offX vx).1 smallV.le] at fV
        rcases ray.range P r v with h|h <;> unfold Branch411.initial at h <;> linarith
      rw [(offX vx).2 old,←val] at fV
      exact ⟨by exact_mod_cast fV,(pure va).mpr strict⟩
  refine ⟨q,val,cut,small,flowRoot,?_,shape⟩
  intro b bFar bx
  obtain ⟨v,vb,pure,off⟩ := witness b
  have vx : v ≠ x := fun eq => bx (eq ▸ vb)
  change F v ≠ (k : ℚ) at off
  have gt : (k : ℚ) < F v := by
    apply lt_of_le_of_ne _ off.symm
    apply le_of_not_gt
    intro low
    have old : level P r v ≤ k := by
      apply Nat.le_of_not_gt
      intro hi
      rw [(offX vx).2 hi.le] at low
      have lb : (k : ℚ)+1 ≤ level P r v := by
        exact_mod_cast (show k+1 ≤ level P r v by omega)
      rcases bands.range P r v with same|down <;> unfold initial at * <;> linarith
    rw [(offX vx).1 old] at low
    exact rootFar ((flowRoot v low b vb).symm.trans bFar)
  exact ⟨v,vb,(shape v).mpr ⟨⟨(highIff v).mpr gt,bFar ▸ pure⟩,vx⟩⟩


/-- For a far black anchor in the lower-splice gap, the actual matching
cannot use the outward edge because that edge reaches a root-side face. -/
theorem MixedRepairs.black_anchor_mate_on_low_face {x z : Fin n} {b : Face G}
    {f g h H : Fin n → ℚ} (rep : MixedRepairs P r t u f g h)
    (geometry : TwoThirds P r u x z b)
    (anchor : level P r x = height P r (corner u)/6)
    (gap : level P r x+2 ≤ height P r (corner t)/6)
    (pos : 0 < level P r x)
    (join : H = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) g h)) x)
    (unit : ∀ e, atVertex x e → load P H e = 1)
    (covered : ∀ a, 0 < occupancyQ P H a) {s : Face G → Bool}
    (cut : MixedLevelCut H s (level P r x : ℚ))
    (far : Strict s (!s r) x) (M : Perfect G)
    (internal : ∀ c v, Strict s c v → Strict s c (M.mate v)) :
    M.mate x ∈ u.val := by
  obtain ⟨_,_,_,small,_,_,_⟩ := rep.anchor_restore_low_face geometry.fan.2.1 anchor gap
    pos join unit covered cut far
  have hu : height P r (corner u) = 6 * level P r x := by
    have modU := height_mod P r (corner u)
    simp [phase] at modU
    omega
  have bu : b ≠ u := fun eq => geometry.notShared (eq.symm ▸ geometry.fan.2.1)
  have rootB := small b (geometry.low.trans hu).le bu
  by_contra off
  have mate := next_white_unique geometry.fan.2.1 geometry.across (M.adjacent x) geometry.outside off
  have pure := internal (!s r) x far
  have conflict := rootB.symm.trans (pure b (mate ▸ geometry.opposite))
  cases co : s r <;> simp [co] at conflict

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.MixedRepairs.anchor_cut_rollback

#print axioms HeZhang.FacialMap.Sphere.Branch330.MixedRepairs.anchor_cut_far_of_gap

#print axioms HeZhang.FacialMap.Sphere.Branch330.MixedRepairs.anchor_restore_low_face

#print axioms HeZhang.FacialMap.Sphere.Branch330.MixedRepairs.black_anchor_mate_on_low_face
