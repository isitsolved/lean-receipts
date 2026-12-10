import HeZhangSphere.Split330MixedBelowGate
import HeZhangSphere.Branch330IntegerFirstCharge
import HeZhangSphere.Branch330MixedRecordedEars

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
open private high_low from HeZhangSphere.Branch600Ascent
open private level_at_face occupancy_congr_on from HeZhangSphere.Branch330MixedRecorded

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem regular_gate_rim_level {a d : Face G} {b w : Fin n}
    (mv : Inward P r a d b w) (reg : arity P r a = 1)
    {k : ℕ} (bk : level P r b = k+1) :
    ∀ v ∈ a.val, v ≠ b → level P r v = k := by
  have whites := regular_high_wedge_no_high_white P r reg mv.start
  have counts := (caps P r a).1
  rw [whites,List.length_nil,zero_add] at counts
  have one : (highs P r a false).length = 1 := by
    unfold arity at reg
    omega
  have bHigh : b ∈ highs P r a false :=
    (high_mem P r).mpr ⟨mv.start.onFace,mv.start.black,mv.start.high⟩
  have ah : height P r (corner a) = 6*(k+1) := by
    have modA := height_mod P r (corner a)
    simp [phase] at modA
    have := (mv.band P r).1
    omega
  intro v va vb
  have low : height P r (center v) < height P r (corner a) := by
    apply Classical.byContradiction
    intro tooHigh
    have high := lt_of_le_of_ne (Nat.le_of_not_gt tooHigh) (radial_ne P r va).symm
    cases color : P.part v
    · have vHigh := (high_mem P r).mpr ⟨va,color,high⟩
      have cap := packing_length [b,v] (highs P r a false)
        (by simp [vb.symm]) (by simp [bHigh,vHigh])
      simp [one] at cap
    · have vHigh := (high_mem P r).mpr ⟨va,color,high⟩
      simp [whites] at vHigh
  have radius := height_of_radius P r va
  rw [ah] at low radius
  unfold level
  cases color : P.part v <;> simp [phase,color] at radius <;> omega


private theorem sum_map_le {l : List (Fin n)} {f g : Fin n → ℚ}
    (le : ∀ v ∈ l, f v ≤ g v) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (le v (by simp)) (ih (fun w hw => le w (by simp [hw])))

private theorem sum_map_le_strict {l : List (Fin n)} {f g : Fin n → ℚ}
    (le : ∀ v ∈ l, f v ≤ g v) {v : Fin n} (vl : v ∈ l) (lt : f v < g v) :
    (l.map f).sum < (l.map g).sum := by
  induction l with
  | nil => simp at vl
  | cons w l ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp vl with rfl|inside
    · exact add_lt_add_of_lt_of_le lt (sum_map_le (fun j hj => le j (by simp [hj])))
    · exact add_lt_add_of_le_of_lt (le w (by simp))
        (ih (fun j hj => le j (by simp [hj])) inside)

/-- Above the integer saddle's first gate, the source face of a crossing
lowered black tip has room for an incoming lowered white. The incoming
white is strict on the root shore. All other rim centers of the gate
face are unchanged by the outward ray. -/
theorem mixed_regular_black_gate_root_rim
    {t u a d : Face G} {f g p F : Fin n → ℚ} (rep : MixedRepairs P r t u f g p)
    {x : Fin n} (anchor : level P r x = height P r (corner u)/6)
    (join : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) g p)) x)
    (full : ∀ e, atVertex x e → load P F e = 1)
    {s : Face G → Bool} {k : ℕ} (pos : 0 < k) (below : k < level P r x)
    (cut : MixedLevelCut F s (k : ℚ)) (occ : 0 < occupancyQ P F a)
    {b w : Fin n} (mv : Inward P r a d b w) (reg : arity P r a = 1)
    (bk : level P r b = k+1)
    (values : ∀ v, level P r v = k+1 →
      g v = initial P r v - (if v = b then 1 else 0) - (if v = w then 1 else 0))
    (hit : ∃ e : Edge G, atVertex b e ∧ BondEdge s e) :
    s a = s r ∧ f b = (k : ℚ)+1 ∧
      (∀ v ∈ a.val, v ≠ b → f v = (k : ℚ)) ∧
      ∃ z ∈ a.val, P.part z = true ∧ level P r z = k ∧
        g z ≠ initial P r z ∧ Strict s (s r) z := by
  classical
  obtain ⟨m,ray⟩ := rep.source
  have projected := (rep.boundary_reductions (join ▸ full) (join ▸ cut)).1
    (show (k : ℚ) < (height P r (corner u)/6 : ℕ) by rw [←anchor]; exact_mod_cast below)
  have rim := regular_gate_rim_level P r mv reg bk
  have bw : b ≠ w := unequal G (dartOf G mv.across)
  have bDown : g b = initial P r b - 1 := by simp [values b bk,bw]
  have fB := (mixed_vertex_disjoint P r ray rep.aBands b).resolve_right (by linarith)
  obtain ⟨e,be,cross⟩ := hit
  have xNotB : x ≠ b := by
    intro eq
    have one := full e (eq ▸ be)
    have ec := cut e cross
    simp [load,ec.1,ec.2] at one
  have xOff : x ∉ a.val := fun xa => by
    have lv := rim x xa xNotB
    omega
  have aH : height P r (corner a) = 6*(k+1) := by
    have h := (mv.band P r).1
    have residue := height_mod P r (corner a)
    simp [phase] at residue
    omega
  have aRootNe : a ≠ r := fun eq => by rw [eq,root_height] at aH; omega
  have fLe : occupancyQ P f a ≤ 1 := by
    rw [Branch222.repaired_occupancy P r ray,reg,if_neg aRootNe]
    split_ifs <;> norm_num
  let H := Branch222.combine (initial P r) f g
  have sameOcc : occupancyQ P F a = occupancyQ P H a := by
    apply occupancy_congr_on P
    intro v va
    have vb : v ≠ x := fun eq => xOff (eq ▸ va)
    have lv := (level_at_face P r va aH).1
    have pFix := rep.bLow v (by omega)
    simp [join,H,anchorPotential,Branch222.combine,vb,pFix]
  have gPos : 0 < occupancyQ P g a := by
    rw [sameOcc,show occupancyQ P H a = _ from Branch222.combine_occupancy P _ f g _,
      initial_occ P r a,reg] at occ
    norm_num at occ
    linarith
  have wOff := ((mv.tips P r a).1.mpr rfl).2
  obtain ⟨z,za,zWhite,zMove⟩ :
      ∃ z ∈ a.val, P.part z = true ∧ g z ≠ initial P r z := by
    apply Classical.byContradiction
    intro absent
    have fixed (v : Fin n) (va : v ∈ a.val) (white : P.part v = true) :
        g v = initial P r v := Classical.byContradiction (fun moved => absent ⟨v,va,white,moved⟩)
    have le (v : Fin n) (va : v ∈ a.val) :
        signedValue P g v ≤ signedValue P (inwardPotential (initial P r) b w) v := by
      by_cases hitB : v = b
      · subst v
        simp [signedValue,bDown,inwardPotential,bw,mv.start.black]
      have vw : v ≠ w := fun eq => wOff (eq ▸ va)
      cases color : P.part v
      · rcases rep.aBands.range P r v with eq|eq <;>
          simp [signedValue,inwardPotential,hitB,vw,color,eq]
      · simp [signedValue,inwardPotential,hitB,vw,color,fixed v va color]
    have sum := sum_map_le le
    change occupancyQ P g a ≤ occupancyQ P (inwardPotential (initial P r) b w) a at sum
    have da : a ≠ d := fun eq => by have rise := mv.rise; rw [←eq] at rise; omega
    rw [mv.transfers P r,initial_occ P r a,reg,if_neg da,if_pos rfl] at sum
    norm_num at sum
    exact (not_lt_of_ge sum) gPos
  have zb : z ≠ b := fun eq => by simp [eq,mv.start.black] at zWhite
  have zk := rim z za zb
  have zStrict : Strict s (s r) z := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    exact mixed_current_inward_root P r ray rep.aBands
      (by simpa [MixedLevelCut,Nat.cast_succ] using projected) zk zMove
  have after : f b = (k : ℚ)+1 := by simp [fB,initial,bk]
  obtain ⟨_,y₀,y₁,yy,legs⟩ := mixed_next_black_gate_has_two_lower_legs P r ray rep.aBands
    projected mv bk values ⟨e,be,cross⟩
  have legOn (v : Fin n) (hv : v = y₀ ∨ v = y₁) : v ∈ a.val := by
    obtain ⟨adj,vw,_,_,_⟩ := legs v hv
    obtain ⟨L⟩ := link_exists (G := G) b
    obtain ⟨i,ai⟩ := L.corners a mv.start.onFace
    obtain ⟨j,wj⟩ := L.neighbors w mv.across
    have ij : i = j := by
      apply Classical.byContradiction
      intro ij
      exact wOff (wj ▸ (touch_ends (ai ▸ (L.touches i j).mpr ij)).2)
    subst j
    obtain ⟨j,vj⟩ := L.neighbors v adj
    have ij : i ≠ j := fun eq => vw (vj.symm.trans ((congrArg L.nbr eq).symm.trans wj))
    exact vj ▸ (touch_ends (ai ▸ (L.touches i j).mpr ij)).2
  have legWhite (v : Fin n) (hv : v = y₀ ∨ v = y₁) : P.part v = true := by
    simp [P.cross _ _ (legs v hv).1,mv.start.black]
  have zDiff (v : Fin n) (hv : v = y₀ ∨ v = y₁) : z ≠ v := by
    obtain ⟨_,_,_,_,e,_,ve,_,cross⟩ := legs v hv
    intro eq
    have incident := eq.symm ▸ ve
    have l := Branch222.endpoints_on_face incident (show left G e ∈ sides e by simp [sides])
    have r' := Branch222.endpoints_on_face incident (show right G e ∈ sides e by simp [sides])
    exact cross ((zStrict _ l).trans (zStrict _ r').symm)
  have whiteFix (v : Fin n) (va : v ∈ a.val) (white : P.part v = true) :
      f v = initial P r v := by
    by_cases vz : v = z
    · subst v
      exact (mixed_vertex_disjoint P r ray rep.aBands z).resolve_right zMove
    by_cases hv : v = y₀ ∨ v = y₁
    · exact (legs v hv).2.2.2.1
    let ws := a.val.filter P.part
    have cap : ws.length ≤ 3 := by
      have len := (G.facial _ (List.mem_toFinset.mp a.property)).2
      have whites := Fold.face_whites P a
      dsimp [ws]
      omega
    have over := packing_length [v,z,y₀,y₁] ws
      (by simp [vz,(not_or.mp hv).1,(not_or.mp hv).2,zDiff y₀ (.inl rfl),zDiff y₁ (.inr rfl),yy])
      (by simp [ws,va,white,za,zWhite,legOn y₀ (.inl rfl),legOn y₁ (.inr rfl),
        legWhite y₀ (.inl rfl),legWhite y₁ (.inr rfl)])
    simp only [List.length_cons,List.length_nil] at over
    omega
  have fFixed (v : Fin n) (va : v ∈ a.val) : f v = initial P r v := by
    have point (j : Fin n) (ja : j ∈ a.val) :
        signedValue P (initial P r) j ≤ signedValue P f j := by
      cases co : P.part j
      · rcases ray.range P r j with same|up
        · simp [signedValue,co,same,Branch411.initial,initial]
        · simp [signedValue,co,up,Branch411.initial,initial]
      · simp [signedValue,whiteFix j ja co]
    apply Classical.byContradiction
    intro ne
    cases col : P.part v
    · have raised := (ray.range P r v).resolve_left ne
      have strict : signedValue P (initial P r) v < signedValue P f v := by
        simp [signedValue,col,raised,Branch411.initial,initial]
      have sum := sum_map_le_strict point va strict
      change occupancyQ P (initial P r) a < occupancyQ P f a at sum
      rw [initial_occ P r a,reg] at sum
      exact (not_lt_of_ge fLe) sum
    · exact ne (whiteFix v va col)
  exact ⟨zStrict a za,after,fun v va vb => by rw [fFixed v va,initial,rim v va vb],
    z,za,zWhite,zk,zMove,zStrict⟩


/-- Flipping the regular gate face restores the source-level boundary.
The restored far shore acquires the gate black tip, and any other new
strict vertex belongs to the flipped face. -/
theorem mixed_regular_black_gate_rollback
    {m : ℕ} {u a d : Face G} {f g : Fin n → ℚ}
    (ray : Branch411.Repaired P r m u f) (arm : InwardBands P r g)
    {s : Face G → Bool} {k : ℕ}
    (cut : MixedLevelCut (Branch222.combine (initial P r) f g) s (k : ℚ))
    {b w : Fin n} (mv : Inward P r a d b w) (bk : level P r b = k+1)
    (values : ∀ v, level P r v = k+1 →
      g v = initial P r v - (if v = b then 1 else 0) - (if v = w then 1 else 0))
    (aRoot : s a = s r)
    (rim : ∀ v ∈ a.val, v ≠ b → f v = (k : ℚ))
    (hit : ∃ e : Edge G, atVertex b e ∧ BondEdge s e) :
    let S : Face G → Bool := fun q => if q = a then !s r else s q
    MixedLevelCut f S (k : ℚ) ∧ Strict S (!s r) b ∧
      (∀ v, Strict s (!s r) v → Strict S (!s r) v) ∧
      ∀ v, Strict S (!s r) v → ¬Strict s (!s r) v → v ∈ a.val := by
  classical
  let S : Face G → Bool := fun q => if q = a then !s r else s q
  change MixedLevelCut f S (k : ℚ) ∧ Strict S (!s r) b ∧ _ ∧ _
  have wk := mv.flat.symm.trans bk
  obtain ⟨noWhite,strict⟩ := mixed_next_inward_white_off_boundary P r ray arm cut mv wk values
  have wOff := ((mv.tips P r a).1.mpr rfl).2
  have shared (q : Face G) (bq : b ∈ q.val) (qa : q ≠ a) : s q = s d :=
    (strict _ (other_corners_shared mv.across mv.start.onFace wOff bq qa) d mv.target).symm
  obtain ⟨e,be,cross⟩ := hit
  have eL := Branch222.endpoints_on_face be (show left G e ∈ sides e by simp [sides])
  have eR := Branch222.endpoints_on_face be (show right G e ∈ sides e by simp [sides])
  have ds : s d = !s r := by
    have diff : s d ≠ s a := by
      intro eq
      have bSame (q : Face G) (bq : b ∈ q.val) : s q = s a := by
        by_cases qa : q = a
        · simp [qa]
        · exact (shared q bq qa).trans eq
      exact cross ((bSame _ eL).trans (bSame _ eR).symm)
    rw [aRoot] at diff
    cases h : s r <;> cases h' : s d <;> simp [h,h'] at diff ⊢
  have strictB : Strict S (!s r) b := by
    intro q bq
    by_cases qa : q = a
    · simp [S,qa]
    · simp [S,qa,shared q bq qa,ds]
  refine ⟨?_,strictB,?_,?_⟩
  · intro d' cross'
    have offB : ¬atVertex b d' := by
      intro bd
      have l := Branch222.endpoints_on_face bd (show left G d' ∈ sides d' by simp [sides])
      have r' := Branch222.endpoints_on_face bd (show right G d' ∈ sides d' by simp [sides])
      exact cross' ((strictB _ l).trans (strictB _ r').symm)
    by_cases touches : a ∈ sides d'
    · obtain ⟨l,r'⟩ := side_contains touches
      exact ⟨rim _ l (fun eq => offB (.inl eq)),rim _ r' (fun eq => offB (.inr eq))⟩
    have old : s (left G d') ≠ s (right G d') := by
      have al : left G d' ≠ a := fun eq => touches (by simp [sides,eq])
      have ar' : right G d' ≠ a := fun eq => touches (by simp [sides,eq])
      simpa [S,al,ar'] using cross'
    have offW : ¬atVertex w d' := fun hw => old (noWhite d' hw)
    have transfer (v : Fin n) (bv : v ≠ b) (wv : v ≠ w)
        (atK : Branch222.combine (initial P r) f g v = (k : ℚ)) : f v = (k : ℚ) := by
      by_cases fixed : g v = initial P r v
      · simpa [Branch222.combine,fixed] using atK
      have fOld := (mixed_vertex_disjoint P r ray arm v).resolve_right fixed
      have gOld := (arm.range P r v).resolve_left fixed
      have levelEq : (level P r v : ℚ) = (k : ℚ)+1 := by
        rw [Branch222.combine,fOld,gOld,initial] at atK
        linarith
      have levelNat : level P r v = k+1 := by exact_mod_cast levelEq
      exact (fixed (by simpa [bv,wv] using values v levelNat)).elim
    exact ⟨transfer _ (fun eq => offB (.inl eq)) (fun eq => offW (.inl eq)) (cut d' old).1,
      transfer _ (fun eq => offB (.inr eq)) (fun eq => offW (.inr eq)) (cut d' old).2⟩
  · intro v hv q vq
    by_cases qa : q = a
    · simp [S,qa]
    · simpa [S,qa] using hv q vq
  · intro v hs hn
    apply Classical.byContradiction
    intro vo
    apply hn
    intro q vq
    have qa : q ≠ a := fun eq => vo (eq ▸ vq)
    simpa [S,qa] using hs q vq

noncomputable def regularGateAdded (s : Face G → Bool) (a : Face G) (color : Bool) :
    Finset (Fin n) := by
  classical
  exact a.val.toFinset.filter (fun v => P.part v = color ∧ ¬Strict s (!s r) v ∧
    Strict (fun q => if q = a then !s r else s q) (!s r) v)

/-- The strict-side charge after flipping the gate face is precisely
the original charge plus the signed count of newly strict rim vertices. -/
theorem mixed_regular_black_gate_charge {s : Face G → Bool} {a : Face G} (ar : a ≠ r) :
    let S : Face G → Bool := fun q => if q = a then !s r else s q
    charge P S (!S r) = charge P s (!s r) +
      (regularGateAdded P r s a true).card - (regularGateAdded P r s a false).card := by
  classical
  let S : Face G → Bool := fun q => if q = a then !s r else s q
  have sr : S r = s r := by simp [S,ar.symm]
  have point (v : Fin n) :
      (if Strict S (!s r) v then (if P.part v then (1 : ℤ) else -1) else 0) =
        (if Strict s (!s r) v then (if P.part v then 1 else -1) else 0) +
        (if v ∈ regularGateAdded P r s a true then 1 else 0) -
        (if v ∈ regularGateAdded P r s a false then 1 else 0) := by
    by_cases vIn : v ∈ a.val
    · have imp : Strict s (!s r) v → Strict S (!s r) v := by
        intro old q vq
        by_cases qa : q = a
        · simp [S,qa]
        · simpa [S,qa] using old q vq
      by_cases old : Strict s (!s r) v
      · cases c : P.part v <;> simp [regularGateAdded,old,imp old,c]
      · by_cases new : Strict S (!s r) v <;>
          cases c : P.part v <;> simp [regularGateAdded,old,new,vIn,c,S] at *
    · have same : Strict S (!s r) v ↔ Strict s (!s r) v := by
        unfold Strict
        apply forall_congr'
        intro q
        by_cases qa : q = a
        · simp [qa,vIn]
        · simp [S,qa]
      simp [regularGateAdded,vIn,same]
  change charge P S (!S r) = _
  rw [sr]
  unfold charge
  simp_rw [point]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_boole]
  simp


/-- In the regular gate rollback the only newly strict black vertex is
the gate tip. The only possible newly strict whites are its two lower
neighbors. The incoming white and its two rim neighbors stay out of
the restored strict far shore. -/
theorem mixed_regular_gate_added_vertices
    {s : Face G → Bool} {a d : Face G} {b w z y₀ y₁ : Fin n}
    (mv : Inward P r a d b w)
    (aRoot : s a = s r)
    (zIn : z ∈ a.val) (zWhite : P.part z = true) (zRoot : Strict s (s r) z)
    (yy : y₀ ≠ y₁)
    (legs : ∀ v, v = y₀ ∨ v = y₁ → v ∈ G.neighbors b ∧
      ∃ e : Edge G, atVertex b e ∧ atVertex v e ∧ BondEdge s e)
    (bFar : Strict (fun q => if q = a then !s r else s q) (!s r) b) :
    regularGateAdded P r s a false = {b} ∧
      regularGateAdded P r s a true ⊆ {y₀,y₁} := by
  classical
  let S : Face G → Bool := fun q => if q = a then !s r else s q
  have legProfile (v : Fin n) (hv : v = y₀ ∨ v = y₁) :
      v ∈ a.val ∧ P.part v = true ∧ v ≠ z ∧ v ≠ w := by
    obtain ⟨bv,e,be,ve,cross⟩ := legs v hv
    have bwOff := ((mv.tips P r a).1.mpr rfl).2
    have vOffWhite : v ≠ w := by
      intro eq
      have l := Branch222.endpoints_on_face be (show left G e ∈ sides e by simp [sides])
      have r' := Branch222.endpoints_on_face be (show right G e ∈ sides e by simp [sides])
      have other (q : Face G) (hq : q ∈ sides e) : q ≠ a := by
        intro qa
        have vFace := Branch222.endpoints_on_face (eq ▸ ve) hq
        exact bwOff (qa ▸ vFace)
      have leftNe := other (left G e) (by simp [sides])
      have rightNe := other (right G e) (by simp [sides])
      exact cross (by simpa [S,leftNe,rightNe] using (bFar _ l).trans (bFar _ r').symm)
    have vrim : v ∈ a.val := by
      obtain ⟨L⟩ := link_exists (G := G) b
      obtain ⟨i,ai⟩ := L.corners a mv.start.onFace
      obtain ⟨j,wj⟩ := L.neighbors w mv.across
      have ij : i = j := Classical.byContradiction (fun ne =>
        bwOff (wj ▸ (touch_ends (ai ▸ (L.touches i j).mpr ne)).2))
      subst j
      obtain ⟨j,vj⟩ := L.neighbors v bv
      have ij : i ≠ j := fun eq => vOffWhite (vj.symm.trans ((congrArg L.nbr eq).symm.trans wj))
      exact vj ▸ (touch_ends (ai ▸ (L.touches i j).mpr ij)).2
    have vz : v ≠ z := by
      intro eq
      have l := Branch222.endpoints_on_face (eq ▸ ve) (show left G e ∈ sides e by simp [sides])
      have r' := Branch222.endpoints_on_face (eq ▸ ve) (show right G e ∈ sides e by simp [sides])
      exact cross ((zRoot _ l).trans (zRoot _ r').symm)
    exact ⟨vrim,by simp [P.cross _ _ bv,mv.start.black],vz,vOffWhite⟩
  have zOffW : z ≠ w := fun h => ((mv.tips P r a).1.mpr rfl).2 (h ▸ zIn)
  have bz : z ∉ G.neighbors b := by
    intro nz
    have over := packing_length [z,w,y₀,y₁] (G.neighbors b)
      (by simp [zOffW,(legProfile y₀ (.inl rfl)).2.2.1.symm,(legProfile y₁ (.inr rfl)).2.2.1.symm,
        (legProfile y₀ (.inl rfl)).2.2.2.symm,(legProfile y₁ (.inr rfl)).2.2.2.symm,yy])
      (by simp [nz,mv.across,(legs y₀ (.inl rfl)).1,(legs y₁ (.inr rfl)).1])
    simp [G.cubic] at over
  obtain ⟨l,h,lh,zl,zh⟩ := two_neighbors (List.mem_toFinset.mp a.property) zIn
  have black (v : Fin n) (touch : Touch a.val z v) : P.part v = false := by
    have adj := touch_adj (List.mem_toFinset.mp a.property) touch
    simpa [zWhite] using (P.cross _ _ adj)
  have notB (v : Fin n) (touch : Touch a.val z v) : v ≠ b := fun eq =>
    bz (G.symmetric _ _ (eq ▸ touch_adj (List.mem_toFinset.mp a.property) touch))
  have off (v : Fin n) (touch : Touch a.val z v) : ¬Strict S (!s r) v := by
    intro hs
    obtain ⟨c,e,ce,zc,vc,ze,ve⟩ := edge_faces (touch_adj (List.mem_toFinset.mp a.property) touch)
    obtain ⟨q,qa,zq,vq⟩ : ∃ q : Face G, q ≠ a ∧ z ∈ q.val ∧ v ∈ q.val := by
      by_cases ca : c = a
      · exact ⟨e,fun ea => ce (ca.trans ea.symm),ze,ve⟩
      · exact ⟨c,ca,zc,vc⟩
    have contradiction := (zRoot q zq).symm.trans (by simpa [S,qa] using hs q vq)
    cases rs : s r <;> simp [rs] at contradiction
  have zOff : ¬Strict S (!s r) z := by
    intro hs
    obtain ⟨c,e,ce,zc,_,ze,_⟩ := edge_faces (touch_adj (List.mem_toFinset.mp a.property) zl)
    have same (q : Face G) (qa : q ≠ a) (zq : z ∈ q.val) : s r = !s r :=
      (zRoot q zq).symm.trans (by simpa [S,qa] using hs q zq)
    have odd := if ca : c = a then same e (fun ea => ce (ca.trans ea.symm)) ze else same c ca zc
    cases rs : s r <;> simp [rs] at odd
  have notOldB : ¬Strict s (!s r) b := by
    intro hs
    have contradiction := aRoot.symm.trans (hs a mv.start.onFace)
    cases rs : s r <;> simp [rs] at contradiction
  have len (col : Bool) : (a.val.filter (fun v => P.part v == col)).length ≤ 3 := by
    have total := (List.filter_append_perm P.part a.val).length_eq
    have swaps := Fold.face_whites P a
    have aLen : a.val.length ≤ 6 := by
      rcases (G.facial _ (List.mem_toFinset.mp a.property)).2 with h|h <;> omega
    simp only [List.length_append] at total
    cases col
    · have fn : (fun v => P.part v == false) = (fun v => !P.part v) := by
        funext v
        cases h : P.part v <;> rfl
      rw [fn]
      omega
    · have fn : (fun v => P.part v == true) = P.part := by
        funext v
        cases h : P.part v <;> rfl
      rw [fn]
      omega
  have blackOnly (v : Fin n) (va : v ∈ a.val) (vb : P.part v = false)
      (vf : Strict S (!s r) v) : v = b := by
    by_cases beq : v = b
    · exact beq
    have vl : v ≠ l := fun eq => off l zl (eq ▸ vf)
    have vh : v ≠ h := fun eq => off h zh (eq ▸ vf)
    have over := packing_length [v,b,l,h] (a.val.filter (fun x => P.part x == false))
      (by simp [beq,vl,vh,(notB l zl).symm,(notB h zh).symm,lh])
      (by simp [va,vb,mv.start.onFace,mv.start.black,(touch_ends zl).2,(touch_ends zh).2,
        black l zl,black h zh])
    have cap := len false
    simp only [List.length_cons,List.length_nil] at over
    omega
  have whiteOnly (v : Fin n) (va : v ∈ a.val) (vw : P.part v = true)
      (vf : Strict S (!s r) v) : v = y₀ ∨ v = y₁ := by
    apply Classical.byContradiction
    intro ne
    have vz : v ≠ z := fun eq => zOff (eq ▸ vf)
    obtain ⟨y₀a,y₀white,y₀z,_⟩ := legProfile y₀ (.inl rfl)
    obtain ⟨y₁a,y₁white,y₁z,_⟩ := legProfile y₁ (.inr rfl)
    have over := packing_length [v,z,y₀,y₁] (a.val.filter (fun x => P.part x == true))
      (by simp [vz,(not_or.mp ne).1,(not_or.mp ne).2,y₀z.symm,y₁z.symm,yy])
      (by simp [va,vw,zIn,zWhite,y₀a,y₀white,y₁a,y₁white])
    have cap := len true
    simp only [List.length_cons,List.length_nil] at over
    omega
  have mem (v : Fin n) (col : Bool) :
      v ∈ regularGateAdded P r s a col ↔
        v ∈ a.val ∧ P.part v = col ∧ ¬Strict s (!s r) v ∧ Strict S (!s r) v := by
    simp [regularGateAdded,S]
  refine ⟨?_,?_⟩
  · ext v
    rw [mem,Finset.mem_singleton]
    exact ⟨fun h => blackOnly v h.1 h.2.1 h.2.2.2,
      fun eq => eq.symm ▸ ⟨mv.start.onFace,mv.start.black,notOldB,bFar⟩⟩
  · intro v hv
    obtain ⟨va,white,_,far⟩ := (mem v true).mp hv
    simpa using whiteOnly v va white far

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_regular_black_gate_root_rim
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_regular_black_gate_rollback
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_regular_black_gate_charge
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_regular_gate_added_vertices
