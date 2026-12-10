import HeZhangSphere.Takeover330MixedFirstPerimeter

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
open private b_peak_unique from HeZhangSphere.Branch330MixedPeak

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The fractional maximum can be reached from its original terminal
without descending below the terminal corner's height. -/
theorem mixed_fractional_terminal_path
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {u : Face G} {w : Fin n}
    (terminal : Third P r u w ∨ ∃ b t, TwoThirds P r u b w t) :
    ∃ v : Fin n, CenterPeak P r v ∧
      Via (fun s => s = corner u ∨ height P r (corner u) < height P r s) (corner u) (center v) := by
  classical
  let U (s : Site G) := s = corner u ∨ height P r (corner u) < height P r s
  have transfer {D : Site G → Prop} {a b : Site G} (map : ∀ z, D z → U z)
      (path : Via D a b) : Via U a b :=
    ⟨map a path.1,path.2.mono (fun i j ⟨step,hi,hj⟩ => ⟨step,map i hi,map j hj⟩)⟩
  rcases terminal with th|⟨b,t,th⟩
  · obtain ⟨i,j,ij,ti,tj⟩ := two_neighbors (List.mem_toFinset.mp u.property) th.incident
    have finish {a v : Fin n} (ta : Touch u.val w a)
        (vp : Via (fun s => height P r (center w) < height P r s) (center a) (center v)) :
        Via U (corner u) (center v) := by
      have first := (third_side_high P r th ta).1
      have path := transfer (D := fun s => height P r (center w) < height P r s)
        (fun s h => Or.inr (by omega)) vp
      exact ⟨Or.inl rfl, (Relation.ReflTransGen.single
        ⟨Spoke.out (touch_ends ta).2,Or.inl rfl,path.1⟩).trans path.2⟩
    rcases follow_side P r th ti with ⟨v,vp,path⟩|⟨g,p,ig,wg,rise,arm⟩
    · exact ⟨v,vp,finish ti path⟩
    rcases follow_side P r th tj with ⟨v,vp,path⟩|⟨g',p',jg',wg',rise',arm'⟩
    · exact ⟨v,vp,finish tj path⟩
    let c := classColor (G := G) A B
    have proper := classColor_proper part ac bc cc
    obtain ⟨_,_,_,_,wedge,_⟩ := third_terminal P r th
    have uCol : c u = 0 := (wedge_color P r c proper wedge).trans (by simp [c,classColor,ra])
    have toB {a : Fin n} {g p : Face G} (ta : Touch u.val w a)
        (ag : a ∈ g.val) (wg : w ∉ g.val)
        (rise : height P r (corner g) = height P r (corner u)+6)
        (arm : Strand P r g (corner p)) :
        p.val ∈ B ∧ arity P r p = 0 ∧
          Via (fun s => height P r (center w) < height P r s) (center a) (corner p) := by
      have notA : c g ≠ 0 := fun zero =>
        wg ((around_distinct G c proper ag (touch_ends ta).2 (zero.trans uCol.symm)).symm ▸ th.incident)
      obtain ⟨same,p0⟩ := arm.endpoint P r c proper
      have pNoA : p.val ∉ A := fun pA => notA (same.symm.trans (by simp [c,classColor,pA]))
      have pNoC : p.val ∉ C := by
        intro pC
        have count := (exact_profile P r part ac bc cc qa qb qc ra sq).1
        have pZero : valence P r p.val = 0 := by simpa [valence,List.mem_toFinset.mp p.property] using p0
        exact List.count_eq_zero.mp count (List.mem_map.mpr ⟨p.val,pC,pZero⟩)
      have pB : p.val ∈ B := by
        simpa [List.mem_append,pNoA,pNoC] using part.mem_iff.mpr (List.mem_toFinset.mp p.property)
      obtain ⟨hw,ha⟩ := third_side_high P r th ta
      have gh : height P r (center w) < height P r (corner g) := by omega
      have ah : height P r (center w) < height P r (center a) := by omega
      exact ⟨pB,p0,ah,(Relation.ReflTransGen.single ⟨Spoke.back ag,ah,gh⟩).trans
        (strand_above P r arm gh).2⟩
    obtain ⟨pB,p0,ip⟩ := toB ti ig wg rise arm
    obtain ⟨pB',p0',jp⟩ := toB tj jg' wg' rise' arm'
    have same := b_peak_unique P r part ac bc cc qa qb qc ra sq pB pB' p0 p0'
    subst p'
    exact (third_split P r th ti tj ij ⟨ip.1,ip.2.trans (via_symm jp).2⟩).elim
  · obtain ⟨g,v,_,bg,wg,arm,peak⟩ := two_thirds_fractional_end P r part ac bc cc qa qb qc ra sq th
    have rise := th.fan.2.2 g bg (fun e => th.outside (e ▸ wg))
    have bh : U (center b) := Or.inr (fan_black_high P r th.fan b th.fan.2.1 th.fan.1)
    have gh : height P r (corner u) < height P r (corner g) := by omega
    have step : Relation.ReflTransGen (fun a z => Spoke a z ∧ U a ∧ U z)
        (corner u) (corner g) :=
      (Relation.ReflTransGen.single ⟨Spoke.out th.fan.2.1,Or.inl rfl,bh⟩).tail
        ⟨Spoke.back bg,bh,Or.inr gh⟩
    exact ⟨v,peak,Or.inl rfl,step.trans (transfer (D := fun s => height P r (corner u) < height P r s)
      (fun _ h => Or.inr h)
      (strand_above P r arm gh)).2⟩

/-- A path from the fractional peak back to its terminal can avoid
the first gate even when the two bands are consecutive. At every
approach to a lowered tip the path would already be on its other shore. -/
theorem mixed_first_gate_follow_terminal
    {s t u : Face G} {b y v : Fin n} {m k : ℕ}
    {f h : Fin n → ℚ} {d : Face G → Bool}
    (ray : Branch411.Repaired P r m u f) (arm : InwardBands P r h)
    (mv : Inward P r s t b y) (bk : level P r b = k+1)
    (values : ∀ v, level P r v = k+1 →
      h v = initial P r v - (if v = b then 1 else 0) - (if v = y then 1 else 0))
    (order : height P r (corner s) ≤ height P r (corner u)) (us : u ≠ s)
    (cut : MixedLevelCut (Branch222.combine (initial P r) f h) d (k : ℚ))
    (strict : Strict d (d t) y) (split : d s ≠ d t) (onS : Strict d (d s) v)
    (path : Via (fun g => g = corner u ∨ height P r (corner u) < height P r g)
      (corner u) (center v)) :
    d u = d s := by
  classical
  let H := Branch222.combine (initial P r) f h
  let U (g : Site G) := g = corner u ∨ height P r (corner u) < height P r g
  let mask (w : Fin n) := if H w = (k : ℚ) then 1 else 0
  have bd : BoundaryAt d mask 1 := fun e diff => by simp [mask,H,(cut e diff).1,(cut e diff).2]
  have sHeight : height P r (corner s) = 6*(k+1) := by
    have hb := (mv.band P r).1
    have hm := height_mod P r (corner s)
    simp [phase] at hm
    omega
  have centerHigh {w : Fin n} (high : U (center w)) : k+1 ≤ level P r w := by
    rcases high with eq|hi
    · cases eq
    · unfold level; omega
  have cornerOff {g : Face G} (high : U (corner g)) : g ≠ s := by
    intro gs
    subst g
    rcases high with eq|hi
    · cases eq
      exact us rfl
    · change height P r (corner u) < height P r (corner s) at hi
      omega
  have shared {g : Face G} (bg : b ∈ g.val) (gs : g ≠ s) : d g = d t :=
    strict g (other_corners_shared mv.across mv.start.onFace
      (((mv.tips P r s).1.mpr rfl).2) bg gs)
  have pure {w : Fin n} (high : U (center w)) (wb : w ≠ b) (wy : w ≠ y)
      {g : Face G} (wg : w ∈ g.val) : Strict d (d g) w := by
    apply strict_off_level bd _ wg
    have above := centerHigh high
    have ne : H w ≠ (k : ℚ) := by
      by_cases eq : level P r w = k+1
      · have hf : h w = initial P r w := by simpa [wb,wy] using values w eq
        rcases ray.range P r w with fixed|raised
        · simp [H,Branch222.combine,hf,fixed,Branch411.initial,eq,Nat.cast_add]
        · simp [H,Branch222.combine,hf,raised,Branch411.initial,eq,Nat.cast_add]
          linarith
      · have lo : (k : ℚ)+2 ≤ (level P r w : ℚ) := by
          exact_mod_cast (show k+2 ≤ level P r w by omega)
        rcases ray.range P r w with a|a <;> rcases arm.range P r w with q|q <;>
          unfold Branch411.initial at a <;> unfold initial at q <;>
          simp only [H,Branch222.combine,a,q,initial] <;> intro eq' <;> linarith
    simp [mask,ne]
  let same (g : Site G) := match g with
    | corner q => d q = d s
    | center w => Strict d (d s) w
  have follow {a : Site G} (reach : Relation.ReflTransGen
      (fun l j => Spoke l j ∧ U l ∧ U j) (center v) a) : same a := by
    induction reach with
    | refl => exact onS
    | tail _ step ih =>
      obtain ⟨adj,lo,hi⟩ := step
      cases adj with
      | @out g w wg =>
        change d g = d s at ih
        have wb : w ≠ b := fun e => split (ih.symm.trans (shared (e ▸ wg) (cornerOff lo)))
        have wy : w ≠ y := fun e => split (ih.symm.trans (strict g (e ▸ wg)))
        change Strict d (d s) w
        exact ih ▸ pure hi wb wy wg
      | back wg => exact ih _ wg
      | @across a w aw =>
        obtain ⟨g,l,gl,ag,wg,al,wl⟩ := edge_faces aw
        have wb : w ≠ b := by
          intro eq
          by_cases gs : g = s
          · exact split ((ih l al).symm.trans (shared (eq ▸ wl) (fun ls => gl (gs.trans ls.symm))))
          · exact split ((ih g ag).symm.trans (shared (eq ▸ wg) gs))
        have wy : w ≠ y := fun e => split ((ih g ag).symm.trans (strict g (e ▸ wg)))
        have dg := ih g ag
        change Strict d (d s) w
        exact dg ▸ pure hi wb wy wg
  exact follow (via_symm path).2

/-- A crossing first gate below the fractional terminal leaves the
lowered white on the root shore. Its exceptional arrival has a strict
compensating black raised by the source ray. -/
theorem mixed_first_gate_has_raised_black
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4)
    {s t u extra : Face G} {b y w x : Fin n} {f h z F : Fin n → ℚ}
    (rep : MixedRepairs P r s u f h z)
    (saddle : 2 ≤ arity P r s) (frac : Critical P r (center w))
    (terminal : Third P r u w ∨ ∃ v d, TwoThirds P r u v w d)
    (uRegular : arity P r u ≤ 1)
    (extraDifferent : classColor A B extra ≠ classColor A B r)
    (anchor : level P r x = height P r (corner u)/6) (xu : x ∈ u.val) (xs : x ∉ s.val)
    (join : F = anchorPotential P (Branch222.combine (initial P r) f
      (Branch222.combine (initial P r) h z)) x)
    (full : ∀ e, atVertex x e → load P F e = 1)
    (occ : ∀ q, occupancyQ P F q = 1 + (if q = extra then 1 else 0))
    (mv : Inward P r s t b y) {k : ℕ} (pos : 0 < k) (below : k < level P r x)
    (bk : level P r b = k+1)
    (values : ∀ v, level P r v = k+1 →
      h v = initial P r v - (if v = b then 1 else 0) - (if v = y then 1 else 0))
    {d : Face G → Bool} (cut : MixedLevelCut F d (k : ℚ))
    (strict : Strict d (d t) y) (split : d s ≠ d t)
    (yes : ∃ g, d g = true) (no : ∃ g, d g = false)
    (zero : charge P d (!d r) = 0) :
    d s = !d r ∧ d t = d r ∧
      ∃ (q : Face G) (v : Fin n), height P r (corner q) = 6*k ∧
        d q = !d r ∧ Fan P r q v ∧ Strict d (!d r) v ∧
        f v = initial P r v+1 ∧
        (∃ p : Fin n → ℕ, (∀ y, (p y : ℚ) = Branch222.combine (initial P r) f h y) ∧
          boundaryLength (G := G) (highPart p d (!d r) k) = 6) ∧
        charge P (Branch411.restoreRoot r d q) (!Branch411.restoreRoot r d q r) = -1 ∧
        Disk.AdjacentSquares G := by
  classical
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v) := by
    rintro ⟨R,len,left,right⟩
    exact no_three_seam part ac bc cc qa qb qc R len ⟨left,right⟩
  have occupied (g : Face G) : 0 < occupancyQ P F g := by rw [occ]; split_ifs <;> norm_num
  obtain ⟨q,qh,qFar⟩ := mixed_first_gate_requires_low_corner P r rep c proper sq saddle
    frac uRegular noThree anchor xu xs join full occupied mv pos below bk values cut strict split yes no zero
  obtain ⟨m,ray⟩ := rep.source
  have proj : MixedLevelCut (Branch222.combine (initial P r) f h) d (k : ℚ) :=
    (rep.boundary_reductions (join ▸ full) (join ▸ cut)).1
      (by rw [←anchor]; exact_mod_cast below)
  have before := bk.symm.trans (mv.band P r).1
  obtain ⟨_,qu,_⟩ := mixed_first_gate_rollback_low_face P r ray rep.aBands pos before rep.aLow proj qh qFar
  obtain ⟨v,peak,path⟩ := mixed_fractional_terminal_path P r part ac bc cc qa qb qc ra sq terminal
  have onS := mixed_integer_previous_band_fractional_peak P r part ac bc cc qa qb qc ra sq
    rep saddle frac extraDifferent xu join occ mv bk values proj v peak
  have order : height P r (corner s) ≤ height P r (corner u) := by
    have hs := height_mod P r (corner s)
    have hu := height_mod P r (corner u)
    simp [phase] at hs hu
    omega
  have us : u ≠ s := fun e => by rw [e] at uRegular; omega
  have su := (mixed_first_gate_follow_terminal P r ray rep.aBands mv bk values order us
    proj strict split onS path).symm
  have sr : d s = !d r := by
    rw [su,←qu]
    cases hr : d r <;> cases hq : d q <;> simp_all
  have tr : d t = d r := by
    cases hr : d r <;> cases ht : d t <;> simp [sr,hr,ht] at split ⊢
  refine ⟨sr,tr,?_⟩
  exact (mixed_first_gate_perimeter P r rep c proper sq saddle frac uRegular noThree
    anchor xu xs join full occupied mv pos below bk values cut strict split yes no zero).resolve_left
      (fun eq => by rw [tr] at eq; cases hr : d r <;> simp [hr] at eq)

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_fractional_terminal_path
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_first_gate_follow_terminal
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_first_gate_has_raised_black
