import HeZhangSphere.Takeover222CompleteLateThirdNext

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private high_join from HeZhangSphere.Takeover222CompleteHighProvenance
open private high_peak_partition from HeZhangSphere.Takeover222CompleteHighShore
open private RelayBond.bounded_or_crosses_next from HeZhangSphere.Takeover222CompleteUpperEntry
open private strict_above_bounded from HeZhangSphere.Takeover222CompleteUpperBounded
open private spoke_shore_constant from HeZhangSphere.Branch222RelayLowerShore
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers
open private flat_white_is_peak from HeZhangSphere.Takeover222CompleteUpperShore

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- A matched omission must have at least two strict white vertices
on the nonroot shore: one matched pair cannot supply every color. -/
theorem RelayBond.not_unique_strict_white
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {floor : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor)
    (unit : ∀ g, occupancyQ P F g = 1) {z : Fin n}
    (only : ∀ x, P.part x = true → Strict bond.shore (!bond.shore r) x → x = z) : False := by
  classical
  let s := bond.shore
  let c := classColor (G := G) A B
  let m := bond.matching.mate
  have proper := classColor_proper part ac bc cc
  have inside {q : Face G} (qn : s q = !s r) : ∃ x ∈ q.val, Strict s (!s r) x := by
    obtain ⟨x,xq,pure,_⟩ := occupied_strict P bond.flat q (by rw [unit]; norm_num)
    exact ⟨x,xq,qn ▸ pure⟩
  have purePair (x : Fin n) (pure : Strict s (!s r) x) : x = z ∨ x = m z := by
    cases white : P.part x
    · have col : P.part (m x) = true := by simp [m,P.cross _ _ (bond.matching.adjacent x),white]
      have eq := only (m x) col (bond.paired _ x pure)
      exact .inr (by rw [←eq]; exact (bond.matching.invol x).symm)
    · exact .inl (only x white pure)
  obtain ⟨q,_,_,zq,mq,_,_⟩ := edge_faces (bond.matching.adjacent z)
  have less (X : List (List (Fin n))) (i : ZMod 3) (qColor : c q = i)
      (iffColor : ∀ h : Face G, c h = i ↔ h.val ∈ X) :
      shoreCount s (!s r) X ≤ 1 := by
    unfold shoreCount
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have locate {d : Face G}
        (h : d ∈ Finset.univ.filter (fun f : Face G => f.val ∈ X ∧ s f = !s r)) : d = q := by
      have ⟨dOn,dn⟩ := (Finset.mem_filter.mp h).2
      obtain ⟨y,yd,pure⟩ := inside dn
      have color := ((iffColor d).mpr dOn).trans qColor.symm
      rcases purePair y pure with rfl|rfl
      · exact around_distinct G c proper yd zq color
      · exact around_distinct G c proper yd mq color
    exact (locate ha).trans (locate hb).symm
  obtain ⟨a,b,d⟩ := bond.covered (!s r)
  change 2 ≤ shoreCount s (!s r) A at a
  change shoreCount s (!s r) A = shoreCount s (!s r) B at b
  change shoreCount s (!s r) A = shoreCount s (!s r) C at d
  have color : c q = 0 ∨ c q = 1 ∨ c q = 2 := (by decide : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2) _
  rcases color with c0|c1|c2
  · have bound := less A 0 c0 (fun _ => main_class_A_iff)
    omega
  · have bound := less B 1 c1 (fun _ => main_class_B_iff part)
    omega
  · have bound := less C 2 c2 (fun _ => main_class_C_iff part)
    omega

/-- The short late-saddle window is bounded, and its outer integer
peak belongs to the nonroot shore. -/
theorem GuardedRelayResidual.short_late_outer_nonroot
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (short : ShortArm P r v w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (source : RelayNight222Sources P r u v cut)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (record : ∀ e ∈ cut.bt, RelayNight222MiddleTrace P r u v w p t outerP outerT innerU innerV e)
    (startT : RelayNight222OuterStart P r v w t outerT)
    (early : level P r u < cut.bond.firstLayer) (late : cut.bond.firstLayer = level P r v)
    {H : ℕ} (past : height P r (center u) ≤ H) (near : H < 6*cut.bond.firstLayer)
    (mother : ∃ z, (z = corner t ∨ z = center w) ∧ ∀ q, cut.bond.shore q = !cut.bond.shore r →
      Via (fun z => H < height P r z) (corner q) z) :
    cut.bond.shore t = !cut.bond.shore r ∧
      ∀ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
        level P r (src G e) ≤ cut.bond.firstLayer ∧ level P r (dst G e) ≤ cut.bond.firstLayer := by
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let K := 6*k+4
  let D (a : Site G) := H < height P r a
  let E (a : Site G) := K < height P r a
  have bounded := (RelayBond.bounded_or_crosses_next P r cut.bond).resolve_right (by
    rintro ⟨e,cross,old,band⟩
    exact cut.no_short_late_successor_crossing P r part ac bc cc qa qb qc ra sq none
      uv pb tc first second short source record startT early late past near mother cross old band)
  refine ⟨?_,bounded⟩
  by_contra opposite
  have tRoot : s t = s r := (by decide : ∀ a b : Bool, a ≠ !b → a = b) _ _ opposite
  have vw := (short_arm_floor P r short).1
  obtain ⟨a,third,touch⟩ := short
  have white : P.part w = true := by
    have adj := touch_adj (List.mem_toFinset.mp a.property) touch
    simp [P.cross _ _ adj,third.black]
  have wLow : height P r (center w) = K := by
    have mod := height_mod P r (center w)
    simp [phase,white] at mod
    dsimp [K]
    unfold level at vw late
    omega
  have uLow : height P r (center u) ≤ K := by dsimp [K]; omega
  have vLow : height P r (center v) ≤ K := by
    have mod := height_mod P r (center v)
    simp [phase,third.black] at mod
    dsimp [K]
    unfold level at late
    omega
  have weak {a b : Site G} (route : Via E a b) : Via D a b :=
    ⟨(show H ≤ K by dsimp [K]; omega).trans_lt route.1, route.2.mono (fun _ _ step =>
      ⟨step.1,(show H ≤ K by dsimp [K]; omega).trans_lt step.2.1,
        (show H ≤ K by dsimp [K]; omega).trans_lt step.2.2⟩)⟩
  obtain ⟨cover,_,_,_⟩ := high_peak_partition P r part ac bc cc qa qb qc ra sq none pb tc first second uv uLow vLow
  obtain ⟨off,_⟩ := cut.late_mother_no_early_source P r part ac bc cc qa qb qc ra sq none
    uv pb tc first second early late.le past near mother
  have highRoot {g : Face G} (gHigh : 6*k < height P r (corner g)) (gn : s g = !s r) : False := by
    have mod := height_mod P r (corner g)
    simp [phase] at mod
    have eHigh : E (corner g) := by dsimp [E,K]; omega
    rcases cover _ eHigh with atP|atT|atW
    · exact off g gn (weak atP)
    · have same := spoke_shore_constant (D := E) (fun x xh _ xg => strict_above_bounded P r bounded ?_ xg) atT
      · exact (by decide : ∀ b : Bool, b ≠ !b) _ (tRoot.symm.trans (same.symm.trans gn))
      · have residue := height_mod P r (center x)
        dsimp [E,K] at xh
        unfold level
        cases col : P.part x <;> simp [phase,col] at residue <;> omega
    · have high := (via_symm atW).1
      change K < height P r (center w) at high
      omega
  have unique := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2
  apply RelayBond.not_unique_strict_white P r part ac bc cc cut.bond cut.unit (z := w)
  intro x xWhite pure
  have xLe := cut.late_floor_no_low_strict P r sq first source early late pure
  obtain ⟨L⟩ := link_exists (G := G) x
  have h := lower_relay_corner_height_ge_layer P r (rfl : level P r x = level P r x) (L.incident 0)
  have xLayer : level P r x = k := by
    have low := Nat.le_of_not_gt (fun gt => highRoot gt (pure _ (L.incident 0)))
    omega
  exact unique _ (flat_white_is_peak P r xWhite xLayer (fun g xg =>
    Nat.le_of_not_gt (fun gt => highRoot gt (pure g xg))))

#print axioms RelayBond.not_unique_strict_white
#print axioms GuardedRelayResidual.short_late_outer_nonroot

end HeZhang.FacialMap.Sphere.Branch222
