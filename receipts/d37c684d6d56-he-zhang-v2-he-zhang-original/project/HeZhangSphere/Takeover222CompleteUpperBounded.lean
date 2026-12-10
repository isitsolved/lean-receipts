import HeZhangSphere.Takeover222CompleteUpperCrossings
import HeZhangSphere.Takeover222CompleteUpperShore

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Seam Branch600 Branch330
open private high_peak_partition from HeZhangSphere.Takeover222CompleteHighShore
open private high_join from HeZhangSphere.Takeover222CompleteHighProvenance
open private mixed_peak_profile from HeZhangSphere.Branch222FractionalCutLayers

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem two_face_vertices (g : Face G) : ∃ a b, a ∈ g.val ∧ b ∈ g.val ∧ a ≠ b := by
  obtain ⟨nd,sz⟩ := G.facial _ (List.mem_toFinset.mp g.property)
  cases eq : g.val with
  | nil => simp [eq] at sz
  | cons a xs =>
    cases xs with
    | nil => simp [eq] at sz
    | cons b ys =>
      rw [eq,List.nodup_cons] at nd
      exact ⟨a,b,by simp [eq],by simp [eq],fun e => nd.1 (by simp [e])⟩

open Classical in
private theorem no_bounded_large_high
    {A B C : List (List (Fin n))} {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {floor : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor)
    (inside : largeShore (fun x => decide
      (bond.firstLayer < level P r x ∧ Strict bond.shore (!bond.shore r) x)))
    (width : boundaryLength (G := G) (fun x => decide
      (bond.firstLayer < level P r x ∧ Strict bond.shore (!bond.shore r) x)) ≤ 3)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x)) : False := by
  classical
  let R (x : Fin n) := decide (bond.firstLayer < level P r x ∧ Strict bond.shore (!bond.shore r) x)
  have no {x : Fin n} (xr : x ∈ r.val) : R x = false := by
    apply decide_eq_false
    intro h
    have eq := h.2 r xr
    cases sr : bond.shore r <;> simp [sr] at eq
  obtain ⟨a,b,ra,rb,ab⟩ := inside
  obtain ⟨x,y,xr,yr,xy⟩ := two_face_vertices r
  have lo := at_least_three_crossings (G := G) R ⟨a,ra⟩ ⟨x,no xr⟩
  change 3 ≤ boundaryLength (G := G) R at lo
  have hi : boundaryLength (G := G) R ≤ 3 := width
  exact noThree ⟨R,by omega,⟨a,b,ra,rb,ab⟩,⟨x,y,by simp [no xr],by simp [no yr],xy⟩⟩

private theorem strict_above_bounded {s : Face G → Bool} {k : ℕ}
    (bounded : ∀ e : Edge G, s (left G e) ≠ s (right G e) →
      level P r (src G e) ≤ k ∧ level P r (dst G e) ≤ k)
    {x : Fin n} (hi : k < level P r x) {g : Face G} (xg : x ∈ g.val) :
    Strict s (s g) x := by
  let mask (v : Fin n) := if level P r v ≤ k then 0 else 1
  have bd : BoundaryAt s mask 0 := fun e cross => ⟨if_pos (bounded e cross).1,if_pos (bounded e cross).2⟩
  exact strict_off_level bd (by simp [mask,not_le_of_gt hi]) xg

open Classical in
private theorem no_deep_integer_bounded_bond
    {A B C : List (List (Fin n))} {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {floor : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor) {p : Face G}
    (bounded : ∀ e : Edge G, bond.shore (left G e) ≠ bond.shore (right G e) →
      level P r (src G e) ≤ bond.firstLayer ∧ level P r (dst G e) ≤ bond.firstLayer)
    (high : 6*(bond.firstLayer+2) ≤ height P r (corner p))
    (side : bond.shore p = !bond.shore r)
    (width : boundaryLength (G := G) (fun x => decide
      (bond.firstLayer < level P r x ∧ Strict bond.shore (!bond.shore r) x)) ≤ 3)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x)) : False := by
  apply no_bounded_large_high P r bond _ width noThree
  have yes {x : Fin n} (xp : x ∈ p.val) :
      decide (bond.firstLayer < level P r x ∧ Strict bond.shore (!bond.shore r) x) = true := by
    have rad := height_of_radius P r xp
    have lev : bond.firstLayer < level P r x := by
      unfold level
      cases col : P.part x <;> simp [phase,col] at rad <;> omega
    exact decide_eq_true ⟨lev,side ▸ strict_above_bounded P r bounded lev xp⟩
  obtain ⟨a,b,ap,bp,ab⟩ := two_face_vertices p
  exact ⟨a,b,yes ap,yes bp,ab⟩

open Classical in
/-- In either separated integer-peak component, a bounded omission
is impossible at least two integer bands below the peak. -/
theorem GuardedRelayResidual.no_deep_bounded_outer_band
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t m : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (uv : u ≠ v)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (trace : ∀ e ∈ cut.bt, MiddleWithdrawalTrace P r u v w p t outerP outerT innerU innerV e)
    (pastU : height P r (center u) ≤ 6*cut.bond.firstLayer-3)
    (pastV : height P r (center v) ≤ 6*cut.bond.firstLayer-3)
    (above : max (level P r u) (level P r v) < cut.bond.firstLayer)
    (peak : m = p ∨ m = t) (deep : 6*(cut.bond.firstLayer+2) ≤ height P r (corner m))
    (component : ∀ g, cut.bond.shore g = !cut.bond.shore r →
      Via (fun z => 6*cut.bond.firstLayer-3 < height P r z) (corner g) (corner m))
    (bounded : ∀ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
      level P r (src G e) ≤ cut.bond.firstLayer ∧ level P r (dst G e) ≤ cut.bond.firstLayer)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x)) : False := by
  classical
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let H := 6*k-3
  let D (z : Site G) := H < height P r z
  let high (z : Site G) := 6*k+4 < height P r z
  have near : H+2 < 6*k := by dsimp [H]; omega
  obtain ⟨_,pt,pw,tw⟩ := high_peak_partition P r part ac bc cc qa qb qc ra sq none
    pb tc first second uv pastU pastV
  have noShared : ¬Via D (corner m) (center w) := by
    rcases peak with rfl|rfl
    · exact pw
    · exact tw
  have forbidShared (share : ∀ g, s g = !s r → Via D (corner g) (center w)) : k < level P r w := by
    obtain ⟨g,gn⟩ : ∃ g, s g = !s r := by
      cases root : s r
      · simpa [root,s] using cut.bond.nonempty
      · simpa [root,s] using cut.bond.proper
    exact (noShared (high_join (via_symm (component g gn)) (share g gn))).elim
  have count := cut.upper_at_most_two_crossings P r part ac bc cc qa qb qc ra sq none pb tc first second uv
    trace pastU pastV near forbidShared
  have highU : height P r (center u) ≤ 6*k+4 := by omega
  have highV : height P r (center v) ≤ 6*k+4 := by omega
  obtain ⟨cover,_,_,_⟩ := high_peak_partition P r part ac bc cc qa qb qc ra sq none
    pb tc first second uv highU highV
  have lower {x y : Site G} (v : Via high x y) : Via D x y := by
    have weaken {z : Site G} (h : high z) : D z := by dsimp [high,D,H] at *; omega
    exact ⟨weaken v.1,v.2.mono (fun _ _ step => ⟨step.1,weaken step.2.1,weaken step.2.2⟩)⟩
  have rises (q : Face G) (hq : 6*k < height P r (corner q)) (route : Via D (corner q) (corner m)) :
      Via high (corner q) (corner m) := by
    have mod := height_mod P r (corner q)
    simp [phase] at mod
    have next : high (corner q) := by dsimp [high]; omega
    rcases cover _ next with a|b|wPath
    · rcases peak with rfl|rfl
      · exact a
      · exact (pt (high_join (via_symm (lower a)) route)).elim
    · rcases peak with rfl|rfl
      · exact (pt (high_join (via_symm route) (lower b))).elim
      · exact b
    · exact (noShared (high_join (via_symm route) (lower wPath))).elim
  have fullEarK : fullEars P r k = ∅ := by
    have none' := no_full_ear_after_both_mixed_saddles P r sq uv first second
      (k := k-1) (by omega)
    rwa [show k-1+1 = k by omega] at none'
  have fullEarNext := no_full_ear_after_both_mixed_saddles P r sq uv first second above.le
  have unique := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2
  obtain ⟨side,whiteHigh⟩ := cut.bond.bounded_integer_peak_white_supply P r cut.unit fullEarK near bounded
    component (fun path => noShared (via_symm path)) unique (by omega) rises
  have width := upper_relay_bounded_width P r bounded
    (fun _ pure => cut.bond.nonroot_strict_level_of_no_ear P r fullEarK pure)
    whiteHigh fullEarNext cut.bond.matching (cut.bond.paired _) count
  exact no_deep_integer_bounded_bond P r cut.bond bounded deep side width noThree

open Classical in
/-- A bounded omission in the common peak component cannot leave both
that peak and a neighbor strictly above its first crossed old layer. -/
theorem GuardedRelayResidual.no_bounded_shared_band_with_neighbor
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (uv : u ≠ v)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    {outerP outerT innerU innerV : ℕ → Option (Edge G)}
    (trace : ∀ e ∈ cut.bt, MiddleWithdrawalTrace P r u v w p t outerP outerT innerU innerV e)
    (pastU : height P r (center u) ≤ 6*cut.bond.firstLayer-3)
    (pastV : height P r (center v) ≤ 6*cut.bond.firstLayer-3)
    (above : max (level P r u) (level P r v) < cut.bond.firstLayer)
    (later : cut.bond.firstLayer < level P r w)
    (neighbor : ∃ x ∈ G.neighbors w, cut.bond.firstLayer < level P r x)
    (component : ∀ g, cut.bond.shore g = !cut.bond.shore r →
      Via (fun z => 6*cut.bond.firstLayer-3 < height P r z) (corner g) (center w))
    (bounded : ∀ e : Edge G, cut.bond.shore (left G e) ≠ cut.bond.shore (right G e) →
      level P r (src G e) ≤ cut.bond.firstLayer ∧ level P r (dst G e) ≤ cut.bond.firstLayer)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun x => !R x)) : False := by
  classical
  let k := cut.bond.firstLayer
  let s := cut.bond.shore
  let H := 6*k-3
  let D (z : Site G) := H < height P r z
  let high (z : Site G) := 6*k+4 < height P r z
  have near : H+2 < 6*k := by dsimp [H]; omega
  obtain ⟨_,_,pw,tw⟩ := high_peak_partition P r part ac bc cc qa qb qc ra sq none
    pb tc first second uv pastU pastV
  have count := cut.upper_at_most_two_crossings P r part ac bc cc qa qb qc ra sq none pb tc first second uv
    trace pastU pastV near (fun _ => later)
  have highU : height P r (center u) ≤ 6*k+4 := by omega
  have highV : height P r (center v) ≤ 6*k+4 := by omega
  obtain ⟨cover,_,_,_⟩ := high_peak_partition P r part ac bc cc qa qb qc ra sq none
    pb tc first second uv highU highV
  have lower {x y : Site G} (v : Via high x y) : Via D x y := by
    have weaken {z : Site G} (h : high z) : D z := by dsimp [high,D,H] at *; omega
    exact ⟨weaken v.1,v.2.mono (fun _ _ step => ⟨step.1,weaken step.2.1,weaken step.2.2⟩)⟩
  have rises (q : Face G) (hq : 6*k < height P r (corner q)) (route : Via D (corner q) (center w)) :
      Via high (corner q) (center w) := by
    have mod := height_mod P r (corner q)
    simp [phase] at mod
    have next : high (corner q) := by dsimp [high]; omega
    rcases cover _ next with a|b|wPath
    · exact (pw (high_join (via_symm (lower a)) route)).elim
    · exact (tw (high_join (via_symm (lower b)) route)).elim
    · exact wPath
  have fullEarK : fullEars P r k = ∅ := by
    have none' := no_full_ear_after_both_mixed_saddles P r sq uv first second
      (k := k-1) (by omega)
    rwa [show k-1+1 = k by omega] at none'
  have fullEarNext := no_full_ear_after_both_mixed_saddles P r sq uv first second above.le
  have unique := (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).2
  obtain ⟨L⟩ := link_exists (G := G) w
  let a := L.face 0
  have wa : w ∈ a.val := L.incident 0
  have aHigh : high (corner a) := by
    have c := lower_relay_corner_height_ge_layer P r (rfl : level P r w = level P r w) wa
    dsimp [high]
    omega
  have wHigh : high (center w) := aHigh.trans (first.fractional.1 a wa)
  have anchor : Via high (corner a) (center w) := ⟨aHigh,.single ⟨Spoke.out wa,aHigh,wHigh⟩⟩
  obtain ⟨aSide,whiteHigh⟩ := cut.bond.bounded_component_white_supply P r cut.unit fullEarK near bounded
    component (fun x _ lev peak _ => by have eq := unique x peak; rw [eq] at lev; omega) anchor rises
  have width := upper_relay_bounded_width P r bounded
    (fun _ pure => cut.bond.nonroot_strict_level_of_no_ear P r fullEarK pure)
    whiteHigh fullEarNext cut.bond.matching (cut.bond.paired _) count
  apply no_bounded_large_high P r cut.bond _ width noThree
  have pw' : Strict s (!s r) w := aSide ▸ strict_above_bounded P r bounded later wa
  obtain ⟨x,adj,xl⟩ := neighbor
  obtain ⟨q,_,_,wq,xq,_,_⟩ := edge_faces adj
  have px : Strict s (!s r) x := pw' q wq ▸ strict_above_bounded P r bounded xl xq
  exact ⟨w,x,decide_eq_true ⟨later,pw'⟩,decide_eq_true ⟨xl,px⟩,
    fun eq => (G.simple w).2 (eq.symm ▸ adj)⟩

#print axioms GuardedRelayResidual.no_deep_bounded_outer_band
#print axioms GuardedRelayResidual.no_bounded_shared_band_with_neighbor

end HeZhang.FacialMap.Sphere.Branch222
