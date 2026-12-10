import HeZhangSphere.Takeover222HalfRepairLower
import HeZhangSphere.Branch222FractionalCutLayers

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
open private Branch330.height_level_high_iff from HeZhangSphere.Branch330IntegerLowCharge
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem two_integer_saddles_exactly {q t : Face G} (sq : r.val.length = 4)
    (qt : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t) :
    saddles P r = {q,t} := by
  classical
  have sub : ({q,t} : Finset (Face G)) ⊆ saddles P r := by
    intro a mem
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl
    · exact Finset.mem_filter.mpr ⟨by simp,qs⟩
    · exact Finset.mem_filter.mpr ⟨by simp,ts⟩
  have limit := saddle_counts P r sq
  change (saddles P r).card + _ ≤ 2 at limit
  exact (Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_pair qt]; omega)).symm

/-- The square core exhausts the two surplus and two vacant corners of
the old balanced support. -/
theorem square_core_old_arity {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {q t : Face G}
    (qt : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (d : SameHeightHalfRepairCase P r q t) :
    ∀ g, g ≠ r → g ≠ d.peak → g ≠ q → g ≠ t → arity P r g = 1 := by
  classical
  have exactSet := two_integer_saddles_exactly P r sq qt qs ts
  have noOther (g : Face G) (gq : g ≠ q) (gt : g ≠ t) : arity P r g ≤ 1 := by
    by_contra! big
    have on : g ∈ saddles P r := Finset.mem_filter.mpr ⟨by simp,by omega⟩
    simp [exactSet,gq,gt] at on
  have r0 : arity P r r = 0 := by simp [arity,lows,below,root_height]
  have pr : d.peak ≠ r := by
    intro eq
    have rise := d.moveQ.rise
    rw [eq,root_height] at rise
    omega
  let count (g : Face G) : ℚ := (arity P r g : ℚ) +
    (if g = r then 1 else 0) + (if g = d.peak then 1 else 0) -
    (if g = q then 1 else 0) - (if g = t then 1 else 0)
  have small (g : Face G) : count g ≤ 1 := by
    have cap := arity_le_two P r sq g
    unfold count
    by_cases gr : g = r
    · subst g; simp only [r0,Nat.cast_zero,if_pos rfl,if_neg pr.symm]; split_ifs <;> norm_num
    by_cases gp : g = d.peak
    · subst g; simp only [d.peakArity,Nat.cast_zero,if_pos rfl,if_neg gr]; split_ifs <;> norm_num
    simp only [if_neg gr,if_neg gp,add_zero]
    by_cases gq : g = q
    · simp only [if_pos gq,if_neg (fun gt => qt (gq.symm.trans gt)),sub_zero]
      exact_mod_cast (show (arity P r g : ℤ) - 1 ≤ 1 by omega)
    by_cases gt : g = t
    · simp only [if_pos gt,if_neg gq,sub_zero]
      exact_mod_cast (show (arity P r g : ℤ) - 1 ≤ 1 by omega)
    simp only [if_neg gq,if_neg gt,sub_zero]; exact_mod_cast noOther g gq gt
  have total : (∑ g : Face G, count g) = ∑ _g : Face G, (1 : ℚ) := by
    simp_rw [count]
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    have faces : Fintype.card (Face G) = G.faces.length :=
      (Fintype.card_coe _).trans (List.toFinset_card_of_nodup (faces_nodup G))
    have budget := (integer_budget P r part ac bc cc qa qb qc ra sq qs).2
    have mass := (support_card_eq_sum P r).symm.trans (budget.trans (balanced_sizes part ac bc cc qa qb qc).2.2.symm)
    have eq : (∑ g : Face G, (arity P r g : ℚ)) = Fintype.card (Face G) := by exact_mod_cast mass.trans faces.symm
    linarith
  intro g gr gp gq gt
  have val := (Finset.sum_eq_sum_iff_of_le (fun x _ => small x)).mp total g (Finset.mem_univ _)
  simp only [count,if_neg gr,if_neg gp,if_neg gq,if_neg gt,add_zero,sub_zero] at val
  exact_mod_cast val

/-- The singleton side components of the square core exhaust the
fractional peaks. -/
theorem square_core_center_peaks {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {q t : Face G}
    (qt : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (d : SameHeightHalfRepairCase P r q t) :
    ∀ x, CenterPeak P r x → x = d.sideQ ∨ x = d.sideT := by
  classical
  have sqPeak := (simultaneous_single_side_peak P r d.heightQ d.sideQOnSaddle d.sideQ_single).1
  have stPeak := (simultaneous_single_side_peak P r d.heightT d.sideTOnSaddle d.sideT_single).1
  have distinct : d.sideQ ≠ d.sideT := by
    intro eq
    have b := (d.sideQ_single d.sideT).mpr eq.symm
    rw [d.sides_apart] at b
    contradiction
  have le := balanced_peak_inequality P r part ac bc cc qa qb qc ra sq
  rw [two_integer_saddles_exactly P r sq qt qs ts,Finset.card_pair qt] at le
  have sub : ({d.sideQ,d.sideT} : Finset (Fin n)) ⊆ fractionalPeaks P r := by
    intro x h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · exact Finset.mem_filter.mpr ⟨by simp,sqPeak⟩
    · exact Finset.mem_filter.mpr ⟨by simp,stPeak⟩
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_pair distinct]; omega)
  intro x peak
  have hit : x ∈ fractionalPeaks P r := Finset.mem_filter.mpr ⟨by simp,peak⟩
  simpa [←eq] using hit

private theorem spoke_rise_or_peak {u : Site G} {p : Face G} {H : ℕ}
    (high : H < height P r u) (notPeak : u ≠ corner p)
    (arityPositive : ∀ g : Face G, g ≠ r → g ≠ p → 0 < arity P r g)
    (notCenter : ∀ x, u = center x → ¬CenterPeak P r x) :
    ∃ z, Spoke u z ∧ height P r u < height P r z := by
  cases u with
  | center v =>
    by_contra miss
    apply notCenter v rfl
    constructor
    · intro g vg
      exact lt_of_le_of_ne (le_of_not_gt (fun gt => miss ⟨_,.back vg,gt⟩))
        (radial_ne P r vg).symm
    · intro w adj
      refine lt_of_le_of_ne (le_of_not_gt (fun gt => miss ⟨_,.across adj,gt⟩)) ?_
      have part := P.cross _ _ adj
      have hv := height_mod P r (center v)
      have hw := height_mod P r (center w)
      cases c : P.part v <;> simp [phase,c,part] at hv hw <;> omega
  | corner g =>
    have gr : g ≠ r := by rintro rfl; simp [root_height] at high
    have ar := arityPositive g gr (fun e => notPeak (congrArg corner e))
    have cap := caps P r g
    have pos : 0 < (highs P r g false).length := by unfold arity at ar; omega
    obtain ⟨v,hv⟩ := List.exists_mem_of_length_pos pos
    obtain ⟨vg,_,rise⟩ := (high_mem P r).mp hv
    exact ⟨center v,.out vg,rise⟩

private theorem reaches_square_core_peak {p : Face G} {b₁ b₂ : Fin n}
    (arityPositive : ∀ g : Face G, g ≠ r → g ≠ p → 0 < arity P r g)
    (peaks : ∀ v, CenterPeak P r v → v = b₁ ∨ v = b₂) {H : ℕ} {x : Site G}
    (high : H < height P r x) :
    ∃ z : Site G, (z = corner p ∨ z = center b₁ ∨ z = center b₂) ∧
      Via (fun u => H < height P r u) x z := by
  classical
  let bound : ℕ := (Finset.univ : Finset (Face G)).sup (fun g => height P r (corner g)) +
    (Finset.univ : Finset (Fin n)).sup (fun v => height P r (center v))
  have ub (u : Site G) : height P r u ≤ bound := by
    cases u with
    | corner g => exact (Finset.le_sup (f := fun g => height P r (corner g)) (Finset.mem_univ g)).trans (Nat.le_add_right _ _)
    | center v => exact (Finset.le_sup (f := fun v => height P r (center v)) (Finset.mem_univ v)).trans (Nat.le_add_left _ _)
  have go (d : ℕ) : ∀ u, bound-height P r u = d → H < height P r u →
      ∃ z : Site G, (z = corner p ∨ z = center b₁ ∨ z = center b₂) ∧
        Via (fun z => H < height P r z) u z := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro u ud hu
      by_cases top : u = corner p ∨ u = center b₁ ∨ u = center b₂
      · exact ⟨u,top,hu,.refl⟩
      have noCenter (v) (eq : u = center v) (vp : CenterPeak P r v) : False := by
        rcases peaks v vp with rfl|rfl
        · exact top (.inr (.inl eq))
        · exact top (.inr (.inr eq))
      obtain ⟨v,step,rise⟩ := spoke_rise_or_peak P r hu (fun eq => top (.inl eq)) arityPositive noCenter
      have smaller : bound-height P r v < d := by have := ub v; omega
      have hv := hu.trans rise
      obtain ⟨z,terminal,tail⟩ := ih _ smaller v rfl hv
      exact ⟨z,terminal,hu,tail.2.head ⟨step,hu,hv⟩⟩
  exact go _ x rfl high

private theorem side_to_peak_below {q t : Face G} {b w side : Fin n} {H : ℕ}
    (move : Inward P r q t b w) (hSide : side ∈ highs P r q false)
    (hq : H < height P r (corner q)) :
    Via (fun z => H < height P r z) (center side) (corner t) := by
  have hb := hq.trans move.start.high
  have ht : H < height P r (corner t) := by have := move.rise; omega
  have hw : H < height P r (center w) := by
    have radius := height_of_radius P r move.target
    simp [phase,move.white] at radius
    have rise := move.rise
    omega
  obtain ⟨on,_,hs⟩ := (high_mem P r).mp hSide
  exact ⟨hq.trans hs, .head ⟨.back on,hq.trans hs,hq⟩
    (.head ⟨.out move.start.onFace,hq,hb⟩ (.head ⟨.across move.across,hb,hw⟩
      (.single ⟨.back move.target,hw,ht⟩)))⟩

/-- Below the shared saddle altitude the square peak and both side
peaks are connected through the two recorded saddle contacts. -/
theorem square_core_high_connected {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {q t : Face G}
    (qt : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (d : SameHeightHalfRepairCase P r q t) {H : ℕ} (below : H < 6*(d.layer+1))
    {x y : Site G} (hx : H < height P r x) (hy : H < height P r y) :
    Via (fun z => H < height P r z) x y := by
  classical
  have old := square_core_old_arity P r part ac bc cc qa qb qc ra sq qt qs ts d
  have positive (g : Face G) (gr : g ≠ r) (gp : g ≠ d.peak) : 0 < arity P r g := by
    by_cases gq : g = q
    · rw [gq]; omega
    by_cases gt : g = t
    · rw [gt]; omega
    rw [old g gr gp gq gt]; decide
  have peak := square_core_center_peaks P r part ac bc cc qa qb qc ra sq qt qs ts d
  have rise := d.moveQ.rise
  have peakAbove : H < height P r (corner d.peak) := by rw [d.heightQ] at rise; omega
  have toPeak {u : Site G} (hu : H < height P r u) :
      Via (fun z => H < height P r z) u (corner d.peak) := by
    obtain ⟨v,where',path⟩ := reaches_square_core_peak P r positive peak hu
    rcases where' with rfl|rfl|rfl
    · exact path
    · exact ⟨hu,path.2.trans (side_to_peak_below P r d.moveQ d.sideQOnSaddle (d.heightQ ▸ below)).2⟩
    · exact ⟨hu,path.2.trans (side_to_peak_below P r d.moveT d.sideTOnSaddle (d.heightT ▸ below)).2⟩
  exact ⟨hx,(toPeak hx).2.trans (via_symm (toPeak hy)).2⟩

/-- Every positive old layer strictly below the double saddle is a
single directed cycle, opened at any chosen selected edge. -/
theorem square_core_open_layer_below {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) {q t : Face G}
    (qt : q ≠ t) (qs : 2 ≤ arity P r q) (ts : 2 ≤ arity P r t)
    (d : SameHeightHalfRepairCase P r q t) {k : ℕ} (pos : 0 < k) (below : k < d.layer+1)
    {e : Edge G} (on : 0 < load P (layerPotential P r k) e) : Nonempty (OpenedLayer P r k e) := by
  classical
  have front (g : Face G) (x : Fin n) (xg : x ∈ g.val) :
      (6*k < height P r (corner g) → 6*k < height P r (center x)) ∧
      (height P r (corner g) < 6*k → height P r (center x) < 6*k) := by
    have rad := height_of_radius P r xg
    have gm := height_mod P r (corner g)
    simp [phase] at gm
    cases co : P.part x <;> simp [phase,co] at rad <;> constructor <;> omega
  have above {x : Fin n} (hx : k ≤ level P r x) : 6*k < height P r (center x) := by
    have hm := height_mod P r (center x)
    unfold level at hx
    cases co : P.part x <;> simp [phase,co] at hm <;> omega
  have high (x y : Fin n) (hx : k ≤ level P r x) (hy : k ≤ level P r y) :
      PrimalPath (G := G) (fun v => k ≤ level P r v) x y := by
    have joined := square_core_high_connected P r part ac bc cc qa qb qc ra sq qt qs ts d
      (by omega : 6*k < 6*(d.layer+1)) (above hx) (above hy)
    exact (center_projection joined (fun g h v vg => (front g v vg).1 h)).mono
      (by intro x y e; exact ⟨e.1,by unfold level; omega,by unfold level; omega⟩)
  have low (x y : Fin n) (hx : level P r x < k) (hy : level P r y < k) :
      PrimalPath (G := G) (fun v => level P r v < k) x y := by
    have hx' : height P r (center x) < 6*k := by unfold level at hx; omega
    have hy' : height P r (center y) < 6*k := by unfold level at hy; omega
    have both := spoke_low_connected P r hx' hy'
    exact (center_projection both (fun g h v vg => (front g v vg).2 h)).mono
      (by intro x y e; exact ⟨e.1,by unfold level; omega,by unfold level; omega⟩)
  have reg (g : Face G) (hg : height P r (corner g) = 6*k) : arity P r g = 1 := by
    have gr : g ≠ r := by rintro rfl; rw [root_height] at hg; omega
    have qNe : g ≠ q := by intro eq; rw [eq,d.heightQ] at hg; omega
    have tNe : g ≠ t := by intro eq; rw [eq,d.heightT] at hg; omega
    have peakNe : g ≠ d.peak := by
      intro eq
      have rise := d.moveQ.rise
      rw [eq] at hg
      rw [hg,d.heightQ] at rise
      omega
    exact square_core_old_arity P r part ac bc cc qa qb qc ra sq qt qs ts d g gr peakNe qNe tNe
  apply open_layer P r k reg _ e on
  intro a d ap dp
  let active (g : Face G) := decide (Relation.ReflTransGen (LayerArc P r k) (tail P a) g)
  have closed (b : Edge G) (bp : 0 < load P (layerPotential P r k) b)
      (hit : active (tail P b) = true) : active (head P b) = true :=
    decide_eq_true ((of_decide_eq_true hit : Relation.ReflTransGen (LayerArc P r k) _ _).tail ⟨b,bp,rfl,rfl⟩)
  have eq := layer_closed_constant P r k high low active closed ap dp
  exact of_decide_eq_true (eq.symm.trans (decide_eq_true Relation.ReflTransGen.refl))

#print axioms square_core_old_arity
#print axioms square_core_center_peaks
#print axioms square_core_high_connected
#print axioms square_core_open_layer_below

end HeZhang.FacialMap.Sphere.Branch222
