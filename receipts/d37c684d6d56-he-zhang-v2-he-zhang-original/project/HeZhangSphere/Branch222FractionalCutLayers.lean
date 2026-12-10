import HeZhangSphere.Branch222FractionalCutAssembly
import HeZhangSphere.Branch330MainPathLayer

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch600 Branch330
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem reaches_some_peak {p t : Face G} {w : Fin n}
    (slots : ∀ g, g ≠ r → g ≠ p → g ≠ t → arity P r g = 1)
    (peaks : ∀ x, CenterPeak P r x → x = w) {H : ℕ} {x : Site G} (high : H < height P r x) :
    ∃ z : Site G, (z = corner p ∨ z = corner t ∨ z = center w) ∧
      Via (fun x => H < height P r x) x z := by
  classical
  have next {u : Site G} (above : H < height P r u) (notP : u ≠ corner p)
      (notT : u ≠ corner t) (notW : u ≠ center w) :
      ∃ z, Spoke u z ∧ height P r u < height P r z := by
    cases u with
    | center v =>
      apply Classical.byContradiction
      intro blocked
      have vp : CenterPeak P r v := by
        constructor
        · intro g vg
          exact lt_of_le_of_ne (le_of_not_gt (fun gt => blocked ⟨_,.back vg,gt⟩))
            (radial_ne P r vg).symm
        · intro u adj
          refine lt_of_le_of_ne (le_of_not_gt (fun gt => blocked ⟨_,.across adj,gt⟩)) ?_
          have part := P.cross _ _ adj
          have hv := height_mod P r (center v)
          have hu := height_mod P r (center u)
          cases c : P.part v <;> simp [phase,c,part] at hv hu <;> omega
      exact notW (congrArg center (peaks v vp))
    | corner g =>
      have gr : g ≠ r := by rintro rfl; simp [root_height] at above
      have one := slots g gr (fun e => notP (congrArg corner e)) (fun e => notT (congrArg corner e))
      have cap := caps P r g
      have pos : 0 < (highs P r g false).length := by unfold arity at one; omega
      obtain ⟨v,hv⟩ := List.exists_mem_of_length_pos pos
      obtain ⟨vg,_,rise⟩ := (high_mem P r).mp hv
      exact ⟨center v,.out vg,rise⟩
  let bound : ℕ := (Finset.univ : Finset (Face G)).sup (fun g => height P r (corner g)) +
    (Finset.univ : Finset (Fin n)).sup (fun v => height P r (center v))
  have ub (u : Site G) : height P r u ≤ bound := by
    cases u with
    | corner g => exact (Finset.le_sup (f := fun g => height P r (corner g)) (Finset.mem_univ g)).trans (Nat.le_add_right _ _)
    | center v => exact (Finset.le_sup (f := fun v => height P r (center v)) (Finset.mem_univ v)).trans (Nat.le_add_left _ _)
  have go (d : ℕ) : ∀ u, bound-height P r u = d → H < height P r u →
      ∃ z : Site G, (z = corner p ∨ z = corner t ∨ z = center w) ∧
        Via (fun z => H < height P r z) u z := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro u ud hu
      by_cases top : u = corner p ∨ u = corner t ∨ u = center w
      · exact ⟨u,top,hu,.refl⟩
      obtain ⟨v,step,rise⟩ := next hu (fun ep => top (.inl ep)) (fun et => top (.inr (.inl et)))
        (fun ew => top (.inr (.inr ew)))
      have smaller : bound-height P r v < d := by have := ub v; omega
      have hv := hu.trans rise
      obtain ⟨z,terminal,tail⟩ := ih _ smaller v rfl hv
      exact ⟨z,terminal,hu,tail.2.head ⟨step,hu,hv⟩⟩
  exact go _ x rfl high

private theorem to_shared_at_lower {u w : Fin n} {p : Face G} (exit : MixedExit P r u p w)
    {H : ℕ} (below : H < height P r (center u)) :
    Via (fun z => H < height P r z) (corner p) (center w) := by
  obtain ⟨a,d,toP,toW⟩ := exit.arms
  have lift {a z} (x : ExitTo P r u a z) : Via (fun z => H < height P r z) (center u) z := by
    have step : H < height P r a := below.trans x.2.1
    exact ⟨below,(Relation.ReflTransGen.single ⟨x.1,below,step⟩).trans
      (x.2.2.mono (fun _ _ q => ⟨q.1,below.trans q.2.1,below.trans q.2.2⟩))⟩
  have fromP := via_symm (lift toP)
  exact ⟨fromP.1,fromP.2.trans (lift toW).2⟩

variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
include part ac bc cc qa qb qc

private theorem mixed_peak_profile (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) :
    (∀ g, g ≠ r → g ≠ p → g ≠ t → arity P r g = 1) ∧
    (∀ x, CenterPeak P r x → x = w) := by
  classical
  obtain ⟨abnd,_,sep⟩ := List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))
  have pA : p.val ∉ A := fun ha => (List.pairwise_append.mp abnd).2.2 _ ha _ pb rfl
  have tA : t.val ∉ A := fun ha => sep _ (List.mem_append_left _ ha) _ tc rfl
  have tB : t.val ∉ B := fun hb => sep _ (List.mem_append_right _ hb) _ tc rfl
  have rp : r ≠ p := fun e => pA (e ▸ ra)
  have rt : r ≠ t := fun e => tA (e ▸ ra)
  have pt : p ≠ t := fun e => tB (e ▸ pb)
  have ⟨_,_,_,cap,old⟩ := no_integer_saddle_profile P r part ac bc cc qa qb qc ra sq none
  have profile := three_holes P r rp rt pt first.integer second.integer none
    (old.trans (balanced_sizes part ac bc cc qa qb qc).2.2.symm)
  constructor
  · intro g gr gp gt
    have one : (arity P r g : ℚ) = 1 := by simpa [gr,gp,gt] using profile g
    exact_mod_cast one
  · intro x peak
    exact Finset.card_le_one.mp cap _ (Finset.mem_filter.mpr ⟨by simp,peak⟩) _
      (Finset.mem_filter.mpr ⟨by simp,first.fractional⟩)

/-- Before either fractional saddle the primal high side is connected.
Every high site ascends to one of the actual three peaks, and the two
saddle contacts connect all three peaks above the proposed threshold. -/
theorem mixed_high_region_below (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) {H : ℕ}
    (beforeB : H < height P r (center u)) (beforeC : H < height P r (center v))
    {x y : Site G} (hx : H < height P r x) (hy : H < height P r y) :
    Via (fun z => H < height P r z) x y := by
  obtain ⟨slots,peaks⟩ := mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second
  have a := to_shared_at_lower P r first beforeB
  have b := to_shared_at_lower P r second beforeC
  have join {z : Site G} (hz : H < height P r z) : Via (fun z => H < height P r z) z (center w) := by
    obtain ⟨g,which,path⟩ := reaches_some_peak P r slots peaks hz
    rcases which with rfl|rfl|rfl
    · exact ⟨path.1,path.2.trans a.2⟩
    · exact ⟨path.1,path.2.trans b.2⟩
    · exact path
  exact ⟨hx,(join hx).2.trans (via_symm (join hy)).2⟩

/-- After the first saddle, every surviving high component contains an
actual peak. The first outer peak is separated from both others; the late
outer peak stays with the common peak exactly until the late saddle. -/
theorem mixed_high_regions_after (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) (uv : u ≠ v)
    (order : height P r (center u) ≤ height P r (center v)) {H : ℕ}
    (pastFirst : height P r (center u) ≤ H) :
    let D := fun z : Site G => H < height P r z
    (∀ z, D z → Via D z (corner p) ∨ Via D z (corner t) ∨ Via D z (center w)) ∧
    ¬Via D (corner p) (corner t) ∧ ¬Via D (corner p) (center w) ∧
    (Via D (corner t) (center w) ↔ H < height P r (center v)) := by
  dsimp only
  let D := fun z : Site G => H < height P r z
  obtain ⟨slots,peaks⟩ := mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second
  have classify (z : Site G) (hz : D z) : Via D z (corner p) ∨ Via D z (corner t) ∨ Via D z (center w) := by
    obtain ⟨e,tag,path⟩ := reaches_some_peak P r slots peaks hz
    rcases tag with rfl|rfl|rfl
    · exact .inl path
    · exact .inr (.inl path)
    · exact .inr (.inr path)
  have below (x : Site G) (hx : D x) : height P r (center u) < height P r x := pastFirst.trans_lt hx
  have early_not_late : ¬Via D (corner p) (corner t) := by
    intro path
    apply (relay_regions P r first second uv order).2
    exact ⟨.inl (below _ path.1),path.2.mono (fun a b s => ⟨s.1,.inl (below a s.2.1),.inl (below b s.2.2)⟩)⟩
  have early_not_common : ¬Via D (corner p) (center w) := by
    intro path
    exact first.split ⟨below _ path.1,path.2.mono (fun a b s => ⟨s.1,below a s.2.1,below b s.2.2⟩)⟩
  refine ⟨classify,early_not_late,early_not_common,⟨?_,to_shared_at_lower P r second⟩⟩
  intro path
  by_contra! pastLate
  exact second.split ⟨pastLate.trans_lt path.1,path.2.mono
    (fun _ _ s => ⟨s.1,pastLate.trans_lt s.2.1,pastLate.trans_lt s.2.2⟩)⟩

/-- Opening a positive original layer before the first saddle exposes
all its corners in order on a single simple directed cycle. -/
theorem mixed_open_layer_below (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w) {k : ℕ}
    (pos : 0 < k) (beforeB : 6*k < height P r (center u)) (beforeC : 6*k < height P r (center v))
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
    have joined := mixed_high_region_below P r part ac bc cc qa qb qc ra sq none pb tc first second
      beforeB beforeC (above hx) (above hy)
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
    have aboveB : 6*k < height P r (corner p) := (to_shared_at_lower P r first beforeB).1
    have aboveC : 6*k < height P r (corner t) := (to_shared_at_lower P r second beforeC).1
    exact (mixed_peak_profile P r part ac bc cc qa qb qc ra sq none pb tc first second).1 g gr
      (fun e => by rw [←e,hg] at aboveB; omega) (fun e => by rw [←e,hg] at aboveC; omega)
  apply open_layer P r k reg _ e on
  intro a d ap dp
  let active (g : Face G) := decide (Relation.ReflTransGen (LayerArc P r k) (tail P a) g)
  have closed (b : Edge G) (bp : 0 < load P (layerPotential P r k) b)
      (hit : active (tail P b) = true) : active (head P b) = true :=
    decide_eq_true ((of_decide_eq_true hit : Relation.ReflTransGen (LayerArc P r k) _ _).tail ⟨b,bp,rfl,rfl⟩)
  have eq := layer_closed_constant P r k high low active closed ap dp
  exact of_decide_eq_true (eq.symm.trans (decide_eq_true Relation.ReflTransGen.refl))

#print axioms mixed_high_region_below
#print axioms mixed_high_regions_after
#print axioms mixed_open_layer_below
end HeZhang.FacialMap.Sphere.Branch222
