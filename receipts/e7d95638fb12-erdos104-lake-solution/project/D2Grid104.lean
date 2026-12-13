import D2Panel104
import D6Window104

/-! Full positive tile grids. At every open tile both valuation thresholds
are constant. Keeping half the tile length gives an honest Mesh. -/
namespace Erdos104C4.Bridge
open Erdos104.Sampling.Sweep Erdos104.OrderDet Finset
noncomputable section
open scoped Classical

structure Cut (R : ℝ) (L : Finset Tile) : Prop where
  grid : Grid L
  span : ∑ i∈L, len i = R
  left : ∀ i∈L, 0 ≤ i.1
  right : ∀ i∈L, i.2≤R

variable {P : Type} {r : ℝ} {L : Finset Tile} {t : ℝ}

theorem Cut.exists (M : Finset ℝ) :
    ∃ r : ℝ, ∃ L : Finset Tile, Cut r L ∧
      ∀ t ∈ M, t ≤ r ∧ ∀ i∈L, t ≤ i.1 ∨ i.2 ≤ t := by
  let s := insert 1 M
  have y : s.Nonempty := ⟨1,mem_insert_self ..⟩
  let r := s.max' y
  have pos : 0<r := zero_lt_one.trans_le (le_max' _ _ (mem_insert_self ..))
  obtain ⟨L,g,eq,ok⟩ := Erdos104.Sampling.Sweep.one M 0 r pos
  exact ⟨r,L,⟨g,by simpa only [sub_zero] using eq,
    fun i h => (ok i h).1.1,fun i h => (ok i h).1.2⟩,fun t h =>
    ⟨le_max' _ _ (mem_insert_of_mem h),fun i u => (ok i u).2 _ h⟩⟩

theorem Cut.mass (a : Cut r L) (le : t ≤ r) (avoid : ∀ i∈L, t ≤ i.1 ∨ i.2≤t) :
    (∑ i∈L, if mid i < t then len i else 0) = max t 0 := by
  by_cases p : t≤0
  · rw [max_eq_right p]
    apply sum_eq_zero
    exact fun i h => if_neg (not_lt_of_ge ((p.trans (a.left i h)).trans
      (mid_bound (a.grid.pos _ h)).1.le))
  have pt := lt_of_not_ge p
  rw [←sum_filter,max_eq_left pt.le]
  have u := pack (a.grid.smaller (filter_subset (fun i => mid i < t) L)) 0 t pt.le
    (by
      intro i h
      obtain ⟨m,k⟩ := mem_filter.mp h
      exact ⟨a.left i m,(avoid i m).resolve_left
        (not_le_of_gt ((mid_bound (a.grid.pos _ m)).1.trans k))⟩)
  have b := pack (a.grid.smaller (filter_subset (fun i => ¬mid i < t) L)) t r le
    (by
      intro i h
      obtain ⟨m,k⟩ := mem_filter.mp h
      exact ⟨(avoid i m).resolve_right
        (fun g => k ((mid_bound (a.grid.pos _ m)).2.trans_le g)),a.right i m⟩)
  have eq := sum_filter_add_sum_filter_not L (fun i => mid i < t) len
  linarith only [u,b,eq,a.span]

theorem Cut.constant {i : Tile} (a : Cut r L) (hi : i∈L)
    (no : t ≤ i.1 ∨ i.2≤t) {u : ℝ} (h : free i u) : u < t ↔ mid i < t := by
  obtain ⟨f,g⟩ := mid_bound (a.grid.pos _ hi)
  rcases no with le|le
  · exact iff_of_false (not_lt_of_ge (le.trans h.1.le)) (not_lt_of_ge (le.trans f.le))
  exact iff_of_true (h.2.trans_le le) (g.trans_le le)

theorem width_mid (a : Grid L) (pos : ∀ i∈L, 0 ≤ i.1) (ht : 0≤t) :
    (∑ i∈L, if mid i ≤ t then len i/2 else 0) ≤ t := by
  rw [←sum_filter,←sum_div,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  refine (pack (a.smaller (filter_subset _ _)) 0 (t*2) (by positivity) ?_).trans_eq
    (sub_zero _)
  intro i hi
  obtain ⟨h,u⟩ := mem_filter.mp hi
  have b := pos i h
  unfold mid at u
  exact ⟨b,by linarith⟩

def midpointMesh (S : Finset P) (A : P → Finset Tile)
    (good : ∀ p∈S, Grid (A p)) (lo : ∀ p∈S, ∀ i∈A p, 0 ≤ i.1) :
    Mesh (Σ _ : P, Tile) P where
  L := S.sigma A
  w i := len i.2/2
  π i := i.1
  h i := mid i.2
  nonneg := by
    rintro ⟨p,i⟩ h
    obtain ⟨hp,hi⟩ := mem_sigma.mp h
    exact div_nonneg (sub_nonneg.mpr ((good p hp).pos i hi).le) (by norm_num)
  pos := by
    rintro ⟨p,i⟩ h
    obtain ⟨hp,hi⟩ := mem_sigma.mp h
    exact (lo p hp i hi).trans_lt (mid_bound ((good p hp).pos _ hi)).1
  width := by
    intro p r hr
    unfold mass
    rw [sum_sigma]
    by_cases h : p∈S
    · rw [sum_eq_single_of_mem p h]
      · simpa using width_mid (good p h) (lo p h) hr
      intro q _ e
      simp [e]
    have e : ∀ q∈S, q ≠ p := by
      rintro _ u rfl
      exact h u
    refine (sum_eq_zero (fun q hq => ?_)).le.trans hr
    simp [e q hq]

end
end Erdos104C4.Bridge
#print axioms Erdos104C4.Bridge.Cut.mass
#print axioms Erdos104C4.Bridge.midpointMesh
