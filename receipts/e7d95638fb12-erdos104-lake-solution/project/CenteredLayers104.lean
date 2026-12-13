import ClusterAbsolute104
import GreedyCenter

/-! From the actual centered Gram bound to the per-layer absolute test.
No pointwise projected covariance upper bound is assumed. -/

namespace Erdos104.Cluster
open UnitCircleNetwork UnitCircleNetwork.Spectral UnitCircleNetwork.T4.QE Finset
open scoped RealInnerProductSpace

variable {X Y Z I : Type} {α H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
    {W : Finset α} {L : Finset X} {R b C τ : ℝ}

/-- A norm bound for the centered undivided family. -/
theorem centered_diagonal (hW : 0 < W.card) (v : α → H₀) (hR : 0 ≤ R)
    (hv : ∀ i ∈ W, ‖v i‖^2 ≤ R) (x) (hx : x ∈ W) :
    ‖v x - Erdos104Greedy.mean W v‖^2 ≤ 4*R := by
  have hn : 0 < (W.card:ℝ) := Nat.cast_pos.mpr hW
  have hnorm (i) (hi : i ∈ W) : ‖v i‖ ≤ Real.sqrt R :=
    (Real.le_sqrt (norm_nonneg _) hR).mpr (hv i hi)
  have hm : ‖Erdos104Greedy.mean W v‖ ≤ Real.sqrt R := by
    rw [Erdos104Greedy.mean,norm_smul,Real.norm_eq_abs,
      _root_.abs_of_nonneg (inv_nonneg.mpr hn.le)]
    apply (inv_mul_le_iff₀ hn).mpr
    have ht := (norm_sum_le W v).trans (sum_le_sum hnorm)
    simpa only [sum_const,nsmul_eq_mul] using ht
  have ht := (norm_sub_le (v x) (Erdos104Greedy.mean W v)).trans
    (add_le_add (hnorm x hx) hm)
  refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans_eq ?_
  rw [← two_mul,mul_pow,Real.sq_sqrt hR]
  ring

/-- Transfer the deletion from the whole vertex set to just the first role.
The test may depend on the full table; we only need its norm on cluster sums. -/
theorem flat_of_rows [DecidableEq X]
    (hW : 0 < W.card) (v : α → H₀) (lengths : α → ℝ)
    (a : X → α) (inside : ∀ x ∈ L, a x ∈ W) (inj : Set.InjOn a (L : Set X))
    {E : Form ℝ I} {f : I → X → ℝ}
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hb : 1 < b) (ht : 0 < τ)
    (hv : ∀ i ∈ W, ‖v i‖^2 ≤ R)
    (off : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → 0 ≤ Erdos104Greedy.defect v lengths i j)
    (cost : (∑ i ∈ W, ∑ j ∈ W, |Erdos104Greedy.defect v lengths i j|) ≤
      τ*(W.card:ℝ)^2/b)
    (op : ∀ A ⊆ L, E.v (fun t => (∑ x ∈ A, f t x)^2) ≤
      C * ‖∑ x ∈ A, (v (a x) - Erdos104Greedy.mean W v)‖^2) :
    ∃ U ⊆ L, (U.card:ℝ) ≤ W.card/b ∧
      Flat (L \ U) E f (C*(4*R)) (C*(2*τ+τ/b)) := by
  classical
  have hn : 0 < (W.card:ℝ) := Nat.cast_pos.mpr hW
  have hb' := zero_lt_one.trans hb
  obtain ⟨V,hV,hsize,hgood⟩ := Erdos104Greedy.small_rows W hW v lengths (τ:=τ) off
  let U := L.filter fun x => a x ∉ V
  have hdel : (U.card:ℝ) ≤ W.card/b := by
    have hsub : U.card ≤ (W \ V).card := by
      apply card_le_card_of_injOn a
      · intro x hx
        obtain ⟨hl,hv⟩ := mem_filter.mp hx
        exact mem_sdiff.mpr ⟨inside x hl,hv⟩
      · exact inj.mono (filter_subset _ L)
    rw [card_sdiff_of_subset hV] at hsub
    refine (Nat.cast_le.mpr hsub).trans ?_
    apply le_of_mul_le_mul_left _ (mul_pos ht hn)
    exact (hsize.trans cost).trans_eq (by ring)
  have incl (x) (hx : x ∈ L \ U) : a x ∈ V := by
    obtain ⟨hl,hx⟩ := mem_sdiff.mp hx
    exact by_contradiction fun h => hx (mem_filter.mpr ⟨hl,h⟩)
  have val : (∑ i ∈ W, ∑ j ∈ W, |Erdos104Greedy.defect v lengths i j|) /
      (W.card:ℝ)^2 ≤ τ/b := by
    apply (div_le_iff₀ (pow_pos hn 2)).mpr
    exact cost.trans_eq (by ring)
  let Y := fun x => v (a x) - Erdos104Greedy.mean W v
  refine ⟨U,filter_subset _ L,hdel,?_⟩
  apply flat_of_gram (fun x y => ⟪Y x,Y y⟫)
    (add_nonneg (by positivity) (div_nonneg ht.le hb'.le)) hC
  · intro i hi
    rw [real_inner_self_eq_norm_sq]
    exact centered_diagonal hW v hR hv _ (inside i (mem_sdiff.mp hi).1)
  · intro i hi j hj ne
    have hij : a i ≠ a j := fun he => ne (inj (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 he)
    exact (hgood _ (incl i hi) _ (incl j hj) hij).trans (add_le_add (le_refl _) val)
  · intro A hA
    have h := op A (hA.trans sdiff_subset)
    rw [← real_inner_self_eq_norm_sq,sum_inner] at h
    simp only [inner_sum] at h
    exact h

/-- Finite scalar payoff after centered row deletion. For fixed b,R,C,τ
the same N works for all actual tables, choices of layers and common tests. -/
theorem centered_layers {F : Type} [Lean.Grind.Field F] [Lean.Grind.IsCharP F 0]
    {S : Chords.RealSlice F} (closed : Chords.T3Fiber.Closed F) (big : Large F)
    (nonreal : ∃ z, ¬Grid.Real S z)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hb : 1 < b) (ht : 0 < τ)
    (gap : C*(2*τ+τ/b) < (threshold b)^2) :
    ∃ N : ℕ, ∀ {X Y Z I : Type} [DecidableEq X] {α H₀ : Type*}
      [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
      {H : X → Y → Z → Prop} {J : Chords.Realization F H}
      (W : Finset α), Table J S W.card → N ≤ W.card →
      ∀ (L : Finset X) (P : Finset Y) (Q : Finset Z) (a : X → α),
      (∀ x ∈ L, a x ∈ W) → Set.InjOn a (L : Set X) →
      ∀ (v : α → H₀) (lengths : α → ℝ),
      (∀ i ∈ W, ‖v i‖^2 ≤ R) →
      (∀ i ∈ W, ∀ j ∈ W, i ≠ j → 0 ≤ Erdos104Greedy.defect v lengths i j) →
      (∑ i ∈ W, ∑ j ∈ W, |Erdos104Greedy.defect v lengths i j|) ≤ τ*(W.card:ℝ)^2/b →
      ∀ (T : List I) (w : I → ℝ) (hw : ∀ t, 0 ≤ w t), (Form.count T).v w = 1 →
      ∀ (f : I → X → ℝ) (g : I → Y → ℝ) (h : I → Z → ℝ),
      (∀ t x, f t x ^ 2 ≤ 1) → (∀ t y, g t y ^ 2 ≤ 1) → (∀ t z, h t z ^ 2 ≤ 1) →
      (∀ A ⊆ L, ((Form.count T).weight w hw).v (fun t => (∑ x ∈ A, f t x)^2) ≤
        C * ‖∑ x ∈ A, (v (a x) - Erdos104Greedy.mean W v)‖^2) →
      ((Form.count T).weight w hw).v
        (fun t => |∑ e ∈ entries L P Q H, f t e.1 * g t e.2.1 * h t e.2.2|) ≤
        3*(W.card:ℝ)^2/b := by
  have hB := mul_nonneg hC (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hR)
  obtain ⟨N,hlayers⟩ := layers closed big nonreal hb hB gap
  refine ⟨N,?_⟩
  intro X Y Z I inst α H₀ add inn H J W table hn L P Q a inside inj v lengths hv off cost
    T w hw unit f g h hf hg hh op
  obtain ⟨U,_,hu,flat⟩ := flat_of_rows (X:=X) (f:=f) table.pos v lengths a inside inj
    hR hC hb ht hv off cost op
  have h := hlayers table hn L P Q U T w hw unit f g h hf hg hh flat
  exact (h.trans (add_le_add (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
    (le_refl _))).trans_eq (by ring)


/-- The small incidence-deletion tolerance is chosen independently of the
uniform norm bound R, and therefore before the omission cutoff if needed. -/
theorem tolerance (hC : 0 ≤ C) (hb : 1 < b) :
    ∃ τ : ℝ, 0 < τ ∧ C*(2*τ+τ/b) < (threshold b)^2 := by
  have hr := pow_pos (threshold_pos hb) 2
  have hd : 0 < 4*(C+1) := by positivity
  let t := (threshold b)^2/(4*(C+1))
  have ht : 0 < t := div_pos hr hd
  have ht' : t/b ≤ t := div_le_self ht.le hb.le
  have hmul := mul_le_mul_of_nonneg_left ht' hC
  have he : t * (4*(C+1)) = (threshold b)^2 := div_mul_cancel₀ _ hd.ne'
  refine ⟨t,ht,?_⟩
  linarith only [ht,hmul,he,mul_nonneg hC ht.le]

end Erdos104.Cluster
