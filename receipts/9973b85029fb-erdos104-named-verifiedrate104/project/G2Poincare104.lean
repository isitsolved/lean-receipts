import Erdos104CutGraph
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite Cheeger to L² comparison, with no degree regularity assumption.
The directed expansion uses only edges leaving a cut. For an undirected
graph one takes both orientations. Pairs and edges are both unnormalized. -/

namespace Erdos104.Poincare
open Finset

variable {α : Type*} [DecidableEq α] {V : Finset α} {E : Finset (α × α)} {γ : ℝ}

def Cut (V : Finset α) (E : Finset (α × α)) (γ : ℝ) : Prop :=
  ∀ A ⊆ V, 2*A.card ≤ V.card →
    γ * V.card * A.card ≤ ((E.filter fun e => e.1 ∈ A ∧ e.2 ∉ A).card : ℝ)

omit [DecidableEq α] in
theorem median (V : Finset α) (f : α → ℝ) :
    ∃ m : ℝ, 2*(V.filter (fun x => m < f x)).card ≤ V.card ∧
              2*(V.filter (fun x => f x < m)).card ≤ V.card := by
  obtain hV|hV := V.eq_empty_or_nonempty
  · exact ⟨0, by simp [hV]⟩
  let U := V.filter fun x => 2*(V.filter (fun y => f x < f y)).card ≤ V.card
  have hU : U.Nonempty := by
    obtain ⟨x,hx,hmax⟩ := V.exists_max_image f hV
    have ht : (V.filter fun y => f x < f y) = ∅ :=
      filter_eq_empty_iff.mpr fun y hy => not_lt.mpr (hmax y hy)
    exact ⟨x, mem_filter.mpr ⟨hx,by simp [ht]⟩⟩
  obtain ⟨x,hx,hmin⟩ := U.exists_min_image f hU
  refine ⟨f x,(mem_filter.mp hx).2,?_⟩
  let L := V.filter fun y => f y < f x
  change 2 * L.card ≤ V.card
  obtain hl|hl := L.eq_empty_or_nonempty
  · simp [hl]
  obtain ⟨z,hz,hmax⟩ := L.exists_max_image f hl
  have sub : (V.filter fun y => f z < f y) ⊆ V.filter (fun y => ¬f y < f x) := by
    intro y hy
    obtain ⟨hy,hyz⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy, fun h => hyz.not_ge (hmax y (mem_filter.mpr ⟨hy,h⟩))⟩
  have hh := card_filter_add_card_filter_not (s:=V) (fun y => f y < f x)
  change L.card + _ = V.card at hh
  by_contra! h
  have hsub := card_le_card sub
  have hzU : z ∈ U := mem_filter.mpr ⟨(mem_filter.mp hz).1,by omega⟩
  exact ((mem_filter.mp hz).2).not_ge (hmin z hzU)

private theorem peel {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (lx : 0 < x → t ≤ x) (ly : 0 < y → t ≤ y) (ht : 0 ≤ t) :
    |(x - (if 0 < x then t else 0)) - (y - (if 0 < y then t else 0))| +
      (if 0 < x ∧ ¬0 < y then t else 0) ≤ |x-y| := by
  rcases hx.eq_or_lt with hx|hx <;> rcases hy.eq_or_lt with hy|hy
  · simp [← hx,← hy]
  · simp [← hx, hy, abs_of_pos hy, abs_of_nonpos (sub_nonpos.mpr (ly hy))]
    linarith
  · simp [← hy, hx, abs_of_nonneg (sub_nonneg.mpr (lx hx)), abs_of_pos hx]
  · simp [hx,hy]

/-- Discrete layer cake: peel one positive level at a time. -/
theorem layers (edges : E ⊆ V ×ˢ V) (cut : Cut V E γ)
    (g : α → ℝ) (nn : ∀ x ∈ V, 0 ≤ g x)
    (half : 2*(V.filter fun x => 0 < g x).card ≤ V.card) :
    γ * V.card * (∑ x ∈ V, g x) ≤ ∑ e ∈ E, |g e.1 - g e.2| := by
  generalize hs : V.filter (fun x => 0 < g x) = S at half
  induction S using Finset.strongInductionOn generalizing g with
  | _ S ih =>
    obtain hs0|hs0 := S.eq_empty_or_nonempty
    · have hz : ∑ x ∈ V, g x = 0 := by
        apply sum_eq_zero
        intro x hx
        exact le_antisymm (not_lt.mp (filter_eq_empty_iff.mp (hs.trans hs0) hx)) (nn x hx)
      rw [hz,mul_zero]
      exact sum_nonneg fun _ _ => abs_nonneg _
    obtain ⟨x,hx,hmin⟩ := S.exists_min_image g hs0
    have hS (i : α) : i ∈ S ↔ i ∈ V ∧ 0 < g i := by rw [← hs,mem_filter]
    have ht := ((hS x).mp hx).2
    let h := fun i => g i - if i ∈ S then g x else 0
    have hnn (i) (hi : i ∈ V) : 0 ≤ h i := by
      unfold h
      split
      · exact sub_nonneg.mpr (hmin i (by assumption))
      · simpa using nn i hi
    let T := V.filter fun i => 0 < h i
    have hsub : T ⊆ S := by
      intro i hi
      obtain ⟨hi,hp⟩ := mem_filter.mp hi
      by_contra hiS
      have hpos : 0 < g i := by simpa [h,hiS] using hp
      exact hiS ((hS i).mpr ⟨hi,hpos⟩)
    have hlt : T ⊂ S := (ssubset_iff_of_subset hsub).mpr ⟨x,hx,by simp [T,h,hx]⟩
    have hsmall : 2*T.card ≤ V.card := le_trans (Nat.mul_le_mul_left 2 (card_le_card hsub)) half
    have hind := ih T hlt h hnn rfl hsmall
    have sV : S ⊆ V := fun i hi => ((hS i).mp hi).1
    have hcut := mul_le_mul_of_nonneg_right (cut S sV half) ht.le
    have hsum : (∑ i ∈ V, h i) = (∑ i ∈ V, g i) - S.card * g x := by
      unfold h
      rw [sum_sub_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sV,
        sum_const, nsmul_eq_mul]
    have hedge (e : α × α) (he : e ∈ E) :
        |h e.1 - h e.2| + (if e.1 ∈ S ∧ e.2 ∉ S then g x else 0) ≤ |g e.1 - g e.2| := by
      obtain ⟨ha,hb⟩ := mem_product.mp (edges he)
      have ia : e.1 ∈ S ↔ 0 < g e.1 := (hS _).trans (and_iff_right ha)
      have ib : e.2 ∈ S ↔ 0 < g e.2 := (hS _).trans (and_iff_right hb)
      simp only [h,ia,ib]
      exact peel (nn _ ha) (nn _ hb) (fun u => hmin _ (ia.mpr u))
        (fun u => hmin _ (ib.mpr u)) ht.le
    have htot := sum_le_sum hedge
    rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul] at htot
    rw [hsum, mul_sub, ← mul_assoc (_ * _) _ (g x)] at hind
    exact le_trans (by linarith only [hind,hcut]) htot

omit [DecidableEq α] in
private theorem fromVertices (edges : E ⊆ V ×ˢ V) (g : α → ℝ)
    (w : α × α → ℝ) (nn : ∀ i, 0 ≤ w i)
    (bound : ∀ i, w i ≤ 2 * (g i.1 ^ 2 + g i.2 ^ 2)) :
    (∑ e ∈ E, w e) ≤ 4 * V.card * ∑ x ∈ V, g x ^ 2 := by
  calc
    (∑ e ∈ E, w e) ≤ ∑ e ∈ V ×ˢ V, w e :=
      sum_le_sum_of_subset_of_nonneg edges fun i _ _ => nn i
    _ ≤ ∑ e ∈ V ×ˢ V, 2 * (g e.1 ^ 2 + g e.2 ^ 2) :=
      sum_le_sum fun i _ => bound i
    _ = _ := by
      rw [← mul_sum,sum_product]
      simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
      ring

/-- One-sided L² expansion via layer cake on the square and Cauchy–Schwarz. -/
theorem oneSign (edges : E ⊆ V ×ˢ V) (hγ : 0 ≤ γ) (cut : Cut V E γ)
    (g : α → ℝ) (nn : ∀ x ∈ V, 0 ≤ g x)
    (half : 2*(V.filter fun x => 0 < g x).card ≤ V.card) :
    γ ^ 2 * V.card * (∑ x ∈ V, g x ^ 2) ≤ 4 * ∑ e ∈ E, (g e.1 - g e.2)^2 := by
  have half' : 2*(V.filter fun x => 0 < g x ^ 2).card ≤ V.card := by
    refine le_trans (Nat.mul_le_mul_left 2 (card_le_card ?_)) half
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,(nn x hx).lt_of_ne fun h => by simp [← h] at hx'⟩
  have ht := layers edges cut (fun i => g i ^ 2) (fun _ _ => sq_nonneg _) half'
  have hh := fromVertices edges g (fun e => (g e.1 + g e.2)^2) (fun _ => sq_nonneg _)
    (fun e => by nlinarith only [sq_nonneg (g e.1 - g e.2)])
  have hcs := sum_mul_sq_le_sq_mul_sq E (fun e => |g e.1 - g e.2|) (fun e => |g e.1 + g e.2|)
  simp only [sq_abs, ← abs_mul, mul_comm (_ - _) (_ + _), ← sq_sub_sq] at hcs
  have hs : 0 ≤ ∑ x ∈ V, g x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have ht2 := pow_le_pow_left₀ (mul_nonneg (mul_nonneg hγ (Nat.cast_nonneg _)) hs) ht 2
  have ht3 := (ht2.trans hcs).trans
    (mul_le_mul_of_nonneg_left hh (sum_nonneg fun _ _ => sq_nonneg _))
  have hn : 0 ≤ (V.card : ℝ) * ∑ x ∈ V, g x ^ 2 := mul_nonneg (Nat.cast_nonneg _) hs
  rcases hn.eq_or_lt with hn|hn
  · rw [mul_assoc,← hn,mul_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _)
  · apply le_of_mul_le_mul_right _ hn
    linarith only [ht3]

private theorem signedEdge (x y : ℝ) :
    (max x 0 - max y 0)^2 + (max (-x) 0 - max (-y) 0)^2 ≤ (x-y)^2 := by
  rcases le_total x 0 with hx|hx <;> rcases le_total y 0 with hy|hy
  · rw [max_eq_right hx,max_eq_right hy,max_eq_left (neg_nonneg.mpr hx),
      max_eq_left (neg_nonneg.mpr hy)]
    exact le_of_eq (by ring)
  · rw [max_eq_right hx,max_eq_left hy,max_eq_left (neg_nonneg.mpr hx),
      max_eq_right (neg_nonpos.mpr hy)]
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg hx hy]
  · rw [max_eq_left hx,max_eq_right hy,max_eq_right (neg_nonpos.mpr hx),
      max_eq_left (neg_nonneg.mpr hy)]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos hx hy]
  · rw [max_eq_left hx,max_eq_left hy,max_eq_right (neg_nonpos.mpr hx),
      max_eq_right (neg_nonpos.mpr hy)]
    exact le_of_eq (by ring)

private theorem signedVertex (x : ℝ) : (max x 0)^2 + (max (-x) 0)^2 = x^2 := by
  rcases le_total x 0 with hx|hx
  · rw [max_eq_right hx,max_eq_left (neg_nonneg.mpr hx)]
    ring
  · rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx)]
    ring

/-- The median controls squared deviation, with no restriction on ties. -/
theorem centered (edges : E ⊆ V ×ˢ V) (hγ : 0 ≤ γ) (cut : Cut V E γ)
    (f : α → ℝ) :
    ∃ m : ℝ, γ ^ 2 * V.card * (∑ x ∈ V, (f x - m)^2) ≤
      4 * ∑ e ∈ E, (f e.1 - f e.2)^2 := by
  obtain ⟨m,hp,hm⟩ := median V f
  let g := fun i => f i - m
  have ht := oneSign edges hγ cut (fun i => max (g i) 0) (fun _ _ => le_max_right _ _)
    (by simpa [g,lt_max_iff,sub_pos] using hp)
  have hu := oneSign edges hγ cut (fun i => max (-(g i)) 0) (fun _ _ => le_max_right _ _)
    (by simpa [g,lt_max_iff,sub_pos] using hm)
  have hv := add_le_add ht hu
  rw [← mul_add,← mul_add 4,← sum_add_distrib,← sum_add_distrib] at hv
  simp only [signedVertex] at hv
  refine ⟨m,hv.trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by norm_num))⟩
  intro e _
  simpa [g] using signedEdge (g e.1) (g e.2)

/-- If the cut bound is γ·N·|A| for every set of at most half the vertices,
then the unnormalized all-pairs L² energy is ≤ 16/γ² times edge energy.
No positivity of γ is needed in this division-free form beyond γ ≥ 0. -/
theorem scalar (edges : E ⊆ V ×ˢ V) (hγ : 0 ≤ γ) (cut : Cut V E γ) (f : α → ℝ) :
    γ ^ 2 * (∑ e ∈ V ×ˢ V, (f e.1 - f e.2)^2) ≤
      16 * ∑ e ∈ E, (f e.1 - f e.2)^2 := by
  obtain ⟨m,hm⟩ := centered edges hγ cut f
  have hp := fromVertices (V:=V) (E:=V ×ˢ V) (Subset.refl _)
    (fun i => f i - m) (fun e => (f e.1 - f e.2)^2) (fun _ => sq_nonneg _)
    (fun e => by nlinarith only [sq_nonneg (f e.1 + f e.2 - 2*m)])
  have h := mul_le_mul_of_nonneg_left hp (sq_nonneg γ)
  linarith only [h,hm]

/-- The same bound for arbitrary finite coordinate sums, independent of dimension. -/
theorem coordinates {ι : Type*} (edges : E ⊆ V ×ˢ V) (hγ : 0 ≤ γ) (cut : Cut V E γ)
    (I : Finset ι) (u : α → ι → ℝ) :
    γ ^ 2 * (∑ e ∈ V ×ˢ V, ∑ i ∈ I, (u e.1 i - u e.2 i)^2) ≤
      16 * ∑ e ∈ E, ∑ i ∈ I, (u e.1 i - u e.2 i)^2 := by
  rw [sum_comm, sum_comm (s:=E),mul_sum,mul_sum]
  exact sum_le_sum fun i _ => scalar edges hγ cut (fun a => u a i)

end Erdos104.Poincare

/-! The actual directed triangle graph, from the M3 partition bound. -/

namespace Erdos104.Poincare
open Finset Erdos104Expander

variable {α β : Type} [DecidableEq α] [DecidableEq β]
  {K : Finset β} {support : β → Finset α} {W : Finset α} {γ : ℝ}

/-- Both orientations of each off-diagonal pair on a record. -/
def onRecord (support : β → Finset α) (e : β) : Finset (α × α) :=
  ((support e) ×ˢ (support e)).filter (fun p => p.1 ≠ p.2)

/-- Unlike `graphCut K support W W`, this is the full directed edge set. -/
def directed (K : Finset β) (support : β → Finset α) : Finset (α × α) :=
  K.biUnion (onRecord support)

omit [DecidableEq β] in
theorem directed_sub (ground : ∀ e ∈ K, support e ⊆ W) :
    directed K support ⊆ W ×ˢ W := by
  intro p hp
  obtain ⟨e,he,hp⟩ := mem_biUnion.mp hp
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hp).1
  exact mem_product.mpr ⟨ground e he hx,ground e he hy⟩

omit [DecidableEq β] in
theorem directed_disjoint
    (unique : ∀ e ∈ K, ∀ f ∈ K, ∀ x y : α, x ≠ y →
      x ∈ support e → y ∈ support e → x ∈ support f → y ∈ support f → e = f) :
    (K : Set β).PairwiseDisjoint (onRecord support) := by
  intro e he f hf hne
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hp).1
  obtain ⟨h₃,h₄⟩ := mem_product.mp (mem_filter.mp hq).1
  exact hne (unique e he f hf p.1 p.2 (mem_filter.mp hp).2 h₁ h₂ h₃ h₄)

/-- The partition hypothesis is exactly the cut field of `Erdos104Expander.m3`. -/
theorem m3_cut
    (part : ∀ U Z : Finset α, Disjoint U Z → U ∪ Z = W → U.card ≤ Z.card →
       γ * W.card * U.card ≤ (graphCut K support U Z).card) :
    Cut W (directed K support) γ := by
  intro A ha hh
  have hd : Disjoint A (W \ A) := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  have hp := part A (W \ A) hd (union_sdiff_of_subset ha)
    (by rw [card_sdiff_of_subset ha]; omega)
  refine hp.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro p hmem
  obtain ⟨e,he,hp⟩ := mem_biUnion.mp hmem
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
  obtain ⟨h₃,h₄⟩ := mem_inter.mp hy
  have hy' := (mem_sdiff.mp h₄).2
  have ne : p.1 ≠ p.2 := fun h => hy' (h ▸ h₂)
  exact mem_filter.mpr ⟨mem_biUnion.mpr
    ⟨e,(mem_filter.mp (mem_sdiff.mp he).1).1,
      mem_filter.mpr ⟨mem_product.mpr ⟨h₁,h₃⟩,ne⟩⟩,h₂,hy'⟩

/-- Direct application to the actual triangle graph, for any finite coordinate family. -/
theorem m3_coordinates {ι : Type*} (ground : ∀ e ∈ K, support e ⊆ W) (hγ : 0 < γ)
    (part : ∀ U Z : Finset α, Disjoint U Z → U ∪ Z = W → U.card ≤ Z.card →
       γ * W.card * U.card ≤ (graphCut K support U Z).card) (I : Finset ι) (u : α → ι → ℝ) :
    γ ^ 2 * (∑ e ∈ W ×ˢ W, ∑ i ∈ I, (u e.1 i - u e.2 i)^2) ≤
      16 * ∑ e ∈ directed K support, ∑ i ∈ I, (u e.1 i - u e.2 i)^2 :=
  coordinates (directed_sub ground) hγ.le (m3_cut part) I u

omit [DecidableEq β] in
theorem sum_directed {M : Type*} [AddCommMonoid M]
    (unique : ∀ e ∈ K, ∀ f ∈ K, ∀ x y : α, x ≠ y →
      x ∈ support e → y ∈ support e → x ∈ support f → y ∈ support f → e = f)
    (w : α × α → M) :
    ∑ p ∈ directed K support, w p = ∑ e ∈ K, ∑ p ∈ onRecord support e, w p :=
  sum_biUnion (directed_disjoint unique)

omit [DecidableEq β] in
theorem card_directed
    (three : ∀ e ∈ K, (support e).card = 3)
    (unique : ∀ e ∈ K, ∀ f ∈ K, ∀ x y : α, x ≠ y →
      x ∈ support e → y ∈ support e → x ∈ support f → y ∈ support f → e = f) :
    (directed K support).card = 6 * K.card := by
  rw [directed,card_biUnion (directed_disjoint unique)]
  calc
    _ = ∑ _ ∈ K, 6 := by
      apply sum_congr rfl
      intro e he
      have ho : onRecord support e = (support e).offDiag := by
        ext p
        simp [onRecord,and_assoc]
      rw [ho,offDiag_card,three e he]
    _ = _ := by simp [Nat.mul_comm]

/-- The same partition hypothesis at half strength supplies G1 on whole records. -/
theorem m3_across (hγ : 0 < γ)
    (three : ∀ e ∈ K, (support e).card = 3)
    (unique : ∀ e ∈ K, ∀ f ∈ K, ∀ x y : α, x ≠ y →
      x ∈ support e → y ∈ support e → x ∈ support f → y ∈ support f → e = f)
    (part : ∀ U Z : Finset α, Disjoint U Z → U ∪ Z = W → U.card ≤ Z.card →
       γ * W.card * U.card ≤ (graphCut K support U Z).card) :
    ∀ U Z : Finset α, Disjoint U Z → U ∪ Z = W →
      (γ/2) * U.card * Z.card ≤ (across K support U Z).card := by
  have one (U Z : Finset α) (hd : Disjoint U Z) (he : U ∪ Z = W) (hc : U.card ≤ Z.card) :
      (γ/2) * U.card * Z.card ≤ (across K support U Z).card := by
    have hz : (Z.card : ℝ) ≤ W.card :=
      Nat.cast_le.mpr (card_le_card (he ▸ subset_union_right))
    have ha := part U Z hd he hc
    rw [graph_cut_count K support three unique hd] at ha
    push_cast at ha
    have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hγ.le)
      (Nat.cast_nonneg (α:=ℝ) U.card)
    linarith only [ha,hb]
  intro U Z hd he
  rcases le_total U.card Z.card with hc|hc
  · exact one U Z hd he hc
  · have hh := one Z U hd.symm ((union_comm Z U).trans he) hc
    rw [across, union_comm Z U, union_comm (internal K support Z)] at hh
    unfold across
    linarith only [hh]

omit [DecidableEq β] in
private theorem evalRecord {e : β} {x y z : α}
    (hs : support e = {x,y,z}) (hx : x ≠ y) (hy : x ≠ z) (hz : y ≠ z)
    (w : α × α → ℝ) (sym : ∀ a b, w (a,b) = w (b,a)) :
    (∑ p ∈ onRecord support e, w p) =
      2 * (w (x,y) + w (x,z) + w (y,z)) := by
  have ho : onRecord support e = {(x,y),(y,x),(x,z),(z,x),(y,z),(z,y)} := by
    ext ⟨a,b⟩
    simp only [onRecord,hs,mem_filter,mem_product,mem_insert,mem_singleton,Prod.mk.injEq]
    grind
  rw [ho]
  simp [hx,hy,hz,Ne.symm hx,Ne.symm hy,Ne.symm hz]
  rw [sym y x, sym z x, sym z y]
  ring

omit [DecidableEq β] in
/-- A symmetric test on the directed triangle graph is twice the three-term
sum used by G1, with the original record identifiers. -/
theorem sum_triangle
    (unique : ∀ e ∈ K, ∀ f ∈ K, ∀ x y : α, x ≠ y →
      x ∈ support e → y ∈ support e → x ∈ support f → y ∈ support f → e = f)
    (u v t : β → α) (vertices : ∀ e ∈ K, support e = {u e,v e,t e})
    (distinct : ∀ e ∈ K, u e ≠ v e ∧ u e ≠ t e ∧ v e ≠ t e)
    (w : α × α → ℝ) (sym : ∀ a b, w (a,b) = w (b,a)) :
    (∑ p ∈ directed K support, w p) =
      2 * ∑ e ∈ K, (w (u e,v e) + w (u e,t e) + w (v e,t e)) := by
  rw [sum_directed unique, mul_sum]
  refine sum_congr rfl (fun e he => ?_)
  obtain ⟨hx,hy,hz⟩ := distinct e he
  exact evalRecord (vertices e he) hx hy hz w sym

end Erdos104.Poincare
