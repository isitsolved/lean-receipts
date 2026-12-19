import Erdos104Sparse
import Mathlib.Data.Finset.Prod

/-! Each crossing record contributes two distinct edges of the underlying triangle graph. -/

namespace Erdos104Expander
open Finset
open scoped BigOperators

variable {V E : Type} [DecidableEq V] [DecidableEq E]

def pairs (support : E → Finset V) (U W : Finset V) (e : E) : Finset (V × V) :=
  (support e ∩ U) ×ˢ (support e ∩ W)

def graphCut (edges : Finset E) (support : E → Finset V) (U W : Finset V) : Finset (V × V) :=
  (across edges support U W).biUnion (pairs support U W)

private theorem pairCount (edges : Finset E) (support : E → Finset V)
    (three : ∀ e ∈ edges, (support e).card = 3) {U W : Finset V}
    (hd : Disjoint U W) {e : E} (he : e ∈ across edges support U W) :
    (pairs support U W e).card = 2 := by
  have heb := mem_sdiff.mp he
  have hbase := mem_filter.mp heb.1
  have leftSet : (support e ∩ U).Nonempty := by
    by_contra h
    apply heb.2
    apply mem_union_right
    apply mem_filter.mpr
    refine ⟨hbase.1, fun v hv => ?_⟩
    rcases mem_union.mp (hbase.2 hv) with hu|hw
    · exact False.elim (h ⟨v,mem_inter.mpr ⟨hv,hu⟩⟩)
    · exact hw
  have rightSet : (support e ∩ W).Nonempty := by
    by_contra h
    apply heb.2
    apply mem_union_left
    apply mem_filter.mpr
    refine ⟨hbase.1, fun v hv => ?_⟩
    rcases mem_union.mp (hbase.2 hv) with hu|hw
    · exact hu
    · exact False.elim (h ⟨v,mem_inter.mpr ⟨hv,hw⟩⟩)
  have hs : (support e ∩ U) ∪ (support e ∩ W) = support e := by
    ext v
    simp only [mem_union, mem_inter]
    constructor
    · exact fun hv => hv.elim And.left And.left
    · intro hv
      exact (mem_union.mp (hbase.2 hv)).elim (fun hu => Or.inl ⟨hv,hu⟩)
        (fun hw => Or.inr ⟨hv,hw⟩)
  have hj : Disjoint (support e ∩ U) (support e ∩ W) :=
    hd.mono inter_subset_right inter_subset_right
  have hc := card_union_of_disjoint hj
  rw [hs, three e hbase.1] at hc
  have hl := card_pos.mpr leftSet
  have hr := card_pos.mpr rightSet
  rw [pairs, card_product]
  have hh : (support e ∩ U).card = 1 ∧ (support e ∩ W).card = 2 ∨
      (support e ∩ U).card = 2 ∧ (support e ∩ W).card = 1 := by omega
  rcases hh with h|h <;> rw [h.1,h.2]

/-- Pairwise unique co-incidence makes graph cuts exactly twice the record cuts. -/
theorem graph_cut_count (edges : Finset E) (support : E → Finset V)
    (three : ∀ e ∈ edges, (support e).card = 3)
    (unique : ∀ e ∈ edges, ∀ f ∈ edges, ∀ x y : V, x ≠ y →
      x ∈ support e → y ∈ support e → x ∈ support f → y ∈ support f → e = f)
    {U W : Finset V} (hd : Disjoint U W) :
    (graphCut edges support U W).card = 2 * (across edges support U W).card := by
  have hz : ((across edges support U W : Finset E) : Set E).PairwiseDisjoint
      (pairs support U W) := by
    intro e he f hf hne
    change e ∈ across edges support U W at he
    change f ∈ across edges support U W at hf
    change Disjoint (pairs support U W e) (pairs support U W f)
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩ hx hy
    have he' := mem_product.mp hx
    have hf' := mem_product.mp hy
    have hxy : x ≠ y := fun hh =>
      Finset.disjoint_left.mp hd (mem_inter.mp he'.1).2 (hh.symm ▸ (mem_inter.mp he'.2).2)
    exact hne (unique e (mem_filter.mp (mem_sdiff.mp he).1).1
      f (mem_filter.mp (mem_sdiff.mp hf).1).1 x y hxy
      (mem_inter.mp he'.1).1 (mem_inter.mp he'.2).1
      (mem_inter.mp hf'.1).1 (mem_inter.mp hf'.2).1)
  rw [graphCut, card_biUnion hz]
  calc
    ∑ e ∈ across edges support U W, (pairs support U W e).card =
        ∑ _ ∈ across edges support U W, 2 := sum_congr rfl (fun _ he => pairCount edges support three hd he)
    _ = 2 * (across edges support U W).card := by simp [Nat.mul_comm]

/-- Extract the induced minimum-degree table and expansion in its actual
triangle graph, with the same density constant. -/
theorem extract_graph (edges : Finset E) (support : E → Finset V)
    (three : ∀ e ∈ edges, (support e).card = 3)
    (unique : ∀ e ∈ edges, ∀ f ∈ edges, ∀ x y : V, x ≠ y →
      x ∈ support e → y ∈ support e → x ∈ support f → y ∈ support f → e = f)
    (B : Finset V) (hB : B.Nonempty) (γ : ℝ) (hγ : 0 < γ)
    (dense : γ * (B.card : ℝ)^2 ≤ (internal edges support B).card) :
    ∃ W : Finset V, W ⊆ B ∧ W.Nonempty ∧
      (γ * B.card / 2) * W.card ≤ (internal edges support W).card ∧
      (∀ v ∈ W, γ * ((W.erase v).card : ℝ) ≤ degree edges support W v) ∧
      (∀ U Z : Finset V, Disjoint U Z → U ∪ Z = W → U.card ≤ Z.card →
        γ * W.card * U.card ≤ (graphCut edges support U Z).card) := by
  have ne (e : E) (he : e ∈ edges) : (support e).Nonempty := by
    apply card_pos.mp
    rw [three e he]
    decide
  obtain ⟨W,hW,hn,hd,hcuts,hmin⟩ := extract edges support ne B hB γ hγ dense
  refine ⟨W,hW,hn,hd,hmin,?_⟩
  intro U Z hdis hEq hhalf
  rw [graph_cut_count edges support three unique hdis]
  have hEqN : W.card = U.card + Z.card := by rw [← hEq, card_union_of_disjoint hdis]
  have hEqR : (W.card : ℝ) = (U.card : ℝ)+(Z.card : ℝ) := by exact_mod_cast hEqN
  have hr : (U.card : ℝ) ≤ Z.card := by exact_mod_cast hhalf
  have hmul := mul_le_mul_of_nonneg_left hr (mul_nonneg hγ.le (Nat.cast_nonneg U.card))
  have hcut := hcuts U Z hdis hEq
  push_cast
  rw [hEqR]
  nlinarith only [hcut, hmul]

end Erdos104Expander

#print axioms Erdos104Expander.graph_cut_count

#print axioms Erdos104Expander.extract_graph
