import SignedMask104

/-! Arbitrary finite test strips are allowed outside the original positional
window. Enlarge the window before requesting the feature mask, then switch
the tested strips on. This does not increase any omitted pair charge. -/
namespace Erdos104.Anchor.G2
open A0 A1 Finset Erdos104Valuation G1
open scoped Classical
noncomputable section
variable {α E:Type} {V:Finset α} {A:Finset E} {s:E→Finset α}
  {γ:ℝ} {P:α→ℂ × ℂ} {C:E→ℂ × ℂ} {k h:ℕ}
  (d:Frame V A s P C k h γ)

theorem enlarge (L:Finset d.Site) :
    ∃ (T:Finset (Spot d.K)) (lo hi:Spot d.K→ℤ),
      Frame.Window d T lo hi ∧ L⊆cells T lo hi := by
  let T:=d.places ∪ L.image (fun t=>t.1)
  let B:ℤ:=(∑t∈L,|t.2|)+1
  have w:=d.symmetric (Z:=T) subset_union_left
  let lo:=fun p=>min (-d.extent p) (-B)
  let hi:=fun p=>max (d.extent p) B
  have wde (p:Spot d.K) (j:ℤ) (u:-d.extent p≤j ∧ j≤d.extent p) :
      lo p≤j ∧ j≤hi p :=
    ⟨(min_le_left _ _).trans u.1,u.2.trans (le_max_left _ _)⟩
  refine ⟨T,lo,hi,⟨w.covers,⟨fun p hp=>wde _ _ (w.calls.zero p hp),
      fun p hp j hj=>wde _ _ (w.calls.inside p hp j hj)⟩,
      fun i a j b p hp=>wde _ _ (w.first i a j b p hp),
      fun i a j b p hp=>wde _ _ (w.second i a j b p hp)⟩,?_⟩
  intro t ht
  have bound:|t.2|<B:=lt_of_le_of_lt
    (single_le_sum (f:=fun j:d.Site=>|j.2|) (fun _ _=>abs_nonneg _) ht)
    (by simpa only [B] using (lt_add_of_pos_right (∑t∈L,|t.2|) (show (0:ℤ)<1 by decide)))
  exact mem_sigma.mpr ⟨mem_union_right _ (mem_image_of_mem (fun j:d.Site=>j.1) ht),
    mem_Ico.mpr ⟨(min_le_right _ _).trans (abs_lt.mp bound).1.le,
      (abs_lt.mp bound).2.trans_le (le_max_right _ _)⟩⟩

def merge {ι:Type} (L:Finset ι) (c:ι→Bool) (t:ι) :=
  if t∈L then true else c t

theorem marked {ι:Type} {L:Finset ι} (c:ι→Bool) (t:ι) (ht:t∈L) :
    keep (merge L c) t=1 := by simp [keep,merge,ht,D3.bit]

theorem add_width {ι:Type} {L J:Finset ι} (c:ι→Bool) (inc:L⊆J) :
    ∑t∈J,keep (merge L c) t ≤ (∑t∈J,keep c t)+L.card := by
  have add : ∑t∈J,D3.bit (t∈L)=(L.card:ℝ) := by
    have eq:J.filter (fun t=>t∈L)=L := by
      ext t
      rw [mem_filter]
      exact ⟨And.right,fun h=>⟨inc h,h⟩⟩
    calc
      _ = ∑ _t∈J.filter (fun t=>t∈L),(1:ℝ) := by
        rw [sum_filter]
        apply sum_congr rfl
        intro t _
        by_cases h : t ∈ L <;> simp [D3.bit,h]
      _ = _ := by rw [eq,sum_const,nsmul_eq_mul,mul_one]
  rw [←add,←sum_add_distrib]
  apply sum_le_sum
  intro t _
  by_cases e:t∈L
  · rw [marked c t e,D3.bit,if_pos e]
    exact le_add_of_nonneg_left (pos _)
  cases h : c t <;> simp [merge,keep,e,D3.bit,h]

theorem shrink (L J:Finset d.Site) (c:d.Site→Bool) (u:d.Site→Frame.Name V) :
    debt d J (merge L c) u ≤ debt d J c u := by
  apply sum_le_sum
  intro z _
  apply sum_le_sum
  intro t _
  have t₀:omitFee (merge L c) t ≤ omitFee c t := by
    by_cases e:t∈L
    · have q:omitFee (merge L c) t=0:=by simp [merge,omitFee,D3.bit,e]
      rw [q]
      exact pos _
    simp [merge,e,omitFee]
  exact mul_le_mul_of_nonneg_right t₀ (D3.edge_floor _ _ _ _ _)

end
end Erdos104.Anchor.G2
#print axioms Erdos104.Anchor.G2.enlarge
#print axioms Erdos104.Anchor.G2.shrink