import C4Plane104

/-! The C4 determinant estimate with approximants in the span of the anchors.
The maximal nonsingular matrix still uses the original generators themselves,
so the heights of the local combination coefficients are irrelevant. -/
namespace Erdos104D1

open Finset Matrix Erdos104.OrderDet Erdos104C4
noncomputable section
open scoped Classical
variable {K X Y ι : Type} [Field K] [Fintype ι] [DecidableEq ι]

def carrier (A : Y → ι → K) (r : ι → K) := r ∈ Submodule.span K (Set.range A)

theorem extend (A : Y → ι → K) (V : (ι → K) → Prop) (t : Finset ι)
    (kill : ∀ B, valid (Set.range A) V t B → B.det = 0) :
    ∀ B, valid (carrier A) V t B → B.det = 0 := by
  have part (s : Finset ι) (B : Matrix ι ι K)
      (h : valid (carrier A) V t B) (raw : ∀ i ∈ t, i ∉ s → B i ∈ Set.range A) :
      B.det = 0 := by
    induction s using Finset.induction_on generalizing B with
    | empty =>
      exact kill B ⟨fun i hi => raw i hi (notMem_empty _),h.2⟩
    | @insert i s ni ih =>
      by_cases it : i ∈ t
      · have ok : B i ∈ Submodule.span K (Set.range A) := h.1 _ it
        suffices (B.updateRow i (B i)).det = 0 by rwa [updateRow_eq_self] at this
        revert ok
        generalize B i = row
        intro ok
        induction ok using Submodule.span_induction with
        | mem r hr =>
          apply ih
          · constructor
            · intro j hj
              by_cases ji : j=i
              · subst j
                rw [updateRow_self]
                exact Submodule.subset_span hr
              rw [updateRow_ne ji]
              exact h.1 _ hj
            · intro j hj
              rw [updateRow_ne (show j ≠ i by rintro rfl; contradiction)]
              exact h.2 _ hj
          · intro j hj ns
            by_cases ji : j=i
            · subst j
              rwa [updateRow_self]
            rw [updateRow_ne ji]
            exact raw _ hj (fun m => ns ((mem_insert.mp m).resolve_left ji))
        | zero => exact det_eq_zero_of_row_eq_zero i (by simp)
        | add x y _ _ a b => rw [det_updateRow_add,a,b,zero_add]
        | smul x y _ a => rw [det_updateRow_smul,a,mul_zero]
      exact ih B h fun j hj ns => raw _ hj fun m => (mem_insert.mp m).elim
        (fun e => it (e ▸ hj)) ns
  exact fun B h => part t B h (fun _ ht e => False.elim (e ht))

variable {P : Type*}
theorem impossibleSpan (S : Finset P) (v : P → LocalOrder K)
    {Y : Type} [Fintype Y] (A : Y → ι → K)
    (n : 0 < Fintype.card ι) (few : 2*Fintype.card Y ≤ Fintype.card ι)
    (V : (ι → K) → Prop) {H : ℝ} (hn : 0 ≤ H)
    (formula : ∀ {s} {B : Matrix ι ι K}, valid (Set.range A) V s B → B.det ≠ 0 →
      (∑ p ∈ S, ((v p).ord B.det : ℝ)) ≤ 0)
    (anchors : ∀ y, ∃ u : P → ℝ, -H ≤ (∑ p ∈ S, u p) ∧
      ∀ p ∈ S, ∀ j, (v p).filter.high (u p) (A y j))
    (targets : ∀ r, V r → ∃ u : P → ℝ, H < (∑ p ∈ S, u p) ∧
      ∀ p ∈ S, mark (v p) (carrier A) r (u p))
    (M : Matrix ι ι K) (top : ∀ i, V (M i)) : M.det = 0 := by
  by_contra hm
  obtain ⟨s,B,hb,ok,big⟩ := maximize (Set.range A) V M hm top
  choose y hy using fun a : ↥s => ok.1 a a.property
  have inj : Function.Injective y := by
    intro a b he
    have eq : B a = B b := (hy a).symm.trans ((congrArg A he).trans (hy b))
    exact Subtype.ext (by_contra fun ne => hb (det_zero_of_row_eq ne eq))
  have cy := Fintype.card_le_of_injective y inj
  rw [Fintype.card_coe] at cy
  have cs := card_add_card_compl s
  have pos : sᶜ.Nonempty := card_pos.mp (by omega)
  have le : (s.card : ℝ) ≤ sᶜ.card := Nat.cast_le.mpr (by omega)
  have row (i : ι) : ∃ u : P → ℝ,
      (i ∈ s → -H ≤ ∑ p ∈ S, u p) ∧ (i ∉ s → H < ∑ p ∈ S, u p) ∧
      ∀ p ∈ S, (∀ j, (v p).filter.high (u p) (B i j)) ∨
        (i ∉ s ∧ ∃ a, carrier A a ∧ ∀ j, (v p).filter.high (u p) (B i j - a j)) := by
    by_cases h : i ∈ s
    · obtain ⟨j,e⟩ := ok.1 i h
      obtain ⟨u,k,r⟩ := anchors j
      exact ⟨u,fun _ => k,fun z => False.elim (z h),fun p b => .inl (e ▸ r _ b)⟩
    · obtain ⟨u,k,r⟩ := targets _ (ok.2 i h)
      exact ⟨u,fun z => False.elim (h z),fun _ => k,fun p b =>
        (r p b).imp id (fun g => ⟨h,g⟩)⟩
  choose u l r e using row
  have gain : 0 < ∑ i, ∑ p ∈ S, u i p := by
    have h₁ := sum_le_sum (s:=s) (fun i hi => l i hi)
    have h₂ := sum_lt_sum_of_nonempty pos (fun i hi => r i (mem_compl.mp hi))
    rw [sum_const,nsmul_eq_mul] at h₁ h₂
    rw [←sum_add_sum_compl s]
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right le hn]
  have bound (p) (hp : p ∈ S) : (∑ i, u i p) ≤ (v p).ord B.det := by
    let T := univ.filter (fun i => ¬∀ j, (v p).filter.high (u i p) (B i j))
    have useA (i) (hi : i ∈ T) := (e i p hp).resolve_left (mem_filter.mp hi).2
    have rule (i) : ∃ a, i ∈ T → carrier A a ∧
        ∀ j, (v p).filter.high (u i p) (B i j - a j) := by
      by_cases h : i ∈ T
      · exact (useA i h).2.imp fun _ t _ => t
      · exact ⟨0,fun k => False.elim (h k)⟩
    choose g hg using rule
    have localPay (i j) :
        (v p).filter.high (u i p) (eraseRows B g T i j) := by
      by_cases z : i ∈ T
      · simp only [eraseRows,of_apply,if_pos z,Pi.sub_apply]
        exact (hg i z).2 j
      · simp only [eraseRows,of_apply,if_neg z]
        exact (not_not.mp fun q => z (mem_filter.mpr ⟨mem_univ _,q⟩)) j
    have x := det_fee (v p) _ _ localPay
    have big' := fun t gt => extend A V t (big t gt)
    have ok' : valid (carrier A) V s B := ⟨fun i hi => Submodule.subset_span (ok.1 i hi),ok.2⟩
    rw [erased _ _ _ _ big' g T (fun i h => (hg i h).1) B ok' le_rfl
      (fun i h => (useA i h).1)] at x
    exact Or.resolve_left x hb
  rw [sum_comm] at gain
  exact gain.not_ge ((sum_le_sum bound).trans (formula ok hb))

end
end Erdos104D1
#print axioms Erdos104D1.impossibleSpan
