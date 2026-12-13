import CapAuxX101
namespace CapAuxRoot101
open Filter Classical
noncomputable section

open CapScaleVal101 CapVal101 CapAD101 Finset Polynomial
set_option maxHeartbeats 900000
variable {F ω:Type} [Field F] {v:ω→Place F} {n:ℕ} {x:F} {c:ℕ→F}

def Root (n:ℕ) (c:ℕ→F) (x:F) := x^n=∑ i∈range n,c i*x^i

theorem root_at (w:Place F) (h:Root n c x) : debt w x ≤ ∑ i∈range n,debt w (c i) := by
  by_cases hx:x=0
  · simp [hx,debt]
  let z := ∑ i∈range n,debt w (c i)
  by_contra! hlt
  have hz : (w.ord x) < -(z:ℤ) := by
    simp only [debt,if_neg hx,pole] at hlt
    dsimp [z,debt,pole]
    omega
  let B : ℤ := (n:ℤ)*w.ord x+1
  have sub (s:Finset ℕ) (hs:s⊆range n) :
      At w (∑ i∈s,c i*x^i) B := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty]; exact At.zero _ _
    | @insert i s hi ih =>
      rw [sum_insert hi]
      have hm := hs (mem_insert_self _ _)
      apply At.add _ (ih (insert_subset_iff.mp hs).2)
      apply ((debt_at w (c i)).mul (at_pow w x i (Or.inr le_rfl))).lower
      have hd : debt w (c i)≤z := single_le_sum (f:=fun j => debt w (c j)) (fun _ _=>Nat.zero_le _) hm
      have ih' : (i:ℤ)+1 ≤ n := by have := mem_range.mp hm;omega
      have hom := mul_le_mul_of_nonpos_right ih' (show w.ord x≤0 by omega)
      dsimp [B]
      linarith
  have comp := sub _ (Subset.refl _)
  rw [←h] at comp
  have hb := comp.resolve_left (pow_ne_zero n hx)
  rw [(power_exact w x n hx).2] at hb
  dsimp [B] at hb
  omega

theorem root_height (d:Divisors v) (h:Root n c x) :
    sizeH d x ≤ ∑ i∈range n,sizeH d (c i) := by
  unfold sizeH mass
  rw [← List.sum_toFinset _ (d.nd x)]
  apply le_trans (sum_le_sum (fun _ _ => root_at _ h))
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [List.sum_toFinset _ (d.nd x)]
  exact debt_le d (d.nd x) (c i)

theorem exists_root [IsAlgClosed F] (hn:0<n) (c:ℕ→F) : ∃x:F, Root n c x := by
  let p:F[X] := ∑ i∈range n,C (c i) * X^i
  have low : p.degree < n := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (by simp)).mpr ?_)
    intro i hi
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast mem_range.mp hi)
  have pos : (X^n-p).degree ≠ 0 := by
    rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]),degree_X_pow]
    exact_mod_cast hn.ne'
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root _ pos
  refine ⟨x,?_⟩
  rw [IsRoot.def,eval_sub,eval_pow,eval_X] at hx
  simpa [Root,p,eval_finsetSum] using sub_eq_zero.mp hx


end
end CapAuxRoot101
#print axioms CapAuxRoot101.root_at
#print axioms CapAuxRoot101.root_height
#print axioms CapAuxRoot101.exists_root
