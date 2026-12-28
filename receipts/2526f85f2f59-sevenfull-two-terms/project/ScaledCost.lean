import Crossing
import TwoClass

/-!
The normalized edge cost and both rational bounds in Section 2.
The total cost of any candidate attaining or improving the predicted
value is at most one, without restricting the set of degrees.
-/
noncomputable section
namespace Prizmic

def cost (R a b : ℕ) : ℝ := (R:ℝ)^2 * (Real.sqrt 2 * g a b)

theorem cost_nonneg (R : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ cost R a b :=
  mul_nonneg (sq_nonneg _) (mul_nonneg (Real.sqrt_nonneg 2)
    (sub_nonneg.mpr (weight_min _ _ ha hb)))

theorem cost_symm (R a b : ℕ) : cost R a b = cost R b a := by
  unfold cost g
  rw [weight_symm]

private theorem edge_identity (a b : ℕ) (ha : 0 < a) :
    let u := Real.sqrt 2 * g a b
    (u^2 + 2*u) * ((a:ℝ)+b)^2 = ((b:ℝ)-a)^2 := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hp : Real.sqrt 2 ≠ 0 := by positivity
  have h₁ : (Real.sqrt 2 * g a b + 1) * ((a:ℝ)+b) =
      Real.sqrt 2 * Real.sqrt ((a:ℝ)^2 + (b:ℝ)^2) := by
    unfold g weight
    rw [mul_sub, mul_one_div, div_self hp, sub_add_cancel, mul_assoc,
      div_mul_cancel₀ _ (by positivity)]
  have h₂ := congrArg (fun x : ℝ => x^2) h₁
  dsimp only at h₂ ⊢
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h₂
  linarith only [h₂]

theorem cost_bounds (R : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    2 * (R:ℝ)^2 * ((b:ℝ)-a)^2 / (4*((a:ℝ)+b)^2 + ((b:ℝ)-a)^2) ≤ cost R a b ∧
    cost R a b ≤ (R:ℝ)^2 * ((b:ℝ)-a)^2 / (2*((a:ℝ)+b)^2) := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hu : 0 ≤ Real.sqrt 2 * g a b :=
    mul_nonneg (Real.sqrt_nonneg 2) (sub_nonneg.mpr (weight_min _ _ ha hb))
  have h := edge_identity a b ha
  dsimp only at h
  unfold cost
  constructor
  · apply (div_le_iff₀ (by positivity)).mpr
    rw [← h]
    linarith only [mul_nonneg (mul_nonneg (sq_nonneg (R:ℝ)) (pow_nonneg hu 3))
      (sq_nonneg ((a:ℝ)+b))]
  · apply (le_div_iff₀ (by positivity)).mpr
    rw [← h]
    linarith only [mul_nonneg (mul_nonneg (sq_nonneg (R:ℝ))
      (sq_nonneg (Real.sqrt 2 * g a b))) (sq_nonneg ((a:ℝ)+b))]

theorem predicted_cost {R : ℕ} (hR : 2 ≤ R) :
    2 * cost R (R-1) (R+1) ≤ 1 := by
  have h₁ := (cost_bounds R (a:=R-1) (b:=R+1) (by omega) (by omega)).2
  have h₂ : (0:ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  refine le_trans (mul_le_mul_of_nonneg_left h₁ (show (0:ℝ) ≤ 2 by norm_num)) ?_
  rw [Nat.cast_sub (by omega : 1 ≤ R), Nat.cast_add, Nat.cast_one, ← mul_div_assoc]
  rw [show (R:ℝ)-1+((R:ℝ)+1) = 2*R by ring]
  apply (div_le_iff₀ (by positivity)).mpr
  exact le_of_eq (by ring)

def totalCost (R : ℕ) (es : Edges) : ℝ :=
  (es.map fun p => cost R p.1 p.2).sum

theorem totalCost_formula (R : ℕ) (es : Edges) :
    totalCost R es = (R:ℝ)^2 * (Real.sqrt 2 *
      ((es.map fun p => weight p.1 p.2).sum - (es.length:ℝ) / Real.sqrt 2)) := by
  induction es with
  | nil => simp [totalCost]
  | cons p es ih =>
    simp only [totalCost, List.length_cons, List.map_cons, List.sum_cons,
      Nat.cast_add, Nat.cast_one] at ih ⊢
    rw [ih, add_div]
    unfold cost g
    ring

theorem totalCost_budget {R n m : ℕ} {E : Edges} (hR : 2 ≤ R)
    (hv : Valid n m E) (hc : dso E ≤ predicted m R) :
    totalCost R (ends E) ≤ 1 := by
  rw [totalCost_formula, show (ends E).length = m by simp [ends, hv.1]]
  refine le_trans ?_ (predicted_cost hR)
  change (R:ℝ)^2 * (Real.sqrt 2 * (dso E - (m:ℝ) / Real.sqrt 2)) ≤ _
  unfold predicted at hc
  have h : dso E - (m:ℝ) / Real.sqrt 2 ≤ 2 * g (R-1) (R+1) := by linarith only [hc]
  unfold cost
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg 2))
    (sq_nonneg (R:ℝ))).trans (le_of_eq (by ring))

theorem ends_positive {E : Edges} {p : Edge} (hp : p ∈ ends E) :
    0 < p.1 ∧ 0 < p.2 := by
  obtain ⟨⟨x,y⟩,hm,rfl⟩ := List.mem_map.mp hp
  constructor
  · exact List.length_pos_of_mem (a := (x,y)) (List.mem_filter.mpr ⟨hm,by simp⟩)
  · exact List.length_pos_of_mem (a := (x,y)) (List.mem_filter.mpr ⟨hm,by simp⟩)

theorem edge_budget {R n m : ℕ} {E : Edges} (hR : 2 ≤ R)
    (hv : Valid n m E) (hc : dso E ≤ predicted m R) {p : Edge} (hp : p ∈ ends E) :
    cost R p.1 p.2 ≤ 1 := by
  refine le_trans ?_ (totalCost_budget hR hv hc)
  have hpos : ∀ q ∈ ends E, 0 ≤ cost R q.1 q.2 :=
    fun _ h => cost_nonneg R (ends_positive h).1 (ends_positive h).2
  generalize ends E = es at hp hpos ⊢
  induction es with
  | nil => simp at hp
  | cons q es ih =>
    have hq := hpos q (by simp)
    have htail : ∀ x ∈ es, 0 ≤ cost R x.1 x.2 := fun x h => hpos x (by simp [h])
    rw [totalCost, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hp with h | h
    · subst p
      apply le_add_of_nonneg_right
      apply List.sum_nonneg
      intro u hu
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
      exact htail x hx
    · exact le_add_of_nonneg_of_le hq (ih h htail)

end Prizmic
end

#print axioms Prizmic.cost_bounds
#print axioms Prizmic.totalCost_budget
#print axioms Prizmic.edge_budget
