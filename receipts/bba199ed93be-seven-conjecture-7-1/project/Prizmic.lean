import GraphCore
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Counterexamples to both clauses of Prizmic's Conjecture 35.

The edge list representation, connectivity certificate and checks of all
eleven concrete examples are in GraphCore. The statements in this file
use the real, unrounded diminished Sombor index. The lower bounds for
the corrected minima in the paper are separate results.
-/

noncomputable section
namespace Prizmic

def weight (a b : ℕ) : ℝ :=
  Real.sqrt ((a:ℝ)^2 + (b:ℝ)^2) / ((a:ℝ) + (b:ℝ))

def g (a b : ℕ) : ℝ := weight a b - 1 / Real.sqrt 2

def dso (E : Edges) : ℝ :=
  ((ends E).map fun p => weight p.1 p.2).sum

def predicted (m R : ℕ) : ℝ :=
  (m:ℝ) / Real.sqrt 2 + 2 * g (R-1) (R+1)

def IsMinimum (n m : ℕ) (value : ℝ) : Prop :=
  (∀ E, Valid n m E → value ≤ dso E) ∧ (∃ E, Valid n m E ∧ dso E = value)

/-- The value asserted by the even clause, without its additional description
of equality, and the value asserted by the odd clause. -/
def EvenFormula : Prop :=
  ∀ n m r s, EvenRange n m r s → IsMinimum n m (predicted m r)

def OddFormula : Prop :=
  ∀ n m r s, OddRange n m r s → IsMinimum n m (predicted m (r+1))

theorem weight_diag (d : ℕ) (hd : 0 < d) :
    weight d d = 1 / Real.sqrt 2 := by
  have hx : 0 < (d:ℝ) := by exact_mod_cast hd
  unfold weight
  have hr : Real.sqrt ((d:ℝ)^2 + (d:ℝ)^2) = (d:ℝ) * Real.sqrt 2 := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  rw [hr]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [mul_assoc, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem sum_by_tally (R : ℕ) (es : List (ℕ × ℕ)) (a b : ℕ)
    (h : tally R es = (a,b,0)) :
    (es.map fun p => weight p.1 p.2).sum =
      (es.length:ℝ) / Real.sqrt 2 + (a:ℝ) * g (R-1) R + (b:ℝ) * g R (R+1) := by
  induction es generalizing a b with
  | nil =>
    simp [tally] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | cons p es ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨i,j,k,ht⟩ : ∃ i j k, tally R es = (i,j,k) :=
      ⟨_,_,_,rfl⟩
    rw [tally, ht] at h
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    split at h
    · next hxy =>
        obtain ⟨rfl, hx⟩ := hxy
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        rw [weight_diag _ hx, ih _ _ ht]
        ring
    · split at h
      · next hxy =>
          obtain ⟨rfl, rfl⟩ := hxy
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl,rfl,rfl⟩ := h
          rw [ih _ _ ht, Nat.cast_add, Nat.cast_one]
          unfold g
          ring
      · split at h
        · next hxy =>
            obtain ⟨rfl, rfl⟩ := hxy
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl,rfl,rfl⟩ := h
            rw [ih _ _ ht, Nat.cast_add, Nat.cast_one]
            unfold g
            ring
        · simp at h

theorem dso_by_tally {E : Edges} {n m R a b : ℕ}
    (hv : Valid n m E) (ht : tally R (ends E) = (a,b,0)) :
    dso E = (m:ℝ) / Real.sqrt 2 + (a:ℝ) * g (R-1) R + (b:ℝ) * g R (R+1) := by
  have hlen : (ends E).length = m := by rw [ends, List.length_map, hv.1]
  unfold dso
  rw [sum_by_tally R _ _ _ ht, hlen]

/- All numerical bounds are exact rational comparisons after squaring. -/

private theorem baseline : (707106:ℝ)/1000000 ≤ 1 / Real.sqrt 2 := by
  have he : Real.sqrt (1/2) = 1 / Real.sqrt 2 := by
    rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1), Real.sqrt_one]
  rw [← he]
  exact Real.le_sqrt_of_sq_le (by norm_num)

private theorem up56 : weight 5 6 ≤ (710023:ℝ)/1000000 := by
  unfold weight
  apply (div_le_iff₀ (by norm_num)).mpr
  exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)

private theorem up67 : weight 6 7 ≤ (709196:ℝ)/1000000 := by
  unfold weight
  apply (div_le_iff₀ (by norm_num)).mpr
  exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)

private theorem lo57 : (716860:ℝ)/1000000 ≤ weight 5 7 := by
  unfold weight
  apply (le_div_iff₀ (by norm_num)).mpr
  exact Real.le_sqrt_of_sq_le (by norm_num)

private theorem up78 : weight 7 8 ≤ (708677:ℝ)/1000000 := by
  unfold weight
  apply (div_le_iff₀ (by norm_num)).mpr
  exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)

private theorem up89 : weight 8 9 ≤ (708330:ℝ)/1000000 := by
  unfold weight
  apply (div_le_iff₀ (by norm_num)).mpr
  exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)

private theorem lo79 : (712609:ℝ)/1000000 ≤ weight 7 9 := by
  unfold weight
  apply (le_div_iff₀ (by norm_num)).mpr
  exact Real.le_sqrt_of_sq_le (by norm_num)

theorem A_better : 5 * g 5 6 + 1 * g 6 7 < 2 * g 5 7 := by
  unfold g
  linarith only [up56, up67, lo57, baseline]

theorem B_better : 1 * g 5 6 + 7 * g 6 7 < 2 * g 5 7 := by
  unfold g
  linarith only [up56, up67, lo57, baseline]

theorem C_better : 2 * g 7 8 + 6 * g 8 9 < 2 * g 7 9 := by
  unfold g
  linarith only [up78, up89, lo79, baseline]

theorem smaller {E : Edges} {n m R a b : ℕ}
    (hv : Valid n m E) (ht : tally R (ends E) = (a,b,0))
    (hlt : (a:ℝ) * g (R-1) R + (b:ℝ) * g R (R+1) < 2 * g (R-1) (R+1)) :
    dso E < predicted m R := by
  rw [dso_by_tally hv ht, add_assoc, predicted]
  exact add_lt_add_right hlt _


/-- The three explicit alternatives to the predicted value. -/
def alternative (m R a b : ℕ) : ℝ :=
  (m:ℝ) / Real.sqrt 2 + (a:ℝ) * g (R-1) R + (b:ℝ) * g R (R+1)

/-- The witness is connected and simple, and attains the stated smaller value. -/
def Example (n m R a b : ℕ) (E : Edges) : Prop :=
  Valid n m E ∧ dso E = alternative m R a b ∧ dso E < predicted m R

theorem case_A {E n m} (hv : Valid n m E) (ht : tally 6 (ends E) = (5,1,0)) :
    Example n m 6 5 1 E := by
  refine ⟨hv, dso_by_tally hv ht, smaller hv ht ?_⟩
  norm_num only [Nat.cast_ofNat, Nat.cast_one]
  exact A_better

theorem case_B {E n m} (hv : Valid n m E) (ht : tally 6 (ends E) = (1,7,0)) :
    Example n m 6 1 7 E := by
  refine ⟨hv, dso_by_tally hv ht, smaller hv ht ?_⟩
  norm_num only [Nat.cast_ofNat, Nat.cast_one]
  exact B_better

theorem case_C {E n m} (hv : Valid n m E) (ht : tally 8 (ends E) = (2,6,0)) :
    Example n m 8 2 6 E := by
  refine ⟨hv, dso_by_tally hv ht, smaller hv ht ?_⟩
  norm_num only [Nat.cast_ofNat]
  exact C_better

theorem g20_62_result :
    EvenRange 20 62 6 4 ∧ Example 20 62 6 5 1 g20_62 :=
  ⟨g20_62_domain, case_A g20_62_valid g20_62_counts⟩

theorem g22_69_result :
    EvenRange 22 69 6 6 ∧ Example 22 69 6 5 1 g22_69 :=
  ⟨g22_69_domain, case_A g22_69_valid g22_69_counts⟩

theorem g22_65_result :
    OddRange 22 65 5 20 ∧ Example 22 65 6 1 7 g22_65 :=
  ⟨g22_65_domain, case_B g22_65_valid g22_65_counts⟩

theorem g24_70_result :
    OddRange 24 70 5 20 ∧ Example 24 70 6 1 7 g24_70 :=
  ⟨g24_70_domain, case_B g24_70_valid g24_70_counts⟩

theorem g26_105_result :
    EvenRange 26 105 8 2 ∧ Example 26 105 8 2 6 g26_105 :=
  ⟨g26_105_domain, case_C g26_105_valid g26_105_counts⟩

theorem g28_114_result :
    EvenRange 28 114 8 4 ∧ Example 28 114 8 2 6 g28_114 :=
  ⟨g28_114_domain, case_C g28_114_valid g28_114_counts⟩

theorem g30_123_result :
    EvenRange 30 123 8 6 ∧ Example 30 123 8 2 6 g30_123 :=
  ⟨g30_123_domain, case_C g30_123_valid g30_123_counts⟩

theorem g32_132_result :
    EvenRange 32 132 8 8 ∧ Example 32 132 8 2 6 g32_132 :=
  ⟨g32_132_domain, case_C g32_132_valid g32_132_counts⟩

theorem g30_119_result :
    OddRange 30 119 7 28 ∧ Example 30 119 8 2 6 g30_119 :=
  ⟨g30_119_domain, case_C g30_119_valid g30_119_counts⟩

theorem g32_126_result :
    OddRange 32 126 7 28 ∧ Example 32 126 8 2 6 g32_126 :=
  ⟨g32_126_domain, case_C g32_126_valid g32_126_counts⟩

theorem g34_133_result :
    OddRange 34 133 7 28 ∧ Example 34 133 8 2 6 g34_133 :=
  ⟨g34_133_domain, case_C g34_133_valid g34_133_counts⟩

theorem eleven_witnesses :
    (EvenRange 20 62 6 4 ∧ Example 20 62 6 5 1 g20_62) ∧
    (EvenRange 22 69 6 6 ∧ Example 22 69 6 5 1 g22_69) ∧
    (OddRange 22 65 5 20 ∧ Example 22 65 6 1 7 g22_65) ∧
    (OddRange 24 70 5 20 ∧ Example 24 70 6 1 7 g24_70) ∧
    (EvenRange 26 105 8 2 ∧ Example 26 105 8 2 6 g26_105) ∧
    (EvenRange 28 114 8 4 ∧ Example 28 114 8 2 6 g28_114) ∧
    (EvenRange 30 123 8 6 ∧ Example 30 123 8 2 6 g30_123) ∧
    (EvenRange 32 132 8 8 ∧ Example 32 132 8 2 6 g32_132) ∧
    (OddRange 30 119 7 28 ∧ Example 30 119 8 2 6 g30_119) ∧
    (OddRange 32 126 7 28 ∧ Example 32 126 8 2 6 g32_126) ∧
    (OddRange 34 133 7 28 ∧ Example 34 133 8 2 6 g34_133) :=
  ⟨g20_62_result, g22_69_result, g22_65_result, g24_70_result, g26_105_result, g28_114_result,
   g30_123_result, g32_132_result, g30_119_result, g32_126_result, g34_133_result⟩

theorem refute_even : ¬ EvenFormula := by
  intro h
  exact (not_lt_of_ge ((h 20 62 6 4 g20_62_domain).1 g20_62 g20_62_valid))
    g20_62_result.2.2.2

theorem refute_odd : ¬ OddFormula := by
  intro h
  exact (not_lt_of_ge ((h 22 65 5 20 g22_65_domain).1 g22_65 g22_65_valid))
    g22_65_result.2.2.2

/-- Both predicted minimum formulas fail for finite connected simple graphs. -/
theorem both_clauses_false : ¬ EvenFormula ∧ ¬ OddFormula :=
  ⟨refute_even, refute_odd⟩

end Prizmic
end

#print axioms Prizmic.both_clauses_false
#print axioms Prizmic.eleven_witnesses
