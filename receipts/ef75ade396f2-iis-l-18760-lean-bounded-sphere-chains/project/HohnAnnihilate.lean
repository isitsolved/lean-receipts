import HohnHitting
import HohnDenominator

namespace HohnChains
open Finset

def commonSelectorSpan {I : Type*} (A : I → Fin 4 → FrameSpace) : Submodule ℚ FrameSpace :=
  ⨅ s : I → Fin 4, Submodule.span ℚ (Set.range fun i => A i (s i))

def evalLinear (x : FrameSpace) : FrameSpace →ₗ[ℚ] ℚ where
  toFun v := ∑ j, v j*x j
  map_add' u v := by simp [add_mul, sum_add_distrib]
  map_smul' a v := by simp [mul_assoc, mul_sum]

private theorem denom_gap {z : ℚ} (hn : z≠0) {D : ℕ} (hp : 0<D) (hd : z.den ∣ D) :
    1 ≤ |z| *(D:ℚ) := by
  have hnum : (1:ℤ) ≤ |z.num| := by
    have h := abs_pos.mpr (Rat.num_ne_zero.mpr hn)
    omega
  have hzden : (z.den:ℚ)≠0 := by exact_mod_cast z.den_ne_zero
  have heq := (div_eq_iff hzden).mp z.num_div_den
  have ha := congrArg abs heq
  have hdenabs : |(z.den:ℚ)| = (z.den:ℚ) := abs_of_nonneg (Nat.cast_nonneg _)
  rw [abs_mul,hdenabs] at ha
  have h1 : (1:ℚ) ≤ |(z.num:ℚ)| := by exact_mod_cast hnum
  rw [ha] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_of_dvd hp hd) (abs_nonneg _))

private theorem eval_small (v x : FrameSpace) (M : ℕ) (hx : ∀ j, |x j| *(M:ℚ) ≤ 1) :
    |evalLinear x v| *(M:ℚ) ≤ ∑ j, |v j| := by
  change |∑ j, v j*x j| *(M:ℚ) ≤ _
  calc
    _ ≤ (∑ j, |v j*x j|)*(M:ℚ) :=
      mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
    _ = ∑ j, |v j| *(|x j| *(M:ℚ)) := by simp [sum_mul,abs_mul,mul_assoc]
    _ ≤ ∑ j, |v j| := sum_le_sum (fun j _ => by
      simpa using mul_le_mul_of_nonneg_left (hx j) (abs_nonneg (v j)))

private theorem annihilate_row {I : Type*} [Fintype I] (A : I → Fin 4 → FrameSpace)
    (v : FrameSpace) (hv : v∈commonSelectorSpan A) :
    ∃ M : ℕ, ∀ (r : I → Fin 4 → ℕ) (x : FrameSpace),
      (∀ i p, Nat.Prime p → ∃ t, ¬p ∣ r i t) →
      (∀ i t, (∑ j, A i t j*x j) = 1 / r i t) →
      (∀ j, |x j| *(M:ℚ) ≤ 1) → evalLinear x v = 0 := by
  classical
  have hspan (s : I → Fin 4) : ∃ c : I → ℚ, ∀ j, v j = ∑ i, c i*A i (s i) j := by
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp (((Submodule.mem_iInf _).mp hv) s)
    exact ⟨c, fun j => by simpa [Finset.sum_apply,Pi.smul_apply] using congrFun hc.symm j⟩
  obtain ⟨D,hD,den⟩ := HohnDenominator.linear_form_bound A v hspan
  obtain ⟨M,hM⟩ := exists_nat_gt ((∑ j, |v j|)*(D:ℚ))
  refine ⟨M, fun r x prim vals small => ?_⟩
  by_contra hn
  have hd := denom_gap hn hD (den r x prim vals)
  have hs := eval_small v x M small
  have hbound : (M:ℚ) ≤ (∑ j, |v j|)*(D:ℚ) := calc
    _ = 1*(M:ℚ) := by ring
    _ ≤ (|evalLinear x v| *(D:ℚ))*(M:ℚ) := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)
    _ = (|evalLinear x v| *(M:ℚ))*(D:ℚ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)
  exact (not_lt_of_ge hbound) hM

/-- Every common selector-span row vanishes on sufficiently small seed curvatures. -/
theorem common_span_annihilates {I : Type*} [Fintype I] (A : I → Fin 4 → FrameSpace) :
    ∃ M : ℕ, ∀ (r : I → Fin 4 → ℕ) (x : FrameSpace),
      (∀ i p, Nat.Prime p → ∃ t, ¬p ∣ r i t) →
      (∀ i t, (∑ j, A i t j*x j) = 1 / r i t) →
      (∀ j, |x j| *(M:ℚ) ≤ 1) → ∀ v∈commonSelectorSpan A, (∑ j, v j*x j)=0 := by
  classical
  let K := commonSelectorSpan A
  let b := Module.finBasis ℚ K
  choose m hm using fun i => annihilate_row A (b i).val (b i).property
  let M := univ.sup m
  refine ⟨M, fun r x prim vals small v hv => ?_⟩
  have vanish (i) : evalLinear x (b i) = 0 := by
    apply hm i r x prim vals
    intro j
    apply LE.le.trans _ (small j)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (le_sup (s := univ) (f := m) (mem_univ i))) (abs_nonneg _)
  have zero : (evalLinear x).comp K.subtype = 0 := by
    exact b.ext (fun i => vanish i)
  exact congrArg (fun f : K →ₗ[ℚ] ℚ => f ⟨v,hv⟩) zero

/-- Specialization to x(j)=1/seed(j), with every initial radius larger than M. -/
theorem large_seeds_annihilate {I : Type*} [Fintype I] (A : I → Fin 4 → FrameSpace) :
    ∃ M : ℕ, ∀ (r : I → Fin 4 → ℕ) (seed : Fin 4 → ℕ),
      (∀ i p, Nat.Prime p → ∃ t, ¬p ∣ r i t) →
      (∀ i t, (∑ j, A i t j*(1/(seed j : ℚ))) = 1 / r i t) →
      (∀ j, M<seed j) → ∀ v∈commonSelectorSpan A, (∑ j, v j*(1/(seed j : ℚ)))=0 := by
  obtain ⟨M,good⟩ := common_span_annihilates A
  refine ⟨M, fun r seed prim vals large => good r _ prim vals ?_⟩
  intro j
  have h : (0:ℚ)<seed j := by exact_mod_cast (show 0<seed j by have := large j; omega)
  have hM : (M:ℚ) ≤ seed j := by exact_mod_cast (large j).le
  rw [abs_of_nonneg (by positivity),one_div,mul_comm,←div_eq_mul_inv]
  exact (div_le_one h).mpr hM

#print axioms large_seeds_annihilate
end HohnChains
