import LabelSupportRiesz

/-! §7. The coefficient of degree one in the unnormalized discrete product
with local amplitudes s u_j. The corresponding real parameter in the
normalized Riesz product is t = 2s/(1+s²). -/
noncomputable section
namespace Trinomial.LabelSupport
open Finset
open scoped ComplexConjugate Classical
variable {I G : Type} [Fintype I] [DecidableEq I] [AddCommGroup G]
  {g : I → G} {x : I → ℂ} {w : ℝ}

lemma linear_position (hg : Function.Injective g) (i : I) (A B : Finset I) :
    (A.card + B.card = 1 ∧ generator g i + (∑ k ∈ B, generator g k) =
      ∑ k ∈ A, generator g k) ↔ A = {i} ∧ B = ∅ := by
  constructor
  · rintro ⟨hs,he⟩
    obtain ⟨D,hD⟩ := degree_map g
    have hc := congrArg D he
    simp only [map_add,map_sum,hD,sum_const,nsmul_eq_mul,mul_one] at hc
    have h0 : B = ∅ := card_eq_zero.mp (by omega)
    obtain ⟨j,hj⟩ := card_eq_one.mp (show A.card = 1 by omega)
    simp only [h0,hj,sum_empty,sum_singleton,add_zero] at he
    rw [hj,h0,(generator_inj hg) he]
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    simp

def linearPart (g : I → G) (x u : I → ℂ) (S : Finset I) :=
  ∑ i, ∑ A ∈ S.powerset, ∑ B ∈ S.powerset,
    if A.card + B.card = 1 ∧ generator g i + (∑ k ∈ B, generator g k) =
        ∑ k ∈ A, generator g k then x i * (∏ k ∈ B, u k) * conj (∏ k ∈ A, u k) else 0

theorem linear_part_formula (hg : Function.Injective g) (x u : I → ℂ) (S : Finset I) :
    linearPart g x u S = ∑ i ∈ S, x i * conj (u i) := by
  have hs : (∑ i ∈ S, x i * conj (u i)) = ∑ i, if i ∈ S then x i * conj (u i) else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [linearPart,hs]
  simp only [linear_position hg]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · rw [sum_eq_single_of_mem {i} (by simpa using hi)]
    · simp [hi]
    · intro A _ h
      simp [h]
  · rw [if_neg hi]
    apply sum_eq_zero
    intro A hA
    have h : A ≠ {i} := by rintro rfl; exact hi (by simpa using hA)
    simp [h]

def phase (x : I → ℂ) (i : I) := x i / (‖x i‖:ℂ)

theorem aligned_linear_part (hg : Function.Injective g) (S : Finset I) :
    linearPart g x (phase x) S = ((∑ i ∈ S, ‖x i‖ : ℝ):ℂ) := by
  rw [linear_part_formula hg,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [phase,map_div₀,Complex.conj_ofReal,← mul_div_assoc,Complex.mul_conj']
  by_cases h : (‖x i‖:ℂ) = 0
  · rw [h]; norm_num
  · field_simp

theorem linear_lower (hg : Function.Injective g) (hx : ∀ i, 1 ≤ ‖x i‖) (S : Finset I) :
    (S.card:ℝ) ≤ (linearPart g x (phase x) S).re := by
  rw [aligned_linear_part hg,Complex.ofReal_re]
  simpa using sum_le_sum (s:=S) (fun i _ => hx i)

#print axioms linear_lower
end Trinomial.LabelSupport
