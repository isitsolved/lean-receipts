import LabelSupport
import Mathlib.Analysis.Complex.Basic

/-! §7. Evaluating the lifted autocorrelation at a character, with no
assumption that the auxiliary group is finite. -/
noncomputable section
namespace Trinomial.LabelSupport
open Finset
open scoped ComplexConjugate Classical
variable {I G : Type} [Fintype I] [AddCommGroup G]
  {g : I → G} {x : I → ℂ} {w : ℝ}

def autocorr (x : I → ℂ) (i j : I) := x i * conj (x j)

theorem evaluate_flat {c : I → I → ℂ} {W : ℂ} (hf : flat g c W)
    (f : G → ℂ) : (∑ i, ∑ j, c i j * f (g i - g j)) = W * f 0 := by
  let D := insert (0:G) (univ.image (fun a : I × I => g a.1 - g a.2))
  have h0 : (0:G) ∈ D := mem_insert_self _ _
  have hd (i j : I) : g i - g j ∈ D :=
    mem_insert_of_mem (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)
  calc
    _ = ∑ i, ∑ j, ∑ z ∈ D, (if g i - g j = z then c i j else 0) * f z := by
      simp [ite_mul,hd]
    _ = ∑ z ∈ D, (∑ i, ∑ j, if g i - g j = z then c i j else 0) * f z := by
      simp only [sum_mul]
      rw [sum_comm (s:=D)]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = W * f 0 := by unfold flat at hf; simp [hf,ite_mul,h0]

theorem constant_modulus (hf : flat g (autocorr x) (w:ℂ))
    (χ : G → ℂ) (h0 : χ 0 = 1) (hχ : ∀ a b, χ (a-b) = χ a * conj (χ b)) :
    ‖∑ i, x i * χ (g i)‖^2 = w := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,← Complex.mul_conj',map_sum,sum_mul]
  have he := evaluate_flat hf χ
  rw [h0,mul_one] at he
  rw [← he]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [map_mul,hχ,autocorr]
  ring

theorem lifted_modulus [DecidableEq I] [Nonempty I]
    (hf : flat g (autocorr x) (w:ℂ)) (χ : Universal g → ℂ) (h0 : χ 0 = 1)
    (hχ : ∀ a b, χ (a-b) = χ a * conj (χ b)) :
    ‖∑ i, x i * χ (generator g i)‖^2 = w :=
  constant_modulus (flat_lift hf) χ h0 hχ

theorem energy_at_zero (hg : Function.Injective g)
    (hf : flat g (autocorr x) (w:ℂ)) : (∑ i, ‖x i‖^2) = w := by
  apply Complex.ofReal_injective
  simpa [sub_eq_zero,hg.eq_iff,autocorr,Complex.mul_conj'] using hf 0

theorem support_bounds (hg : Function.Injective g)
    (hf : flat g (autocorr x) (w:ℂ)) (hx : ∀ i, 1 ≤ ‖x i‖) :
    (Fintype.card I : ℝ) ≤ ∑ i, ‖x i‖ ∧ (∑ i, ‖x i‖) ≤ w := by
  constructor
  · simpa using sum_le_sum (s:=univ) (fun i _ => hx i)
  · rw [← energy_at_zero hg hf]
    apply sum_le_sum
    intro i _
    nlinarith [hx i]

#print axioms lifted_modulus
#print axioms support_bounds
end Trinomial.LabelSupport
