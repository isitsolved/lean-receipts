import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace TanTail
open Filter Finset
open scoped Topology ContDiff
noncomputable section
theorem recip_positive (F : ℝ → ℝ) (R : ℝ) (hd : ∀ m : ℕ, ContDiffOn ℝ m F (Set.Ioo (-R) R))
    (hp : ∀ x : ℝ, |x| < R → 0 < F x)
    (hn : ∀ m : ℕ, 0 < m → ∀ x : ℝ, 0 < x → x < R → iteratedDeriv m F x < 0)
    (m : ℕ) (x : ℝ) (hx : 0 < x) (hx' : x < R) :
    0 < iteratedDeriv m (fun t => (F t)⁻¹) x := by
  have hx₀ : x ∈ Set.Ioo (-R) R := ⟨by linarith,hx'⟩
  have hF := hp x (abs_lt.mpr hx₀)
  let G := fun t => (F t)⁻¹
  change 0 < iteratedDeriv m G x
  have eq : (fun t => G t * F t) =ᶠ[𝓝 x] (fun _ => (1:ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx₀] with t ht
    exact inv_mul_cancel₀ (hp t (abs_lt.mpr ht)).ne'
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | m
    · simpa [G] using inv_pos.mpr hF
    have hf := (hd (m+1)).contDiffAt (isOpen_Ioo.mem_nhds hx₀)
    have hg : ContDiffAt ℝ (↑(m+1 : ℕ)) G x := hf.inv hF.ne'
    have h := eq.iteratedDeriv_eq (m+1)
    rw [iteratedDeriv_fun_mul hg hf,sum_range_succ,Nat.choose_self,Nat.cast_one,one_mul,
      Nat.sub_self,iteratedDeriv_zero] at h
    have hz : iteratedDeriv (m+1) (fun _ : ℝ => (1:ℝ)) x = 0 := by simp [iteratedDeriv_const]
    rw [hz] at h
    have hneg : (∑ i ∈ range (m+1), ((m+1).choose i:ℝ) * iteratedDeriv i G x *
        iteratedDeriv (m+1-i) F x) < 0 := by
      apply sum_neg
      · intro i hi
        have hi' := mem_range.mp hi
        exact mul_neg_of_pos_of_neg (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hi'.le))
          (ih i hi')) (hn _ (by omega) x hx hx')
      · exact ⟨0,mem_range.mpr (by omega)⟩
    exact pos_of_mul_pos_left (show 0 < iteratedDeriv (m+1) G x * F x by linarith) hF.le
end
end TanTail
#print axioms TanTail.recip_positive
