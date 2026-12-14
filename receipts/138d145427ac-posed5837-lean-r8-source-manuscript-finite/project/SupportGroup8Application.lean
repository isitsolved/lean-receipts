import SupportGroup8Factor
import RieszOrder8Period

/-! §7. Instantiate the support estimate with the actual twisted
coefficients of the transformed factors. The period is a gcd of integer
differences, so the analytic endpoint is independent of characters. -/
noncomputable section
namespace Trinomial.LabelSupport
open Polynomial Real
variable {A B : ℤ[X]} {E L Q : ℕ} {σ : ℤ} [NeZero L]

def coeffPeriod (L : ℕ) (U : ℤ[X]) : ℕ :=
  supportPeriod L (fun i : U.support => i.val)

lemma coeffPeriod_index (L : ℕ) [NeZero L] (U : ℤ[X]) :
    (differences (supportLabels L U)).index = coeffPeriod L U :=
  support_index_eq_period L _

theorem signedU_energy (hs : σ = 1 ∨ σ = -1) (he : 0 < E) (hq : 0 < Q)
    (hf : A * B = transformed L E Q σ) (ha : A.coeff 0 = 1 ∨ A.coeff 0 = -1) :
    let U := signedU L σ A B
    (∑ i, coeffWeight U i) = Q^2 ∧ U.support.card ≤ Q^2 := by
  intro U
  obtain ⟨_,ξ,_,hξ,h⟩ := signedU_flat hs he hq hf ha
  have hsum : (∑ i, coeffWeight U i) = Q^2 :=
    energy_total (labels_inj (signedU_degree L σ A B)) h (twist_norm hξ U)
  refine ⟨hsum,?_⟩
  rw [← hsum]
  simpa using Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => (show 1 ≤ coeffWeight U i from coeffWeight_pos U i))

theorem signedU_order (hs : σ = 1 ∨ σ = -1) (he : 0 < E) (hq : 0 < Q)
    (hf : A * B = transformed L E Q σ) (ha : A.coeff 0 = 1 ∨ A.coeff 0 = -1)
    (hc : Q.Coprime L) :
    log (↑(L / coeffPeriod L (signedU L σ A B)):ℝ) ≤
      48 * exp 1 * (Q:ℝ) * log (2*(Q:ℝ))^2 := by
  let U := signedU L σ A B
  obtain ⟨hu,ξ,_,hξ,h⟩ := signedU_flat hs he hq hf ha
  let _ : Nonempty U.support := Finset.nonempty_coe_sort.mpr (support_nonempty.mpr hu)
  have ht := support_log_square (labels_inj (signedU_degree L σ A B)) h (twist_norm hξ U)
    (coeffWeight_pos U) (by rw [ZMod.card]; exact hc.pow_left 2)
  have hcard : coeffPeriod L U * Nat.card (differences (supportLabels L U)) = L := by
    rw [← coeffPeriod_index,AddSubgroup.index_mul_card,Nat.card_eq_fintype_card,ZMod.card]
  have hp : 0 < coeffPeriod L U :=
    Nat.pos_of_mul_pos_right (hcard.symm ▸ NeZero.pos L)
  have hd : L / coeffPeriod L U = Nat.card (differences (supportLabels L U)) := by
    exact (congrArg (fun n => n / coeffPeriod L U) hcard.symm).trans
      (Nat.mul_div_cancel_left _ hp)
  rw [show L / coeffPeriod L (signedU L σ A B) = _ from hd]
  exact ht

theorem signedU_Q_lower (hs : σ = 1 ∨ σ = -1) (he : 0 < E) (hq : 0 < Q)
    (hf : A * B = transformed L E Q σ) (ha : A.coeff 0 = 1 ∨ A.coeff 0 = -1)
    (hc : Q.Coprime L) {M c C : ℝ}
    (hM : 0 < M) (hlog : 1 ≤ log M) (hc₀ : 0 < c) (hL : c*M ≤ log (L : ℝ))
    (hi : (coeffPeriod L (signedU L σ A B):ℝ) ≤ C*M) (hsize : 8*C ≤ c^2*M) :
    min 1 (c/(384*exp 1)) * M / (log M)^2 ≤ (Q:ℝ) := by
  let U := signedU L σ A B
  obtain ⟨hu,ξ,_,hξ,h⟩ := signedU_flat hs he hq hf ha
  let _ : Nonempty U.support := Finset.nonempty_coe_sort.mpr (support_nonempty.mpr hu)
  exact support_Q_lower (labels_inj (signedU_degree L σ A B)) h (twist_norm hξ U)
    (coeffWeight_pos U) (by rw [ZMod.card]; exact hc.pow_left 2) hM hlog hc₀
    (by rw [ZMod.card]; exact hL) (by rw [coeffPeriod_index]; exact hi) hsize

#print axioms signedU_energy
#print axioms signedU_order
#print axioms signedU_Q_lower
end Trinomial.LabelSupport
