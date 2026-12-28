import TanSum
namespace TanTail
open Finset
noncomputable section
set_option maxHeartbeats 2000000

theorem rec_sign (A B ρ : ℝ) (c : ℕ → ℝ)
    (hA : 0<A) (hp : 0<ρ) (hl : ρ<1) (hB : (2-ρ)*B<A) (hc : ∀ k, 0≤c k)
    (hs : ∃ T : ℝ, HasSum (fun k => c k * (1/ρ)^(k+2)) T ∧ A-B*(1/ρ)+T ≤ 0) :
    ∃ b : ℕ → ℝ, (∀ k, 0 < b k) ∧ ∀ z : ℝ, |z|<1 → ∀ T : ℝ,
      HasSum (fun k => c k * z^(k+2)) T →
      ∃ U : ℝ, HasSum (fun k => b k*z^k) U ∧
        (1-z)^2 = (A-B*z+T)*(1/A+(B/A-2)/A*z + z^2*U) := by
  let r := coeffInv A B c
  have hr : ∀ n : ℕ, 0 < r n ∧ ρ * r n ≤ r (n+1) ∧ A*r (n+1) ≤ B*r n :=
    coeff_bounds A B c ρ hA hp hc hs
  have h0 : 0 < B := by
    have hpos : 0 < B*r 0 := lt_of_lt_of_le (mul_pos hA (hr 1).1) (hr 0).2.2
    exact pos_of_mul_pos_left hpos (hr 0).1.le
  have hBA : B < A := lt_trans (by nlinarith) hB
  have hub (n : ℕ) : r n ≤ 1/A := by
    induction n with
    | zero => exact (coeffInv.eq_1 A B c).le
    | succ n ih =>
      apply le_trans _ ih
      apply le_of_mul_le_mul_left _ hA
      exact (hr n).2.2.trans (mul_le_mul_of_nonneg_right hBA.le (hr n).1.le)
  let b := fun n => r (n+2) - 2*r (n+1) + r n
  refine ⟨b,?_,?_⟩
  · intro n
    have h₁ := mul_le_mul_of_nonneg_left (hr (n+1)).2.1 hA.le
    have h₂ := mul_le_mul_of_nonneg_left (hr n).2.2 (show 0 ≤ 2-ρ by linarith)
    have h₃ := mul_lt_mul_of_pos_right hB (hr n).1
    apply pos_of_mul_pos_right (a:=A) _ hA.le
    unfold b
    linarith
  intro z hz T hT
  have summ (d : ℕ) : Summable (fun k => r (k+d)*z^k) := by
    apply Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (abs_nonneg z) hz).mul_left (1/A))
    intro k
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (hr _).1]
    exact mul_le_mul_of_nonneg_right (hub _) (by positivity)
  obtain ⟨u,hu⟩ := summ 0
  obtain ⟨v,hv⟩ := summ 1
  obtain ⟨w,hw⟩ := summ 2
  change HasSum (fun k => r k*z^k) u at hu
  refine ⟨w - 2*v + u,?_,?_⟩
  · apply ((hw.sub (hv.mul_left 2)).add hu).congr_fun
    intro n
    unfold b
    ring
  · have e := coeff_product A B c hA hu hv hw hT
    have e₁ := shift_of_hasSum _ _ _ _ hu hv
    have e₂ := shift_of_hasSum (fun k => r (k+1)) _ _ _ hv hw
    change v = r 1 + z*w at e₂
    have e₀ : r 0 = 1/A := by unfold r; rw [coeffInv]
    have er : r 1 = B/A/A := coeff_start A B c
    rw [e₀] at e₁
    rw [er] at e₂
    have he : 1/A + (B/A-2)/A*z + z^2*(w-2*v+u) = u*(1-z)^2 := by
      rw [e₁,e₂]
      ring
    rw [he,←mul_assoc,e,one_mul]

end
end TanTail
#print axioms TanTail.rec_sign
