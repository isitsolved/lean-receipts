import RieszOrder8Fiber
import SupportGroup8Application
import DegreeLower

/-! §7. The explicit lower bound with the arithmetic parameters
of the original trinomial, using the full-fiber condition only if
the support period exceeds two. -/
noncomputable section
open Polynomial Real Trinomial.LabelSupport
namespace Trinomial.FiniteApplication

variable {p H E L N k : ℕ} {s : ℤ} {A A₁ B₁ : ℤ[X]}

lemma log_length_bound {M : ℝ} (hn : 0 < N) (hN : N=L*E)
    (hsize : M = log (2*(N:ℝ))) (hm : 100000000 ≤ M)
    (h7 : (E:ℝ) ≤ (L:ℝ)^2*M^4) (hl : M^200 ≤ L) :
    1/4*M ≤ log (L:ℝ) := by
  have h0 : 0 < M := by linarith
  have hb : 2*M^4 ≤ L := by
    calc
      _ ≤ M*M^4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = M^5 := by ring
      _ ≤ M^200 := pow_le_pow_right₀ (by linarith) (by decide)
      _ ≤ _ := hl
  have hpow : 2*(N:ℝ) ≤ (L:ℝ)^4 := by
    calc
      _ = 2*(L:ℝ)*E := by rw [hN,Nat.cast_mul,mul_assoc]
      _ ≤ 2*(L:ℝ)*((L:ℝ)^2*M^4) := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = (L:ℝ)^3*(2*M^4) := by ring
      _ ≤ (L:ℝ)^3*L := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by ring
  have hu := log_le_log (by positivity) hpow
  rw [log_pow,← hsize] at hu
  push_cast at hu
  linarith

lemma log_scale_ge {M : ℝ} (hm : 100000000 ≤ M) : 1 ≤ log M := by
  have h2 : 1 ≤ 2 * log 2 := by
    have ht := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at ht
    linarith
  have h := log_le_log (by norm_num : (0:ℝ) < 2^2) (by linarith : 2^2 ≤ M)
  rw [log_pow] at h
  push_cast at h
  exact h2.trans h

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F]
  {I : Finset F} {ω : F}

/-- A numerically fixed q₀ = 1/(1536 e), ready for the determinant
estimate of §8. The bridge uses the integer first trace and the actual
twisted support, retaining only the rotation implication. -/
theorem fiber_Q_lower [NeZero L] (v : AddValuation F (WithTop ℚ))
    (h : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hu : (A.eval 1).natAbs = 1) (hnd : ¬ N ∣ 2*k)
    (hN : N=L*E) (hk : k=L*H) (hm : 100000000 ≤ log (2*(N:ℝ)))
    (h7 : (E:ℝ) ≤ (L:ℝ)^2*log (2*(N:ℝ))^4)
    (hf : A₁ * B₁ = transformed L E (p^H) s) (ha₁ : A₁.coeff 0 = 1 ∨ A₁.coeff 0 = -1)
    (hv : v p = 1) (hl : ¬p ∣ L) (hc : ∀ b : ℕ, IsClosed {x : F | ↑(b:ℚ) ≤ v x})
    (hz : ∀ ζ ∈ I, ζ^L = -(s:F)) (hw : IsPrimitiveRoot ω (coeffPeriod L (signedU L s A₁ B₁)))
    (hω : 3 ≤ coeffPeriod L (signedU L s A₁ B₁) → ∀ ζ ∈ I, ω*ζ ∈ I)
    (he : TraceExpansion A p H E L 1 I (blockCoefficient F L)) :
    (1/(1536*exp 1)) * log (2*(N:ℝ)) / (log (log (2*(N:ℝ))))^2 ≤ ((p^H:ℕ):ℝ) := by
  have hp : p.Prime := h.1
  have hn : 0 < N := h.2.2.1
  have hkp : 0 < k := h.2.2.2.1
  have hH : 0 < H := Nat.pos_of_mul_pos_left (hkp.trans_eq hk)
  have hE : 0 < E := Nat.pos_of_mul_pos_left (hn.trans_eq hN)
  have hL := (growth_from_seven h ha hu hN hk hm h7).2.1
  have hbl := log_length_bound hn hN rfl hm h7 hL
  let r := coeffPeriod L (signedU L s A₁ B₁)
  have hr : 0 < r := Nat.gcd_pos_of_pos_left _ (NeZero.pos L)
  have hrb : (r:ℝ) ≤ 4*log (2*(N:ℝ)) := by
    by_cases hr3 : 3 ≤ r
    · exact fiber_period_bound v h ha hu hnd hv hH hl (NeZero.pos L) hc hz hr hw (hω hr3) he
    · have hr2 : (r:ℝ) ≤ 2 := by exact_mod_cast (show r ≤ 2 by omega)
      linarith
  have ht := signedU_Q_lower h.2.1 hE (pow_pos hp.pos H) hf ha₁
    ((hp.coprime_iff_not_dvd.mpr hl).pow_left H) (by linarith : 0 < log (2*(N:ℝ)))
    (log_scale_ge hm) (by norm_num : (0:ℝ) < 1/4) hbl hrb (by linarith)
  have hu1 : (1:ℝ) ≤ exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
  have hconst : min 1 ((1/4)/(384*exp 1)) = 1/(1536*exp 1) := by
    rw [min_eq_right ((div_le_iff₀ (by positivity)).mpr (by linarith))]
    ring
  rw [hconst] at ht
  exact ht

#print axioms fiber_Q_lower
end Trinomial.FiniteApplication
