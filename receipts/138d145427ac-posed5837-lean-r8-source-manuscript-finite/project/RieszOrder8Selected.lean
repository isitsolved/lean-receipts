import RieszOrder8Application
import FinitenessFrontier

/-! §7 with the actual R7 selected tuple. The first difference on the
shorter side gives 2N≤L^5, so neither an additional estimate for E
nor a divisibility exclusion for 2k is needed. -/
noncomputable section
open Polynomial Real Trinomial.LabelSupport Trinomial.Uniform
namespace Trinomial.FiniteApplication

variable {p H E L N k u : ℕ} {s : ℤ} {A B A₁ B₁ : ℤ[X]}

lemma log_of_first_difference {M : ℝ}
    (hn : 0 < N) (hN : N=L*E) (hE : 0 < E)
    (hsize : M=log (2*(N:ℝ))) (hm : 100000000 ≤ M) (hl : M^200 ≤ L)
    (h : 1/(4*(L:ℝ)) ≤ M^21 * √(N:ℝ) / E) :
    1/5*M ≤ log (L:ℝ) := by
  have hm0 : 0 < M := by linarith
  have hl0 : 0 < (L:ℝ) := lt_of_lt_of_le (by positivity) hl
  have hh : (E:ℝ) ≤ M^21 * √(N:ℝ) * (4*L) := by
    simpa using (div_le_div_iff₀ (by positivity : 0 < 4*(L:ℝ))
      (by positivity : 0 < (E:ℝ))).mp h
  have ht : √(N:ℝ) ≤ 4*M^21*(L:ℝ)^2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < √(N:ℝ))
    calc
      _ = (L:ℝ)*E := by rw [Real.mul_self_sqrt (by positivity)]; exact_mod_cast hN
      _ ≤ (L:ℝ)*(M^21 * √(N:ℝ) * (4*L)) := mul_le_mul_of_nonneg_left hh hl0.le
      _ = _ := by ring
  have hu : 2*(N:ℝ) ≤ (L:ℝ)^5 := by
    calc
      _ = 2*(√(N:ℝ))^2 := by rw [Real.sq_sqrt (by positivity)]
      _ ≤ 2*(4*M^21*(L:ℝ)^2)^2 := by gcongr
      _ = 32*M^42*(L:ℝ)^4 := by ring
      _ ≤ M*M^42*(L:ℝ)^4 := by gcongr; linarith
      _ = M^43*(L:ℝ)^4 := by ring
      _ ≤ (L:ℝ)*L^4 :=
        mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (by linarith : 1 ≤ M)
          (by decide : (43:ℕ) ≤ 200)).trans hl) (by positivity)
      _ = _ := by ring
  have ht' := log_le_log (by positivity) hu
  rw [log_pow,← hsize] at ht'
  push_cast at ht'
  linarith

theorem selected_log_length (hr : (p,s,N,k) ∈ remaining) (hm : 100000000 ≤ Mlog N)
    (f : Selected p s N k A B L E H u) :
    1/5*Mlog N ≤ log (L:ℝ) ∧ 2*k < N := by
  have hN : 0 < N := hr.2.2.1
  have h1 : 1 ≤ Mlog N := by linarith
  have hL1 : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L from f.positive.trans f.proper)
  have hLN : L ≤ N := Nat.le_of_dvd hN ⟨E,f.splitN⟩
  have hl := (trace_height hr f.first f.positive f.proper hLN f.congruence).2.2
  have he := growth_E hr f.splitN f.splitk hm
  have hd : (A.natDegree:ℝ) ≤ (E:ℝ)^2*Mlog N^4 :=
    WindowGrowth.degree_upper hr f.first f.unit f.splitN f.splitk (by change 6 ≤ Mlog N;linarith)
  have hdB : (B.natDegree:ℝ) ≤ (E:ℝ)^2*Mlog N^5 := by
    have ha : (1:ℝ) ≤ A.natDegree := degree_one_le f.first
    have hba : (B.natDegree:ℝ) ≤ A.natDegree+1 := by exact_mod_cast f.smaller
    rw [pow_succ (Mlog N) 4,← mul_assoc]
    exact le_trans (by linarith : (B.natDegree:ℝ) ≤ (E:ℝ)^2*Mlog N^4 * 2)
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have hL := growth_L hr hm f he hl hdB
  have hn3 : 3 ≤ N := by
    have hl3 := le_trans (by linarith : 3 ≤ Mlog N)
      ((le_self_pow₀ h1 (by decide : (200:ℕ) ≠ 0)).trans hL)
    exact (show 3 ≤ L by exact_mod_cast hl3).trans hLN
  let U := √(√(L:ℝ))
  have hU : 1 ≤ U := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hL1)
  have hf : U^4 = L := by
    unfold U
    rw [show 4=2*2 from rfl,pow_mul,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  have d := make_base hr f.chosen f.splitN f.splitk hm he hL1 hl hdB (n:=1)
    le_rfl (by simpa using (one_le_pow₀ h1 : 1 ≤ Mlog N ^2)) hU hf
  obtain ⟨J,hb⟩ := bias_small d
  have ht := d_first d (total_small d hb)
  have hp := short_parameters hr f.splitN f.splitk hm he hl (n:=2)
    (by push_cast; nlinarith : ((2:ℕ):ℝ) ≤ Mlog N^2)
  refine ⟨log_of_first_difference hN f.splitN (Nat.pos_of_mul_pos_left (hN.trans_eq f.splitN))
    rfl hm hL ((lower_first hn3 f.splitN f.degree f.half).trans ht),?_⟩
  rw [mul_comm]
  exact hp.1

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F]
  {I : Finset F} {ω : F}

/-- All archimedean size hypotheses now come from the existing selection. -/
theorem selected_Q_lower (v : AddValuation F (WithTop ℚ))
    (h : (p,s,N,k) ∈ remaining) (hm : 100000000 ≤ Mlog N)
    (f : Selected p s N k A B L E H u)
    (hf : A₁ * B₁ = transformed L E (p^H) s) (ha₁ : A₁.coeff 0 = 1 ∨ A₁.coeff 0 = -1)
    (hv : v p = 1) (hl : ¬p ∣ L) (hc : ∀ b : ℕ, IsClosed {x : F | ↑(b:ℚ) ≤ v x})
    (hz : ∀ ζ ∈ I, ζ^L = -(s:F)) (hw : IsPrimitiveRoot ω (coeffPeriod L (signedU L s A₁ B₁)))
    (hω : 3 ≤ coeffPeriod L (signedU L s A₁ B₁) → ∀ ζ ∈ I, ω*ζ ∈ I)
    (he : TraceExpansion A p H E L 1 I (blockCoefficient F L)) :
    (1/(1920*exp 1)) * Mlog N / (log (Mlog N))^2 ≤ ((p^H:ℕ):ℝ) := by
  have hp : p.Prime := h.1
  have hn : 0 < N := h.2.2.1
  have hkp : 0 < k := h.2.2.2.1
  have hH : 0 < H := Nat.pos_of_mul_pos_left (hkp.trans_eq f.splitk)
  have hE : 0 < E := Nat.pos_of_mul_pos_left (hn.trans_eq f.splitN)
  have hL : 0 < L := f.positive.trans f.proper
  let _ : NeZero L := ⟨hL.ne'⟩
  obtain ⟨hbl,hk⟩ := selected_log_length h hm f
  have hnd : ¬N ∣ 2*k := fun h' => hk.not_ge (Nat.le_of_dvd (by positivity) h')
  let r := coeffPeriod L (signedU L s A₁ B₁)
  have hr : 0 < r := Nat.gcd_pos_of_pos_left _ hL
  have hrb : (r:ℝ) ≤ 4*Mlog N := by
    by_cases hr3 : 3 ≤ r
    · exact fiber_period_bound v h f.first f.unit hnd hv hH hl hL hc hz hr hw (hω hr3) he
    · have hr2 : (r:ℝ) ≤ 2 := by exact_mod_cast (show r ≤ 2 by omega)
      linarith
  have ht := signedU_Q_lower h.2.1 hE (pow_pos hp.pos H) hf ha₁
    ((hp.coprime_iff_not_dvd.mpr hl).pow_left H) (by linarith : 0 < Mlog N)
    (log_scale_ge hm) (by norm_num : (0:ℝ) < 1/5) hbl hrb (by linarith)
  have hu1 : (1:ℝ) ≤ exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
  have hconst : min 1 ((1/5)/(384*exp 1)) = 1/(1920*exp 1) := by
    rw [min_eq_right ((div_le_iff₀ (by positivity)).mpr (by linarith))]
    ring
  rw [hconst] at ht
  exact ht

#print axioms selected_log_length
#print axioms selected_Q_lower
end Trinomial.FiniteApplication

