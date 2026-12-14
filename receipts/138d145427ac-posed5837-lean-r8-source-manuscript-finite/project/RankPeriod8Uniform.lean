import RankPeriod8Source
import FourierInverse8Uniform

/-! §§5,8–10. A quantitative nonaffine theorem starting at the
uniform eighth estimate for an actual side. No Fourier coefficient,
moment, convolution, or low-rank identity is required as input. -/
noncomputable section
namespace Trinomial.PeriodTwelve.RankEight
open Polynomial Real Trinomial.FiniteApplication Trinomial.Residues
open Trinomial.RankWindow Trinomial.LogMultiplier Trinomial.Uniform Trinomial.FourierTrace

structure UniformWindow (p N k L E r J : ℕ) (σ : ℤ) (A : ℤ[X]) (U : ℝ) : Prop where
  hr : (p,σ,N,k) ∈ remaining
  ha : Side p σ N k A
  hN : N = L*E
  hk : k = L*r
  hm : 100000000 ≤ Mlog N
  hL : Mlog N ^ 200 ≤ L
  hl : log ((p:ℝ)^r) ≤ 3*Mlog N
  hd : (A.natDegree:ℝ) ≤ (E:ℝ)^2 * Mlog N ^ 5
  hu : Mlog N ^ 50 ≤ U
  hf : U^4 = L
  hrel : U*Mlog N ^ 40 ≤ E
  hw : k*J < N
  hj : (J:ℝ) ≤ Mlog N ^ 2

namespace UniformWindow
variable {p N k L E r J n H : ℕ} {σ : ℤ} {A : ℤ[X]} {U : ℝ}
  (w : UniformWindow p N k L E r J σ A U)

include w

lemma mpos : 1 ≤ Mlog N := by linarith [w.hm]
lemma lpos : 0 < L := by
  have := w.mpos
  exact_mod_cast (show 0 < (L:ℝ) from lt_of_lt_of_le (by positivity) w.hL)
lemma upos : 0 < U := by
  have := w.mpos
  exact lt_of_lt_of_le (by positivity) w.hu
lemma e_bound : Mlog N ^ 10 ≤ E := growth_E w.hr w.hN w.hk w.hm
lemma epos : 0 < E := by
  have := w.mpos
  exact_mod_cast (show 0 < (E:ℝ) from lt_of_lt_of_le (by positivity) w.e_bound)
lemma logpos : 0 < log ((p:ℝ)^r) := by
  have hk0 : 0 < k := w.hr.2.2.2.1
  have hr0 : 0 < r := Nat.pos_of_ne_zero (by intro h;rw [w.hk,h,mul_zero] at hk0;omega)
  have hp : p.Prime := w.hr.1
  rw [Real.log_pow]
  exact mul_pos (by positivity) (Real.log_pos (by exact_mod_cast hp.one_lt))
lemma scale_pos : 0 < traceScale N L (log ((p:ℝ)^r)) := by
  have := w.logpos
  have := w.lpos
  unfold traceScale
  positivity

theorem eight (hn : 1 ≤ n) (hn' : n ≤ J) :
    Trinomial.WindowBridge.Eq8 A N L (log ((p:ℝ)^r)) (Mlog N) n :=
  uniform_eight w.hr w.ha w.hN w.hk w.hm w.e_bound w.hL w.hl w.hd
    w.hu w.hf w.hrel hn ((show (n:ℝ) ≤ J by exact_mod_cast hn').trans w.hj)

theorem nine (hn' : n ≤ J) :
    |2*n/log ((p:ℝ)^r)*(fourier A L n-(-offset A/(L:ℝ)))| ≤
      sizeError J (Mlog N) (alpha E L) (log ((p:ℝ)^r)) 69120 :=
  rank_nine w.hr w.ha w.hN w.mpos w.lpos w.epos w.logpos hn'

theorem fifteen (n : ℕ) :
    |fourier A L n| + |sample A L n| ≤
      cost15 (Mlog N) (alpha E L) (log ((p:ℝ)^r))*(1+n)^2 :=
  equation15 w.hr w.ha w.hN w.hk w.mpos w.lpos w.epos w.logpos n

theorem sixteen :
    Approx16 J (dint A) (yint A) (fourier A L) (2*L*traceScale N L (log ((p:ℝ)^r)))
      (traceCenter A N) (log ((p:ℝ)^r)) (Mlog N/U) :=
  equation16 w.hr w.ha w.hw w.lpos w.logpos (by linarith [w.mpos]) w.upos w.hf
    (fun _ h h' => w.eight h h')

theorem eighteen (hn : 1 ≤ n) (hn' : n ≤ J) :
    |(dint A n:ℝ)-traceCenter A N| ≤
      size18 J (Mlog N) (alpha E L) (log ((p:ℝ)^r)) 20000 :=
  equation18 w.hr w.ha w.hN w.hk (by linarith [w.hm]) w.e_bound w.hL w.hl w.logpos
    w.hw w.hj (fun _ h h' => w.eight h h') hn hn'

theorem multiplier (hH : 8 ≤ H) :
    MultiplierInput H (coeffCost H 2) (coeffCost H (H/2)) (sample A L) (fourier A L) :=
  multiplier_input w.hr w.ha hH (fun μ => uniform_decay μ (by omega)) L

end UniformWindow


/-- Absorb the M/U error in (16) with the lower ratio bound (11). -/
lemma absorb_error {M U α l : ℝ} {J : ℕ} (hm : 100000000 ≤ M)
    (hu : M^50 ≤ U) (hl : 0 < l) (hl' : l ≤ 3*M)
    (ha : 1 ≤ α*M^40) (hj : 1 ≤ J) :
    M/U + sizeError J M α l 69120 ≤ sizeError J M α l 69121 := by
  have hm1 : 1 ≤ M := by linarith
  have hu0 : 0 < U := lt_of_lt_of_le (by positivity) hu
  have ha0 := pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one ha) (show 0 ≤ M^40 by positivity)
  have hlow : 1 ≤ M^20 * √(α*M) := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    calc
      _ ≤ α*M^40*M := by rw [one_pow]; exact one_le_mul_of_one_le_of_one_le ha hm1
      _ = _ := by ring
  have hh : M*l*M^20 ≤ U := by
    calc
      _ ≤ M*(M*M)*M^20 := by gcongr;nlinarith
      _ = M^23 := by ring
      _ ≤ _ := (pow_le_pow_right₀ hm1 (by decide : 23 ≤ 50)).trans hu
  have hJ : 1 ≤ (J:ℝ) := by exact_mod_cast hj
  have e : M/U ≤ (J:ℝ)^3*√(α*M)/l := by
    rw [div_le_div_iff₀ hu0 hl]
    apply le_of_mul_le_mul_left _ (show 0 < M^20 by positivity)
    calc
      _ = M*l*M^20 := by ring
      _ ≤ U := hh
      _ ≤ ((J:ℝ)^3 * (M^20 * √(α*M))) * U := by
        exact le_mul_of_one_le_left hu0.le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hJ) hlow)
      _ = _ := by ring
  unfold sizeError
  apply (add_le_add e le_rfl).trans_eq
  ring

lemma height_limit {M α l t : ℝ} {H J : ℕ}
    (hm : 100000000 ≤ M) (hl : 0 < l) (hl' : l ≤ 3*M)
    (ha : 1 ≤ α*M^40) (hj : (J:ℝ) ≤ M^2) (ht : |t| ≤ 1)
    (hlog : 56 ≤ Real.log M) (hH : (Real.log M)^2 ≤ H) :
    size18 J M α l 20000 + |t| ≤ (2:ℝ)^H := by
  have hm1 : 1 ≤ M := by linarith
  have ha0 := pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one ha) (show 0 ≤ M^40 by positivity)
  have hs : √(M/α) ≤ M^21 := by
    rw [Real.sqrt_le_left (by positivity),div_le_iff₀ ha0]
    calc
      _ ≤ M * (α*M^40) := le_mul_of_one_le_right (by positivity) ha
      _ = M^41 * α := by ring
      _ ≤ _ := by rw [← pow_mul];gcongr;norm_num
  have hb : size18 J M α l 20000 ≤ M^27 := by
    unfold size18
    calc
      _ ≤ 20000*(M^2)^2*(3*M)*M^21 := by gcongr
      _ = 60000*M^26 := by ring
      _ ≤ M*M^26 := by gcongr;linarith
      _ = M^27 := by ring
  have he : M^28 ≤ (2:ℝ)^H := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow]
    have hhalf := Trinomial.FinalWindow.log_half (le_refl (2:ℝ))
    norm_num
    nlinarith
  apply le_trans _ he
  rw [show M^28=M*M^27 by ring]
  nlinarith [one_le_pow₀ hm1 (n:=27)]

#print axioms UniformWindow.eight
#print axioms UniformWindow.sixteen
#print axioms UniformWindow.eighteen
#print axioms UniformWindow.multiplier
#print axioms absorb_error
#print axioms height_limit
end Trinomial.PeriodTwelve.RankEight

