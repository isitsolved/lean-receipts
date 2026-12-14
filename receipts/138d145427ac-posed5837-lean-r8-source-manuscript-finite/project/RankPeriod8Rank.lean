import RankPeriod8Uniform

/-! The determinant threshold and the real and integer size bounds in
the actual §8 short interval. The rank estimate loses no power of M. -/
noncomputable section
namespace Trinomial.PeriodTwelve.RankEight
open Polynomial Real Trinomial.FiniteApplication Trinomial.Residues
open Trinomial.RankWindow Trinomial.FourierTrace Trinomial.WindowBridge

def rankThreshold : ℝ := 32*20000*69121*2^30*(Nat.factorial 65:ℝ)

namespace UniformWindow

variable {p N k L E r J n H : ℕ} {σ Q : ℤ} {A : ℤ[X]} {U : ℝ}
  (w : UniformWindow p N k L E r (H^6) σ A U)

include w

theorem rank (ha : 1 ≤ alpha E L * Mlog N ^ 40)
    (hH : H = ⌈(log (Mlog N))^2⌉₊)
    (hlog : 1 ≤ log (Mlog N))
    (hQ : (1/(1920*exp 1)) * Mlog N / (log (Mlog N))^2 ≤ (Q:ℝ))
    (ht : rankThreshold < (1/(1920*exp 1))^2 * log (Mlog N)) :
    32 * size18 (H^6) (Mlog N) (alpha E L) (log ((p:ℝ)^r)) 20000 *
      (Mlog N / U + sizeError (H^6) (Mlog N) (alpha E L) (log ((p:ℝ)^r)) 69120) <
      (Q:ℝ)^2 := by
  have h0 : 1 < Mlog N := by linarith [w.hm]
  have h1 : 1 ≤ H := by
    rw [hH]
    exact Nat.ceil_pos.mpr (by positivity)
  have hL := w.lpos
  have hE := w.epos
  have hp : 0 < alpha E L := by unfold alpha;positivity
  apply size_test (q₀:=1/(1920*exp 1)) (C₂:=69121) h0 hp w.logpos (by norm_num) (by positivity) hQ
  · rw [hH]
    exact shortWindow_test (by linarith : 0 < Mlog N) hlog (by norm_num) (by norm_num) ht
  · exact absorb_error w.hm w.hu w.logpos w.hl ha (Nat.one_le_pow 6 H h1)

theorem size_limit (ha : 1 ≤ alpha E L * Mlog N ^ 40)
    (hH : H = ⌈(log (Mlog N))^2⌉₊)
    (hlog : 56 ≤ log (Mlog N)) :
    size18 (H^6) (Mlog N) (alpha E L) (log ((p:ℝ)^r)) 20000 +
      |traceCenter A N| ≤ (2:ℝ)^H := by
  have ht : |traceCenter A N| ≤ 1 := by
    unfold traceCenter
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity),one_mul]
    exact le_trans (by exact_mod_cast w.ha.small : (A.natDegree:ℝ) ≤ N) (by linarith)
  exact height_limit w.hm w.logpos w.hl ha w.hj ht hlog
    (by rw [hH];exact Nat.le_ceil _)

end UniformWindow


def degreeCost (A : ℤ[X]) (N L : ℕ) (l : ℝ) :=
  17460*(√(A.natDegree*Mlog N)/L)+l

namespace UniformWindow
variable {p N k L E r J : ℕ} {σ : ℤ} {A : ℤ[X]} {U : ℝ}
  (w : UniformWindow p N k L E r J σ A U)

include w

/-- This version does not grow with the ratio E/L. -/
theorem fifteen_degree (n : ℕ) :
    |fourier A L n| + |sample A L n| ≤ degreeCost A N L (log ((p:ℝ)^r))*(1+n)^2 := by
  let X := √(A.natDegree*Mlog N)
  let l := log ((p:ℝ)^r)
  have hl : 0 < l := w.logpos
  have hL : 0 < (L:ℝ) := by exact_mod_cast w.lpos
  have hx : 0 ≤ X := Real.sqrt_nonneg _
  have hx' : 0 ≤ X/L := by positivity
  have hb : |-offset A/(L:ℝ)| ≤ l := by
    rw [abs_div,abs_neg,abs_of_pos hL,div_le_iff₀ hL,mul_comm]
    exact offset_bound w.hr w.ha w.hk
  rcases n.eq_zero_or_pos with rfl|hn
  · have e : Trinomial.FinalWindow.rawG A 0 = -offset A := eq_neg_of_add_eq_zero_left (raw_zero w.hr w.ha)
    rw [fourier_raw,e]
    simp only [sample,traceData,reciprocalTrace,if_true,zero_div,abs_zero,
      add_zero,Nat.cast_zero,one_pow,mul_one]
    exact hb.trans (le_add_of_nonneg_left (by change 0 ≤ 17460*(X/L);positivity))
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn'' : √n ≤ (n:ℝ) := (sqrt_le_left (by positivity)).mpr (by nlinarith)
  have hs : |sample A L n| ≤ 180*(X/L)*n := by
    rw [sample,traceData,real_trace _ hn,abs_div,abs_of_pos hL]
    calc
      _ ≤ 180*X*√n/L := div_le_div_of_nonneg_right (trace_bound w.hr w.ha hn) hL.le
      _ ≤ 180*X*n/L := by gcongr
      _ = _ := by ring
  have hg : |fourier A L n-(-offset A/(L:ℝ))| ≤ 17280*(X/L)*(n:ℝ)^2 := by
    rw [fourier_raw,← sub_div,sub_neg_eq_add,abs_div,abs_of_pos hL]
    have hnn := log_nonneg (show (1:ℝ) ≤ 2*n by linarith)
    have hlog := log_le_self (show (0:ℝ) ≤ 2*n by positivity)
    apply (div_le_div_of_nonneg_right (estimate9 w.hr w.ha hn) hL.le).trans
    unfold scale
    calc
      _ ≤ 48*(180*X)*n*(2*n)/L := by
        change 48*(√(Real.exp 6*7)*X)*√n*log (2*n)/L ≤ _
        gcongr
        exact scale_bound
      _ = _ := by ring
  have hg' : |fourier A L n| ≤ 17280*(X/L)*n^2 + l := by
    calc
      _ = |(fourier A L n-(-offset A/(L:ℝ)))+(-offset A/(L:ℝ))| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hg hb)
  apply (add_le_add hg' hs).trans
  change _ ≤ (17460*(X/L)+l)*(1+n)^2
  have h1 : (n:ℝ)^2 ≤ (1+n)^2 := by gcongr;linarith
  have h2 : (n:ℝ) ≤ (1+n)^2 := by nlinarith
  have h3 : (1:ℝ) ≤ (1+n)^2 := by nlinarith
  calc
    _ ≤ 17280*(X/L)*(1+n)^2 + l*(1+n)^2 + 180*(X/L)*(1+n)^2 := by
      apply add_le_add (add_le_add _ (le_mul_of_one_le_right hl.le h3)) _ <;> gcongr
    _ = _ := by ring


theorem fifteen_power {d b : ℕ} (hs : (A.natDegree:ℝ) ≤ (L:ℝ)^2 * Mlog N ^ d)
    (hd : d+1 ≤ 2*b) (n : ℕ) :
    |fourier A L n| + |sample A L n| ≤ Mlog N ^ (b+1)*(1+n)^2 := by
  have hM := w.mpos
  have hl : 0 < (L:ℝ) := by exact_mod_cast w.lpos
  have h : √(A.natDegree*Mlog N)/L ≤ Mlog N ^ b := by
    rw [div_le_iff₀ hl,sqrt_le_left (by positivity)]
    calc
      _ ≤ (L:ℝ)^2 * Mlog N ^ d * Mlog N := by gcongr
      _ = (L:ℝ)^2 * Mlog N ^ (d+1) := by ring
      _ ≤ (L:ℝ)^2 * Mlog N ^ (2*b) := by gcongr
      _ = _ := by ring
  have hb : Mlog N ≤ Mlog N ^ b := le_self_pow₀ hM (by omega)
  apply (w.fifteen_degree n).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold degreeCost
  calc
    _ ≤ 17460*Mlog N ^ b + 3*Mlog N ^ b := by
      exact add_le_add (mul_le_mul_of_nonneg_left h (by norm_num)) (w.hl.trans (by gcongr))
    _ = 17463*Mlog N ^ b := by ring
    _ ≤ Mlog N * Mlog N ^ b := by gcongr;linarith [w.hm]
    _ = _ := by ring

/-- In the nonaffine case integrality itself controls the ratio via (18). -/
theorem fifteen_nonaffine (hn : ¬ Affine J (fun i => (dint A i:ℝ))) (n : ℕ) :
    |fourier A L n| + |sample A L n| ≤ Mlog N ^ 8*(1+n)^2 := by
  let M := Mlog N
  let l := log ((p:ℝ)^r)
  have hm : 100000000 ≤ M := w.hm
  have hm' : 1 ≤ M := by linarith
  have hl : 0 < l := w.logpos
  have hl' : l ≤ 3*M := w.hl
  have he := w.epos
  have hL := w.lpos
  have ha : 0 < alpha E L := by unfold alpha;positivity
  have hratio := nonaffine_ratio (Q:=1) hn (by intros;exact one_dvd _) (by norm_num)
    (by positivity : 0 < M) ha (fun _ h h' => w.eighteen h h')
  rw [Int.cast_one,one_pow,one_mul] at hratio
  have hs : √(alpha E L*M) ≤ 80000*(J:ℝ)^2*l*M := by
    rw [sqrt_le_left (by positivity)]
    exact (mul_le_mul_of_nonneg_right hratio (show 0 ≤ M by positivity)).trans_eq (by unfold l M;ring)
  have hj : (J:ℝ) ≤ M^2 := w.hj
  have hs' : √(alpha E L*M) ≤ 240000*M^6 := by
    apply hs.trans
    apply le_trans (b:=80000*(M^2)^2*(3*M)*M) (by gcongr)
    exact le_of_eq (by ring)
  apply (w.fifteen n).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold cost15
  have h6 : M ≤ M^6 := le_self_pow₀ hm' (by decide)
  calc
    _ ≤ 34920*(240000*M^6)+3*M^6 :=
      add_le_add (mul_le_mul_of_nonneg_left hs' (by norm_num)) (hl'.trans (by gcongr))
    _ = 8380800003*M^6 := by ring
    _ ≤ M^2*M^6 := by gcongr;nlinarith
    _ = _ := by unfold M;ring

end UniformWindow
#print axioms UniformWindow.rank
#print axioms UniformWindow.size_limit
#print axioms UniformWindow.fifteen_degree
#print axioms UniformWindow.fifteen_power
#print axioms UniformWindow.fifteen_nonaffine
end Trinomial.PeriodTwelve.RankEight

