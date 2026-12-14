import ReducedGrowth
import WindowBridge
import TraceLabels
import FourierReplaceDifference

/-! The common input for the two trace windows. UniformEstimate
discharges the error bounds and FinitenessFrontier handles growth. -/
noncomputable section
open Polynomial Real Trinomial.FinalWindow Trinomial.FourierTrace Trinomial.WindowBridge
namespace Trinomial.FiniteApplication
variable {p N k E L H u n : ℕ} {s : ℤ} {A B : ℤ[X]}

def Mlog (N : ℕ) := log (2*(N:ℝ))

/-- An explicit upper bound on the residual in (8), with cutoff J. -/
def residualBound (p N k n J : ℕ) (A : ℤ[X]) : ℝ :=
  let G := rawG A n
  let t := A.natDegree / (N+1:ℝ)
  let b := log ((p:ℝ)^k)
  let a := (N+1:ℝ) / b
  let D := (dint A n:ℝ)
  2*n*totalError p N k n J A +
    |(n*(2/(mainExp p N k n - 1)+1)-a)*(D-t)| +
    |2*n*(1/b-1/denom p N k n)*G|

theorem short_parameters (hr : (p,s,N,k) ∈ remaining)
    (hN : N=L*E) (hk : k=L*H) (hm : 100000000 ≤ Mlog N)
    (he : Mlog N ^ 10 ≤ E) (hl : log ((p:ℝ)^H) ≤ 3*Mlog N)
    (hn : (n:ℝ) ≤ Mlog N ^ 2) :
    k*n < N ∧ step N n * log (2*(N+1)) ≤ 1 := by
  let M := Mlog N
  have h1 : 1 ≤ M := by change 100000000 ≤ M at hm;linarith
  have h0 : 0 < M := by linarith
  have hn0 : 0 < N := hr.2.2.1
  have hl0 : 0 < L := by
    apply Nat.pos_of_ne_zero
    intro h;rw [hN,h,zero_mul] at hn0;omega
  have hp : p.Prime := hr.1
  have hp' := log_half (by exact_mod_cast hp.two_le : (2:ℝ) ≤ p)
  rw [log_pow] at hl
  have ht : (H:ℝ) ≤ M^2 := by
    have h2 := mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg H)
    change 100000000 ≤ M at hm
    change _ ≤ 3*M at hl
    nlinarith
  constructor
  · rw [hk,hN,mul_assoc]
    apply Nat.mul_lt_mul_of_pos_left _ hl0
    have h' : (H:ℝ)*n < E := calc
      _ ≤ M^2*M^2 := by gcongr
      _ = M^4 := by ring
      _ < M^10 := pow_lt_pow_right₀ (by change 100000000 ≤ M at hm;linarith) (by decide)
      _ ≤ _ := he
    exact_mod_cast h'
  · have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hn0
    have hu := log_le_log (by positivity : (0:ℝ)<2*(N+1))
      (show (2:ℝ)*(N+1) ≤ 2*(2*N) by linarith)
    rw [log_mul (by norm_num) (by positivity : (2:ℝ)*N ≠ 0)] at hu
    have hv : log (2*((N:ℝ)+1)) ≤ 2*M := by
      change _ ≤ log 2 + M at hu
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    rw [step,div_mul_eq_mul_div,div_le_one (by positivity : (0:ℝ)<N+1)]
    have ht' := WindowGrowth.beats_power (by positivity : (0:ℝ)<N) rfl hm
    calc
      _ ≤ 2*(n:ℝ)*(2*M) := mul_le_mul_of_nonneg_left hv (by positivity)
      _ ≤ 2*M^2*(2*M) := by gcongr
      _ = 4*M^3 := by ring
      _ ≤ M*M^3 := by gcongr;change 100000000 ≤ M at hm;linarith
      _ = M^4 := by ring
      _ ≤ M^604 := pow_le_pow_right₀ h1 (by decide)
      _ ≤ _ := by change M^604 < N at ht';linarith

theorem eight_from_budget (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hN : N=L*E) (hk : k=L*H) (hm : 100000000 ≤ Mlog N)
    (he : Mlog N ^ 10 ≤ E) (hl : log ((p:ℝ)^H) ≤ 3*Mlog N)
    (hn : 1 ≤ n) (hn' : (n:ℝ) ≤ Mlog N ^ 2)
    (hbudget : ∃ J, residualBound p N k n J A ^ 4 * L ≤ Mlog N ^ 4) :
    Eq8 A N L (log ((p:ℝ)^H)) (Mlog N) n := by
  obtain ⟨J,hJ⟩ := hbudget
  obtain ⟨hk',hw⟩ := short_parameters hr hN hk hm he hl hn'
  have hc := Y_approx hr ha hn hw hk' J
  have heq : log ((p:ℝ)^k) = L*log ((p:ℝ)^H) := by rw [hk,mul_comm L H,pow_mul,log_pow]
  have hv : (yint A n:ℝ) = n*(2*rawS A n-rawD A n) := by
    rw [rawS_eq ha.monic,rawD_eq hr ha hk',yint]
    push_cast;rfl
  have hh : |(yint A n:ℝ) - (((N:ℝ)+1)/log ((p:ℝ)^k) *
      ((dint A n:ℝ)-A.natDegree/(N+1:ℝ)) + n*(A.natDegree/(N+1:ℝ)) -
      2*n*rawG A n/log ((p:ℝ)^k))| ≤ residualBound p N k n J A := hc
  rw [hv,heq,← rawD_eq hr ha hk',mul_div_assoc] at hh
  apply le_trans _ hJ
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (abs_nonneg _)
  convert hh using 2

/-- Only the part of the local data used by the two window arguments. -/
structure Frame (p : ℕ) (s : ℤ) (N k : ℕ) (A B : ℤ[X]) (L E H u : ℕ) : Prop where
  first : Side p s N k A
  unit : (A.eval 1).natAbs = 1
  chosen : Side p s N k B
  splitN : N = L*E
  splitk : k = L*H
  positive : 0 < u
  proper : u < L
  degree : E ≤ B.natDegree
  congruence : (p:ℤ)^H ∣ (L:ℤ)*dint A 1-u

#print axioms short_parameters
#print axioms eight_from_budget
end Trinomial.FiniteApplication
