import FourierReplace

/-! §5. Exact separation of the translated convolution, the diagonal
at j = n, and the error from replacing the remaining multipliers by one. -/
noncomputable section
open Real Polynomial Trinomial.FiniteApplication Trinomial.Residues
namespace Trinomial.FourierTrace
variable {p N k n : ℕ} {s : ℤ} {A : ℤ[X]} {β : ℂ}

def shifted (Z : Multiset ℂ) (n j : ℕ) :=
  (reciprocalTrace Z (j+n:ℤ) + reciprocalTrace Z (-(j:ℤ)+n))/(2*j:ℝ)

theorem shifted_sum (Z : Multiset ℂ) (hz : ∀ β ∈ Z, 1 < ‖β‖) (n : ℕ) :
    HasSum (shifted Z n) (convolution (reciprocalTrace Z) n) := by
  have hs := ((Equiv.addRight (n:ℤ)).hasSum_iff.mpr
    (conv_summable (trace_summable Z hz).1 n).hasSum).nat_add_neg
  have h0 : kernel n n = 0 := by simp [kernel]
  simp only [Function.comp_apply,Equiv.coe_addRight,zero_add,h0,zero_mul,add_zero] at hs
  refine hs.congr_fun ?_
  intro j
  rw [shifted,kernel,kernel,Int.cast_add,Int.cast_add,Int.cast_neg,Int.cast_natCast,
    Int.cast_natCast,sub_add_cancel_right,sub_add_cancel_right,neg_neg,abs_neg,
    abs_of_nonneg (Nat.cast_nonneg _)]
  ring

def bias (r : ℝ) (Z : Multiset ℂ) (n j : ℕ) :=
  (1-r^(2*min j n)) * reciprocalTrace Z (-(j:ℤ)+n) / (2*j:ℝ)

def diagonal (r : ℝ) (Z : Multiset ℂ) (n : ℕ) :=
  Z.card * r^(2*n) / (2*n:ℝ)

lemma decomposition (r : ℝ) (Z : Multiset ℂ) (hn : 0 < n) (j : ℕ) :
    bias r Z n j = uniformSeries r Z n j + shifted Z n j +
      (if j = n then diagonal r Z n else 0) := by
  have hz : (j:ℤ)+n ≠ 0 := by omega
  have hj : ((j:ℤ)+n).natAbs = j+n := by omega
  have hm : (-(j:ℤ)+n).natAbs = (j-n)+(n-j) := by omega
  unfold bias uniformSeries uniformPair shifted
  rw [Multiset.sum_map_add,Multiset.sum_map_mul_left]
  by_cases he : j = n
  · subst j
    simp only [reciprocalTrace,neg_add_cancel,if_true,if_neg hz,hj,
      Nat.sub_self,add_zero,pow_zero,Complex.one_re,Multiset.map_const',Multiset.sum_replicate,
      nsmul_eq_mul,mul_one,min_self,diagonal]
    ring
  · have hd : -(j:ℤ)+n ≠ 0 := by omega
    simp only [reciprocalTrace,if_neg hz,if_neg hd,if_neg he,hj,hm]
    ring

theorem bias_series (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A) (hn : 0 < n) :
    let Z := (cpoly A).roots
    let r := rho p N k
    ∃ e : ℝ, |e| ≤ A.natDegree * loss N n ∧
      HasSum (bias r Z n) (U Z n + e + convolution (reciprocalTrace Z) n + diagonal r Z n) := by
  obtain ⟨e,he,hb⟩ := freeze_radius hr ha n
  have hg := shifted_sum (cpoly A).roots (fun _ hz => (open_annulus hr (side_eq ha hz)).1) n
  refine ⟨e,hb,((he.add hg).add (hasSum_ite_eq n _)).congr_fun ?_⟩
  exact decomposition _ _ hn

theorem bias_coeff (hr : (p,s,N,k) ∈ remaining) (m : ℕ) :
    |1-rho p N k^(2*m)| ≤ m * (2 * (log ((p:ℝ)^k)/(N+1))) := by
  have hrho := rho_interval hr
  rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hrho.1.le hrho.2.le)),rho,← exp_nat_mul]
  push_cast
  linarith [Real.add_one_le_exp ((2:ℝ)*m * -(log ((p:ℝ)^k)/(N+1)))]

#print axioms bias_series
#print axioms bias_coeff
end Trinomial.FourierTrace
