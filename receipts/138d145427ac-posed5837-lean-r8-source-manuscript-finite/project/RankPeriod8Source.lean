import RankPeriod8Trace
import RankWindowScale
import FourierInverse8Window
import UniformEstimate

/-! §§5,8. Transfer the real trace estimates to the integer window.
Keep the constant in (10) independent of M for the determinant test. -/
noncomputable section
namespace Trinomial.PeriodTwelve.RankEight
open Polynomial Real Trinomial.FiniteApplication Trinomial.Residues
open Trinomial.RankWindow Trinomial.LogMultiplier Trinomial.FinalWindow
open Trinomial.WindowBridge Trinomial.FourierTrace

variable {p N k L E H r n J : ℕ} {σ : ℤ} {A : ℤ[X]} {C R l U M : ℝ}

theorem multiplier_input (hr : (p,σ,N,k) ∈ remaining) (ha : Side p σ N k A)
    (hH : 8 ≤ H) (hd : ∀ μ, Decay μ H C R) (L : ℝ) :
    MultiplierInput H C R (sample A L) (fourier A L) := by
  intro μ
  have hd' := hd μ
  have hR : 0 ≤ R := by simpa using (norm_nonneg _).trans (hd'.2 0)
  have hs := summable_of_decay (by omega) hR hd'.2
  exact ⟨h μ H,moments_of_decay (m:=H/2-4) (by omega) (by omega) hR hd'.2,
    (fun j => (Complex.abs_re_le_norm _).trans (hd'.1 j)),
    (fun j => (Complex.abs_re_le_norm _).trans (hd'.2 j)),
    fun n _ _ => trace_inversion hr ha L μ (by omega) hs n⟩

lemma fourier_raw (A : ℤ[X]) (L : ℝ) (n : ℕ) : fourier A L n = rawG A n/L := by
  unfold Trinomial.RankWindow.fourier rawG Trinomial.Residues.convolution traceData
  simp only [← mul_div_assoc,tsum_div_const]

def traceScale (N L : ℕ) (l : ℝ) := ((N:ℝ)+1)/(2*L^2*l)
def traceCenter (A : ℤ[X]) (N : ℕ) := A.natDegree/((N:ℝ)+1)

lemma equation16 (hr : (p,σ,N,k) ∈ remaining) (ha : Side p σ N k A)
    (hw : k*J < N) (hL : 0 < L) (hl : 0 < l) (hm : 0 ≤ M)
    (hu : 0 < U) (hf : U^4 = L)
    (h8 : ∀ i, 1 ≤ i → i ≤ J → Eq8 A N L l M i) :
    Approx16 J (dint A) (yint A) (fourier A L)
      (2*L*traceScale N L l) (traceCenter A N) l (M/U) := by
  intro i hi hi'
  have he := h8 i hi hi'
  dsimp only [Eq8] at he
  rw [rawS_eq ha.monic,rawD_eq hr ha ((Nat.mul_le_mul_left k hi').trans_lt hw)] at he
  have hL' : 0 < (L:ℝ) := by positivity
  rw [yint,fourier_raw,traceCenter,traceScale]
  push_cast
  rw [show 2*(L:ℝ)*(((N:ℝ)+1)/(2*L^2*l)) = ((N:ℝ)+1)/(L*l) by field_simp,
      show 2*(i:ℝ)/l*(rawG A i/L)=2*i*(rawG A i/(L*l)) by field_simp]
  rw [le_div_iff₀ hu]
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) hm
  rwa [mul_pow,hf]

section Sharpen
variable {M L E l n X W G S D t : ℝ}

lemma derive_ten_fixed (hM : 10000 ≤ M) (hL : M^200 ≤ L) (hE : M^10 ≤ E)
    (hl : 1/2 ≤ l) (hl' : l ≤ 3*M) (hW : L*E ≤ W)
    (hn : 1 ≤ n) (hn' : n ≤ M^2) (hX : 0 ≤ X)
    (hg : |G| ≤ X+1) (ht : |S-D| ≤ 180*X)
    (h8 : |n*(2*S-D)-(W/(L*l)*(D-t)+n*t-2*n*G)|^4*L ≤ M^4) :
    |D-t| ≤ 10000*n*l*(X+1)/E := by
  have hm : 1 ≤ M := by linarith
  have hm0 : 0 < M := by linarith
  have hn0 : 0 < n := by linarith
  have hl0 : 0 < l := by linarith
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hE0 : 0 < E := lt_of_lt_of_le (by positivity) hE
  have hcoef : E/(2*l) ≤ W/(L*l) - n := by
    have hnE : 2*l*n ≤ E := by
      calc
        _ ≤ M^2*M^2 := by gcongr;nlinarith
        _ = M^4 := by ring
        _ ≤ _ := (pow_le_pow_right₀ hm (by decide : 4 ≤ 10)).trans hE
    have hx : E/l ≤ W/(L*l) := by field_simp;linarith
    have hy : n ≤ E/(2*l) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith [show E/l = 2*(E/(2*l)) by field_simp]
  have herr := (error8 (by linarith) hL h8).trans
    (div_le_self (by norm_num) (one_le_pow₀ hm))
  have hbd : |(W/(L*l)-n)*(D-t)| ≤ n*(362*X+3) := by
    obtain ⟨h1,h2⟩ := abs_le.mp herr
    obtain ⟨h3,h4⟩ := abs_le.mp hg
    obtain ⟨h5,h6⟩ := abs_le.mp ht
    have he1 := mul_le_mul_of_nonneg_left h3 hn0.le
    have he2 := mul_le_mul_of_nonneg_left h4 hn0.le
    have he3 := mul_le_mul_of_nonneg_left h5 hn0.le
    have he4 := mul_le_mul_of_nonneg_left h6 hn0.le
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [abs_mul,abs_of_pos (lt_of_lt_of_le (by positivity) hcoef)] at hbd
  have hfinal := (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)).trans hbd
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hfinal
  apply (le_div_iff₀ hE0).mpr

  calc
    _ = E*|D-t| := by ring
    _ ≤ n*(362*X+3)*(2*l) := hfinal
    _ ≤ 10000*n*l*(X+1) := by
      have hpos : 0 ≤ n*l := by positivity
      have hpos' : 0 ≤ n*l*X := by positivity
      linarith

end Sharpen
theorem ten_fixed (hr : (p,σ,N,k) ∈ remaining) (ha : Side p σ N k A)
    (hN : N = L*E) (hk : k = L*r) :
    let M := log (2*(N:ℝ))
    let l := log ((p:ℝ)^r)
    let s := (A.natDegree:ℝ)
    10000 ≤ M → M^10 ≤ E → M^200 ≤ L → l ≤ 3*M →
    1 ≤ n → (n:ℝ) ≤ M^2 → Eq8 A N L l M n →
    |rawD A n - s/((N:ℝ)+1)| ≤ 10000*n*l*(Real.sqrt (s*M)*Real.sqrt n+1)/E := by
  intro M l s hm he hL hl' hn hn' h8
  have hp : p.Prime := hr.1
  have hk0 : 0 < k := hr.2.2.2.1
  have hH : 0 < r := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hk;omega)
  have hH1 : 1 ≤ (r:ℝ) := by exact_mod_cast hH
  have hl : 1/2 ≤ l := by
    unfold l
    rw [log_pow]
    nlinarith [log_half (by exact_mod_cast hp.two_le : (2:ℝ) ≤ p)]
  have hW : (L:ℝ)*E ≤ (N:ℝ)+1 := by rw [hN,Nat.cast_mul];linarith
  have hn0 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hX : 0 ≤ sqrt (s*M)*sqrt n := by positivity
  have h9 := nine hr ha hm hn
  rw [mul_assoc _ (sqrt _) (sqrt _)] at h9
  have hg := scaled_G hm hL hl hn0 hn' hX (offset_bound hr ha hk) h9
  refine derive_ten_fixed hm hL he hl hl' hW hn0 hn' hX hg ?_ h8
  rw [rawD,sub_sub_cancel,← mul_assoc]
  exact trace_bound hr ha hn



def alpha (E L : ℕ) := (E:ℝ)/L

lemma sqrt_pair (hN : N = L*E) (hL : 0 < L) (he : 0 < E) (hm : 0 ≤ M) :
    √(N*M)/E = √(M/alpha E L) ∧ √(N*M)/L = √(alpha E L*M) := by
  have hl : 0 < (L:ℝ) := by positivity
  have he' : 0 < (E:ℝ) := by positivity
  unfold alpha
  constructor <;> apply le_antisymm <;> apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    <;> rw [div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),hN,Nat.cast_mul]
    <;> field_simp <;> exact le_rfl

lemma scale_trace (ha : Side p σ N k A) (hm : 1 ≤ M) (hn : 1 ≤ n) :
    √(A.natDegree*M)*√n + 1 ≤ 2*√(N*M)*n := by
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N from ha.pos.trans_le ha.small)
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hd : (A.natDegree:ℝ) ≤ N := by exact_mod_cast ha.small
  have h2 : √n ≤ (n:ℝ) := (sqrt_le_left (by positivity)).mpr (by nlinarith)
  have h3 : 1 ≤ √(N*M) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith)
  have h4 : 1 ≤ √(N*M)*n := one_le_mul_of_one_le_of_one_le h3 h1
  have h5 : √(A.natDegree*M)*√n ≤ √(N*M)*n := by gcongr
  linarith

theorem equation18 (hr : (p,σ,N,k) ∈ remaining) (ha : Side p σ N k A)
    (hN : N = L*E) (hk : k = L*r)
    (hm : 10000 ≤ Mlog N) (he : Mlog N ^ 10 ≤ E) (hL : Mlog N ^ 200 ≤ L)
    (hl : log ((p:ℝ)^r) ≤ 3*Mlog N) (hl' : 0 < log ((p:ℝ)^r))
    (hw : k*J < N) (hj : (J:ℝ) ≤ Mlog N ^ 2)
    (h8 : ∀ i, 1 ≤ i → i ≤ J → Eq8 A N L (log ((p:ℝ)^r)) (Mlog N) i)
    (hi : 1 ≤ n) (hi' : n ≤ J) :
    |(dint A n:ℝ)-traceCenter A N| ≤ size18 J (Mlog N) (alpha E L) (log ((p:ℝ)^r)) 20000 := by
  let M := Mlog N
  let l := log ((p:ℝ)^r)
  have h0 : 1 ≤ M := by unfold M;linarith
  have h1 : (n:ℝ) ≤ J := by exact_mod_cast hi'
  have he0 : 0 < E := by exact_mod_cast (show 0 < (E:ℝ) from lt_of_lt_of_le (by positivity) he)
  have hl0 : 0 < L := by exact_mod_cast (show 0 < (L:ℝ) from lt_of_lt_of_le (by positivity) hL)
  have hs := (sqrt_pair hN hl0 he0 (M:=M) (by positivity)).1
  rw [← rawD_eq hr ha ((Nat.mul_le_mul_left k hi').trans_lt hw)]
  refine (ten_fixed hr ha hN hk hm he hL hl hi (h1.trans hj) (h8 n hi hi')).trans ?_
  change 10000*n*l*(√(A.natDegree*M)*√n+1)/E ≤ 20000*(J:ℝ)^2*l*√(M/alpha E L)
  have hll : 0 < l := hl'
  calc
    _ ≤ 10000*n*l*(2*√(N*M)*n)/E := by gcongr;exact scale_trace ha h0 hi
    _ = 20000*(n:ℝ)^2*l*(√(N*M)/E) := by ring
    _ ≤ _ := by rw [hs];gcongr


lemma raw_zero (hr : (p,σ,N,k) ∈ remaining) (ha : Side p σ N k A) :
    rawG A 0 + offset A = 0 := by
  have h := kernel_remainder hr ha 0
  have e (j : ℕ) : Trinomial.FourierTrace.weight 0 j = 0 := by
    simp only [Trinomial.FourierTrace.weight,kernel,Nat.cast_zero,Int.cast_natCast,
      Int.cast_neg,zero_sub,neg_neg,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j)]
    rw [mul_comm 2,div_mul_eq_div_div]
    ring
  simpa only [rawG,e,zero_mul,tsum_zero] using h.tsum_eq.symm

lemma fourier_fluctuation (hr : (p,σ,N,k) ∈ remaining) (ha : Side p σ N k A)
    (hN : N=L*E) (hm : 1 ≤ Mlog N) (hL : 0 < L) (he : 0 < E) (n : ℕ) :
    |fourier A L n - (-offset A/(L:ℝ))| ≤ 34560*√(alpha E L*Mlog N)*(n:ℝ)^2 := by
  rw [fourier_raw,← sub_div,sub_neg_eq_add,abs_div,abs_of_pos (show 0 < (L:ℝ) by positivity)]
  by_cases hn : n = 0
  · simp [hn,raw_zero hr ha]
  have hn' : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have hn'' : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ 2*n by linarith)
  have hlog' := Real.log_le_self (show (0:ℝ) ≤ 2*n by positivity)
  have hscale : √(A.natDegree*Mlog N)*√n ≤ 2*√(N*Mlog N)*n :=
    (le_add_of_nonneg_right (by norm_num)).trans (scale_trace ha hm hn')
  have hs := (sqrt_pair hN hL he (M:=Mlog N) (by positivity)).2
  rw [← hs,show 34560*(√(N*Mlog N)/L)*(n:ℝ)^2 =
    48*180*(2*√(N*Mlog N)*n)*(2*n)/L by ring]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (estimate9 hr ha hn').trans
  unfold scale
  rw [← mul_assoc 48,mul_assoc (48*_)]
  change 48*√(Real.exp 6*7)*(√(A.natDegree*Mlog N)*√n)*Real.log (2*n) ≤ _
  gcongr
  exact scale_bound

theorem rank_nine (hr : (p,σ,N,k) ∈ remaining) (ha : Side p σ N k A)
    (hN : N=L*E) (hm : 1 ≤ Mlog N) (hL : 0 < L) (he : 0 < E)
    (hl : 0 < l) (hn : n ≤ J) :
    |2*n/l*(fourier A L n-(-offset A/(L:ℝ)))| ≤ sizeError J (Mlog N) (alpha E L) l 69120 := by
  rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 2*n/l by positivity)]
  apply (mul_le_mul_of_nonneg_left (fourier_fluctuation hr ha hN hm hL he n) (by positivity)).trans
  unfold sizeError
  rw [show 2*n/l*(34560*√(alpha E L*Mlog N)*(n:ℝ)^2) =
    69120*(n:ℝ)^3*√(alpha E L*Mlog N)/l by ring]
  gcongr


def cost15 (M α l : ℝ) := 34920*√(α*M)+l

theorem equation15 (hr : (p,σ,N,k) ∈ remaining) (ha : Side p σ N k A)
    (hN : N=L*E) (hk : k=L*r) (hm : 1 ≤ Mlog N)
    (hL : 0 < L) (he : 0 < E) (hl : 0 < log ((p:ℝ)^r)) (n : ℕ) :
    |fourier A L n| + |sample A L n| ≤
      cost15 (Mlog N) (alpha E L) (log ((p:ℝ)^r))*(1+n)^2 := by
  let X := √(alpha E L*Mlog N)
  have hl' : 0 < (L:ℝ) := by positivity
  have hs : |sample A L n| ≤ 360*X*n := by
    rcases n.eq_zero_or_pos with rfl|hn
    · simp [sample,traceData,reciprocalTrace]
    rw [sample,traceData,real_trace _ hn,abs_div,abs_of_pos hl']
    have hX : X=√(N*Mlog N)/L := (sqrt_pair hN hL he (by positivity)).2.symm
    have hscale : √(A.natDegree*Mlog N)*√n ≤ 2*√(N*Mlog N)*n :=
      (le_add_of_nonneg_right (by norm_num)).trans (scale_trace ha hm hn)
    rw [hX,show 360*(√(N*Mlog N)/L)*n=180*(2*√(N*Mlog N)*n)/L by ring]
    refine div_le_div_of_nonneg_right ((trace_bound hr ha hn).trans ?_) hl'.le
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hscale (by norm_num)
  have hb : |-offset A/(L:ℝ)| ≤ log ((p:ℝ)^r) := by
    rw [abs_div,abs_neg,abs_of_pos hl',div_le_iff₀ hl',mul_comm]
    exact offset_bound hr ha hk
  have hg : |fourier A L n| ≤ 34560*X*n^2 + log ((p:ℝ)^r) := by
    calc
      _ = |(fourier A L n-(-offset A/(L:ℝ)))+(-offset A/(L:ℝ))| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (fourier_fluctuation hr ha hN hm hL he n) hb)
  apply (add_le_add hg hs).trans
  change _ ≤ (34920*X+log ((p:ℝ)^r))*(1+n)^2
  have hx : 0 ≤ X := Real.sqrt_nonneg _
  have h1 : (n:ℝ)^2 ≤ (1+n)^2 := by gcongr;linarith
  have h2 : (n:ℝ) ≤ (1+n)^2 := by nlinarith
  have h3 : (1:ℝ) ≤ (1+n)^2 := by nlinarith
  calc
    _ ≤ 34560*X*(1+n)^2 + log ((p:ℝ)^r)*(1+n)^2 + 360*X*(1+n)^2 := by
      apply add_le_add (add_le_add _ (le_mul_of_one_le_right hl.le h3)) _ <;> gcongr
    _ = _ := by ring


#print axioms multiplier_input
#print axioms equation16
#print axioms ten_fixed
#print axioms equation18
#print axioms rank_nine
#print axioms equation15
end Trinomial.PeriodTwelve.RankEight
