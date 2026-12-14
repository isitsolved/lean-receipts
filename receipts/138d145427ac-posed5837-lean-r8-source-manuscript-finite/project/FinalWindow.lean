import FinalInterval
import TraceWindow
import TraceConvolution

/-! §14. Quantitative reduction of the last contradiction to (8)–(11)
and a fixed power saving in ct. The constants implicit in (8)–(10)
are allowed to grow up to M. -/
noncomputable section
open Polynomial Real Trinomial.FinalInterval Trinomial.Residues
namespace Trinomial.FinalWindow

lemma log_half {x : ℝ} (hx : 2 ≤ x) : 1/2 ≤ log x := by
  have h := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [log_inv] at h
  linarith [log_le_log (by norm_num : (0:ℝ) < 2) hx]

def width (N : ℕ) := Nat.log 2 (2*N) + 1

theorem width_bounds {N : ℕ} (hn : 2 ≤ N) :
    3 ≤ width N ∧ (2:ℝ)*N < 2 ^ width N ∧ (2:ℝ)*width N ≤ 6*log (2*N) := by
  have hL : (2:ℝ) ^ (Nat.log 2 (2*N)) ≤ 2*N := by
    exact_mod_cast (Nat.pow_log_le_self 2 (show 2*N ≠ 0 from by omega))
  have hmin := Nat.le_log_of_pow_le (x:=2) (by decide : 1 < 2)
    (show 2 ^ 2 ≤ 2*N from by omega)
  refine ⟨by unfold width; omega,?_,?_⟩
  · exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2*N)
  · have hh := log_le_log (by positivity) hL
    rw [log_pow] at hh
    have hmin' : (2:ℝ) ≤ Nat.log 2 (2*N) := by exact_mod_cast hmin
    unfold width
    push_cast
    nlinarith [log_half (le_refl 2)]

section Bounds
variable {M L E s W l : ℝ}

/-- Close the last step with the actual intercept s/(2Lℓ). -/
lemma intercept_bounds (hM : 20 ≤ M) (hL : 1 ≤ L) (hl : 1/2 ≤ l) (hl' : l ≤ 3*M)
    (halpha : L < E*M^40) (hs : E ≤ s) (hs0 : 0 ≤ s) :
    1/M^42 < 1/4 ∧ 3*(1/M^42) < |s/(2*L*l)| ∧ |s/(2*L*l)| ≤ s := by
  have h : 1 ≤ M := by linarith
  have h0 : 0 < M := by linarith
  have hden : 1 ≤ 2*L*l := by nlinarith
  have hd0 : 0 < 2*L*l := by linarith
  have hpow : M^1 ≤ M^42 := pow_le_pow_right₀ h (by decide)
  rw [abs_of_nonneg (div_nonneg hs0 hd0.le)]
  refine ⟨(div_lt_iff₀ (by positivity)).mpr (by rw [pow_one] at hpow;linarith),?_,
    div_le_self hs0 hden⟩
  rw [← mul_div_assoc,div_lt_div_iff₀ (by positivity) hd0]
  have hE := mul_le_mul_of_nonneg_right hs (show 0 ≤ M^40 from by positivity)
  calc
    _ ≤ 18*L*M := by nlinarith
    _ < 18*(s*M^40)*M := by gcongr;exact halpha.trans_le hE
    _ ≤ M*(s*M^40)*M := by gcongr; linarith
    _ = _ := by ring

lemma ct_bounds (hM : 20 ≤ M) (hL : 1 ≤ L) (hl : 1/2 ≤ l) (hl' : l ≤ 3*M)
    (halpha : L < E*M^40) (hW : L*E ≤ W) (hs : 0 ≤ s)
    (hct : s/(2*L^2*l)*M^202 ≤ 1) :
    |s/W| < 1/2 ∧ Real.sqrt (s*M) * M^90 ≤ L := by
  have h : 1 ≤ M := by linarith
  have h0 : 0 < M := by linarith
  have hL0 : 0 < L := by linarith
  have hl0 : 0 < l := by linarith
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hct
  have hsmall : s*M^200 ≤ L^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < M^2 from by positivity)
    calc
      _ = s*M^202 := by ring
      _ ≤ 1*(2*L^2*l) := hct
      _ ≤ L^2*(6*M) := by nlinarith [mul_le_mul_of_nonneg_left hl' (sq_nonneg L)]
      _ ≤ _ := by gcongr; nlinarith
  have hw : L^2 < W*M^40 := by
    calc
      _ = L*L := sq L
      _ < L*(E*M^40) := by gcongr
      _ = L*E*M^40 := by ring
      _ ≤ _ := by gcongr
  have hW0 : 0 < W := pos_of_mul_pos_left (lt_of_le_of_lt (sq_nonneg L) hw) (by positivity)
  constructor
  · rw [abs_of_nonneg (div_nonneg hs hW0.le),div_lt_iff₀ hW0]
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ M^40 from by positivity)
    have heu : 2*s*M^40 ≤ s*M^200 := by
      calc
        _ ≤ M*s*M^40 := by gcongr;linarith
        _ = s*M^41 := by ring
        _ ≤ _ := by gcongr;norm_num
    linarith
  · apply le_of_pow_le_pow_left₀ (n:=2) (by decide) hL0.le
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    calc
      _ = s*M^181 := by ring
      _ ≤ s*M^200 := by gcongr;norm_num
      _ ≤ _ := hsmall

lemma error8 {x : ℝ} (hM : 20 ≤ M) (hL : M^200 ≤ L)
    (hx : |x|^4 * L ≤ M^4) : |x| ≤ 1/M^42 := by
  have h : 1 ≤ M := by linarith
  have h0 : 0 < M := by linarith
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by norm_num)
  apply le_of_mul_le_mul_right _ (show 0 < M^4 from by positivity)
  calc
    _ = |x|^4 * M^172 := by ring
    _ ≤ |x|^4 * L := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (pow_le_pow_right₀ h (by decide : 172 ≤ 200)).trans hL
    _ ≤ _ := by simpa using hx

lemma error9 {G u δ n K : ℝ} (hM : 20 ≤ M) (hL : 1 ≤ L) (hl : 1/2 ≤ l)
    (hn : 1 ≤ n) (hn' : n ≤ M^2) (hK : 0 ≤ K) (hK' : K*M^90 ≤ L)
    (hx : |G + (δ*L-u)*l| ≤ M*K*Real.sqrt n*log (2*n)) :
    |2*n*(G/(L*l) - (u/L-δ))| ≤ 1/M^42 := by
  have h : 1 ≤ M := by linarith
  have h0 : 0 < M := by linarith
  have hL0 : 0 < L := by linarith
  have hl0 : 0 < l := by linarith
  have hn0 : 0 < n := by linarith
  have h2 : 2*n ≤ M^3 := by
    calc
      _ ≤ M*M^2 := by gcongr;linarith
      _ = _ := by ring
  have hel : Real.sqrt n ≤ M := (Real.sqrt_le_left h0.le).mpr hn'
  have hlog := (log_le_self (by positivity : 0 ≤ 2*n)).trans h2
  have he : G/(L*l) - (u/L-δ) = (G+(δ*L-u)*l)/(L*l) := by field_simp; ring
  rw [he,abs_mul,abs_div,abs_of_pos (by positivity : 0 < 2*n),
    abs_of_pos (by positivity : 0 < L*l),← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ 2*n*(M*K*Real.sqrt n*log (2*n))*M^42 := by gcongr
    _ ≤ M^3*(M*K*M*M^3)*M^42 := by
      have hnn := log_nonneg (by linarith : 1 ≤ 2*n)
      gcongr
    _ = K*M^50 := by ring
    _ ≤ K*M^90*l := by
      calc
        _ ≤ K*M^50*(M*l) := le_mul_of_one_le_right (by positivity) (by nlinarith)
        _ = K*M^51*l := by ring
        _ ≤ _ := by gcongr;norm_num
    _ ≤ _ := by rw [one_mul];gcongr

lemma error10 {x n K : ℝ} (hM : 20 ≤ M) (hL : M^200 ≤ L) (hl : 1/2 ≤ l)
    (hl' : l ≤ 3*M) (halpha : L < E*M^40)
    (hn : 1 ≤ n) (hn' : n ≤ M^2) (hK : 0 ≤ K) (hK' : K*M^90 ≤ L)
    (hx : |x| ≤ M*n*l*(K*Real.sqrt n+M^6)/E) : |x| ≤ 1/2 := by
  have h : 1 ≤ M := by linarith
  have h0 : 0 < M := by linarith
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hE0 := pos_of_mul_pos_left (hL0.trans halpha) (by positivity)
  have hl0 : 0 < l := by linarith
  have hn0 : 0 < n := by linarith
  have hel : Real.sqrt n ≤ M := (Real.sqrt_le_left h0.le).mpr hn'
  have hA : 6*(K*M^45) ≤ L/2 := by
    have hh : 12*(K*M^45) ≤ L := by
      calc
        _ ≤ M*(K*M^45) := by gcongr;linarith
        _ = K*M^46 := by ring
        _ ≤ K*M^90 := by gcongr;norm_num
        _ ≤ _ := hK'
    linarith
  have hB : 6*M^50 ≤ L/2 := by
    have hh : 12*M^50 ≤ L := by
      calc
        _ ≤ M*M^50 := by gcongr;linarith
        _ = M^51 := by ring
        _ ≤ M^200 := by gcongr;norm_num
        _ ≤ _ := hL
    linarith
  refine hx.trans ((div_le_iff₀ hE0).mpr ?_)
  apply le_of_mul_le_mul_right _ (show 0 < M^40 from by positivity)
  calc
    _ ≤ M*M^2*(3*M)*(K*M+M^6)*M^40 := by gcongr
    _ = 3*(K*M^45) + 3*M^50 := by ring
    _ ≤ _ := by linarith

lemma window_integral {n H : ℝ} (hM : 20 ≤ M) (hL : M^200 ≤ L)
    (hl : H/2 ≤ l) (hl' : l ≤ 3*M) (halpha : L < E*M^40)
    (hn : 1 ≤ n) (hn' : n ≤ M^2) : H*n < E := by
  have h : 1 ≤ M := by linarith
  have h0 : 0 < M := by linarith
  have hn0 : 0 < n := by linarith
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ M^40 from by positivity)
  calc
    _ ≤ M^2*M^2*M^40 := by gcongr;nlinarith
    _ = M^44 := by ring
    _ ≤ M^200 := by gcongr;norm_num
    _ < _ := hL.trans_lt halpha

end Bounds
open Trinomial.FiniteApplication

def rawS (A : ℤ[X]) (n : ℕ) : ℝ := (powerTrace (cpoly A).roots n).re
def rawD (A : ℤ[X]) (n : ℕ) : ℝ := rawS A n - (inverseTrace (cpoly A).roots n).re
def rawG (A : ℤ[X]) := convolution (reciprocalTrace (cpoly A).roots)

lemma rawS_eq {A : ℤ[X]} (ha : A.Monic) (n : ℕ) : rawS A n = (sint A n:ℝ) := by
  rw [rawS,sint_eq ha]
  simp

lemma rawD_eq {p N k : ℕ} {σ : ℤ} {A : ℤ[X]} (hr : (p,σ,N,k) ∈ remaining)
    (ha : Side p σ N k A) {n : ℕ} (hn : k*n < N) : rawD A n = (dint A n:ℝ) := by
  rw [rawD,rawS_eq ha.monic,tint_eq hr ha hn]
  simp [dint]

set_option maxHeartbeats 1500000 in
/-- Quantified version of the final contradiction. In (8) we take fourth
powers to remove fractional exponents. The analytic estimates involve
real parts of the actual traces, and G uses the full two-sided series.
The saving in ct has the fixed exponent 202. Only a polynomial scale
is required at this step. -/
theorem last_contradiction {p N k L E H : ℕ} {σ : ℤ} {A : ℤ[X]}
    (hr : (p,σ,N,k) ∈ remaining) (ha : Side p σ N k A)
    (hN : N = L*E) (hk : k = L*H) (hs : E ≤ A.natDegree)
    (u δ : ℝ) :
    let M := log (2*(N:ℝ))
    let l := log ((p:ℝ)^H)
    let W := (N:ℝ)+1
    let s := (A.natDegree:ℝ)
    let t := s/W
    let K := Real.sqrt (s*M)
    20 ≤ M → M^200 ≤ L → l ≤ 3*M → (L:ℝ) < E*M^40 →
    s/(2*(L:ℝ)^2*l)*M^202 ≤ 1 →
    (∀ n : ℕ, 1 ≤ n → (n:ℝ) ≤ 6*M →
      |(n:ℝ)*(2*rawS A n-rawD A n) -
        (W/(L*l)*(rawD A n-t)+n*t-2*n*(rawG A n/(L*l)))|^4 * L ≤ M^4) →
    (∀ n : ℕ, 1 ≤ n → (n:ℝ) ≤ 6*M →
      |rawG A n + (δ*L-u)*l| ≤ M*K*Real.sqrt n*log (2*n)) →
    (∀ n : ℕ, 1 ≤ n → (n:ℝ) ≤ 6*M →
      |rawD A n-t| ≤ M*n*l*(K*Real.sqrt n+M^6)/E) → False := by
  intro M l W s t K hM hL hl' halpha hct h8 h9 h10
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hL1 : 1 ≤ (L:ℝ) := (one_le_pow₀ hM1).trans hL
  have hL0 : 0 < L := by exact_mod_cast hL1
  have hp : p.Prime := hr.1
  have hk0 : 0 < k := hr.2.2.2.1
  have hH : 0 < H := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hk;omega)
  have hH1 : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hlH : (H:ℝ)/2 ≤ l := by
    unfold l
    rw [log_pow]
    nlinarith [log_half (by exact_mod_cast hp.two_le : (2:ℝ) ≤ p)]
  have hl : 1/2 ≤ l := by linarith
  have hW : (L:ℝ)*E ≤ W := by unfold W;rw [hN,Nat.cast_mul];linarith
  have hs0 : 0 ≤ s := by unfold s;positivity
  have hs' : (E:ℝ) ≤ s := by unfold s;exact_mod_cast hs
  have hW0 : 0 < W := by unfold W;positivity
  obtain ⟨ht,hK⟩ := ct_bounds hM hL1 hl hl' halpha hW hs0 hct
  obtain ⟨he,hbig,hsmall⟩ := intercept_bounds hM hL1 hl hl' halpha hs' hs0
  have hN2 : 2 ≤ N := by have := (box hr).1;omega
  obtain ⟨hm,hpow,hwidth⟩ := width_bounds hN2
  have hI : W/(L*l)*t/2 = s/(2*L*l) := by unfold t; field_simp
  have hb : |W/(L*l)*t/2| + 3*(1/M^42) < (2:ℝ)^width N := by
    rw [hI]
    have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN2
    have hsN : s ≤ N := by unfold s;exact_mod_cast ha.small
    linarith
  have hwin (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 2*width N) :
      1 ≤ (n:ℝ) ∧ (n:ℝ) ≤ 6*M ∧ (n:ℝ) ≤ M^2 ∧ rawD A n = (dint A n:ℝ) := by
    have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have h2 : (n:ℝ) ≤ 6*M := (show (n:ℝ) ≤ 2*width N by exact_mod_cast hn').trans hwidth
    have h3 : (n:ℝ) ≤ M^2 := by nlinarith
    have hnE : H*n < E := by exact_mod_cast window_integral hM hL hlH hl' halpha h1 h3
    have hnN : k*n < N := by rw [hk,hN,mul_assoc];exact Nat.mul_lt_mul_of_pos_left hnE hL0
    exact ⟨h1,h2,h3,rawD_eq hr ha hnN⟩
  apply last_interval (sint A) (dint A) (fun n => rawG A n/(L*l)) hm
    (W/(L*l)) t (u/L-δ) (1/M^42) he ht hb (by rwa [hI])
  · intro n h1 h2
    obtain ⟨h1',h2',h3,hd⟩ := hwin n h1 h2
    rw [← hd]
    exact error10 hM hL hl hl' halpha h1' h3 (sqrt_nonneg _) hK (h10 n h1 h2')
  · intro n h1 h2
    obtain ⟨h1',h2',h3,_⟩ := hwin n h1 h2
    exact error9 hM hL1 hl h1' h3 (sqrt_nonneg _) hK (h9 n h1 h2')
  · intro n h1 h2
    obtain ⟨_,h2',_,hd⟩ := hwin n h1 h2
    rw [← hd,← rawS_eq ha.monic]
    exact error8 hM hL (h8 n h1 h2')

#print axioms last_contradiction
end Trinomial.FinalWindow
