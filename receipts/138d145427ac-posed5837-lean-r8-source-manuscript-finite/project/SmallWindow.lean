import FinalWindow
import SmallRatio

/-! §6. Quantified exclusion of E/L ≤ M⁻⁴⁰. -/
noncomputable section
open Polynomial Real Trinomial.FiniteApplication Trinomial.FinalWindow
namespace Trinomial.SmallWindow

lemma logM_bound {M : ℝ} (hM : 10000 ≤ M) : log M ≤ M/50 := by
  have h0 : 0 < M := by linarith
  have h := log_le_self (by positivity : 0 ≤ M/100)
  rw [log_div h0.ne' (by norm_num)] at h
  linarith [log_le_self (by norm_num : (0:ℝ) ≤ 100)]

theorem prime_window {M : ℝ} {N : ℕ} (hpos : 0 < N) (hm : M = log (2*(N:ℝ)))
    (hM : 10000 ≤ M) :
    let J := ⌊M^2⌋₊
    let B := ⌊M^12⌋₊
    2 ≤ J ∧ 1 ≤ B ∧ log ((B*(3*N) : ℕ) : ℝ) < primeFloor J ∧
      4*(B:ℝ)*(1/M^20) < 1 := by
  intro J B
  have h : 1 ≤ M := by linarith
  have h0 : 0 < M := by linarith
  have hj : 2 ≤ J := Nat.le_floor (by norm_num;nlinarith)
  have hb : 1 ≤ B := Nat.le_floor (by push_cast; exact one_le_pow₀ h)
  have hJ : (J:ℝ) ≤ M^2 := Nat.floor_le (by positivity)
  have hJ' : M^2 < (J:ℝ)+1 := Nat.lt_floor_add_one _
  have hB : (B:ℝ) ≤ M^12 := Nat.floor_le (by positivity)
  have hJ0 : 0 < (J:ℝ) := by exact_mod_cast (show 0 < J from by omega)
  have hB0 : 0 < (B:ℝ) := by exact_mod_cast hb
  refine ⟨hj,hb,?_,?_⟩
  · have hlogB := log_le_log hB0 hB
    have hlogJ := log_le_log hJ0 hJ
    have hlogJ1 := log_le_log (by positivity : 0 < (J:ℝ)+1)
      (show (J:ℝ)+1 ≤ M^3 from by nlinarith [mul_le_mul_of_nonneg_left hM (sq_nonneg M)])
    rw [log_pow] at hlogB hlogJ hlogJ1
    have hprod : Real.sqrt J * log J ≤ M*(M/25) := by
      have hpos' : 1 ≤ (J:ℝ) := by exact_mod_cast (show 1 ≤ J from by omega)
      have := log_nonneg hpos'
      have hroot := (sqrt_le_left h0.le).mpr hJ
      norm_num at hlogJ;gcongr; linarith [logM_bound hM]
    have hn0 : (0:ℝ) < N := by exact_mod_cast hpos
    have hN := log_le_log hn0 (show (N:ℝ) ≤ 2*N from by linarith)
    push_cast
    rw [log_mul hB0.ne' (by positivity),log_mul (by norm_num) hn0.ne']
    unfold primeFloor
    have hlow := mul_le_mul_of_nonneg_left (log_half (le_refl 2)) hJ0.le
    norm_num at hlogB hlogJ hlogJ1
    nlinarith [logM_bound hM,log_le_self (by norm_num : (0:ℝ) ≤ 3)]
  · rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul,mul_one]
    calc
      _ ≤ 4*M^12 := by gcongr
      _ < M*M^12 := by gcongr;linarith
      _ = M^13 := by ring
      _ ≤ M^20 := by gcongr;norm_num

section Estimates
variable {M L E s u W l K n G : ℝ}

lemma small_degree (hM : 10000 ≤ M) (hE : M^10 ≤ E) (hL : M^200 ≤ L)
    (hs : s ≤ E^2*M^4) (hs0 : 0 ≤ s) (hu : s = u*E)
    (hW : L*E ≤ W) (hl : 1/2 ≤ l) (hl' : l ≤ 3*M) (halpha : E*M^40 ≤ L) :
    1 ≤ W/(L*l) ∧ 0 ≤ s/W ∧ s/W ≤ 1/M^30 ∧
    0 ≤ u*l ∧ u*l ≤ E*M^6 ∧ Real.sqrt (s*M) ≤ E*M^3 := by
  have h : 1 ≤ M := by linarith
  have h0 : 0 < M := by linarith
  have hE0 : 0 < E := lt_of_lt_of_le (by positivity) hE
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hW0 : 0 < W := lt_of_lt_of_le (by positivity) hW
  have hl0 : 0 < l := by linarith
  have hu0 : 0 ≤ u := nonneg_of_mul_nonneg_left (by rwa [← hu]) hE0
  have hl2 : l ≤ M^2 := by nlinarith
  refine ⟨(one_le_div (by positivity)).mpr ?_,by positivity,?_,by positivity,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left
      (hl2.trans ((pow_le_pow_right₀ h (by decide : 2 ≤ 10)).trans hE)) hL0.le).trans hW
  · rw [div_le_div_iff₀ hW0 (by positivity),one_mul]
    calc
      _ ≤ E^2*M^4*M^30 := by gcongr
      _ = E*M^34*E := by ring
      _ ≤ E*M^40*E := by gcongr;norm_num
      _ ≤ _ := (mul_le_mul_of_nonneg_right halpha hE0.le).trans hW
  · have hu' : u ≤ E*M^4 := by
      apply le_of_mul_le_mul_right _ hE0
      rw [← hu]
      exact hs.trans (by apply le_of_eq;ring)
    calc
      _ ≤ E*M^4*M^2 := by gcongr
      _ = _ := by ring
  · apply (sqrt_le_left (by positivity)).mpr
    calc
      _ ≤ E^2*M^4*M := by gcongr
      _ = E^2*M^5 := by ring
      _ ≤ E^2*M^6 := by gcongr;norm_num
      _ = _ := by ring

lemma win10 {x : ℝ} (hM : 10000 ≤ M) (hE : M^10 ≤ E)
    (hn : 1 ≤ n) (hn' : n ≤ M^2) (hl : 1/2 ≤ l) (hl' : l ≤ 3*M)
    (hK : 0 ≤ K) (hK' : K ≤ E*M^3) (hx : |x| ≤ M*n*l*(K*Real.sqrt n+M^6)/E) :
    |x| ≤ M^10 := by
  have h : 1 ≤ M := by linarith
  have h0 : 0 < M := by linarith
  have hE0 : 0 < E := lt_of_lt_of_le (by positivity) hE
  have hn0 : 0 < n := by linarith
  have hl0 : 0 < l := by linarith
  have hl2 : l ≤ M^2 := by nlinarith
  have hs := (sqrt_le_left h0.le).mpr hn'
  have haux : M^6 ≤ E*M^4 := by
    calc
      _ ≤ M^10 := by gcongr;norm_num
      _ ≤ _ := hE.trans (le_mul_of_one_le_right hE0.le (one_le_pow₀ h))
  refine hx.trans ((div_le_iff₀ hE0).mpr ?_)
  calc
    _ ≤ M*M^2*M^2*(E*M^3*M+E*M^4) := by gcongr
    _ = 2*M^9*E := by ring
    _ ≤ M*M^9*E := by gcongr;linarith
    _ = _ := by ring

lemma win9 (hM : 10000 ≤ M) (hE : M^10 ≤ E) (halpha : E*M^40 ≤ L)
    (hn : 1 ≤ n) (hn' : n ≤ M^2) (hl : 1/2 ≤ l)
    (hu : 0 ≤ u*l) (hu' : u*l ≤ E*M^6)
    (_hK : 0 ≤ K) (hK' : K ≤ E*M^3)
    (hx : |G-u*l| ≤ M*K*Real.sqrt n*log (2*n)) :
    |2*n*(G/(L*l))| ≤ 1/M^21 := by
  have h : 1 ≤ M := by linarith
  have h0 : 0 < M := by linarith
  have hE0 : 0 < E := lt_of_lt_of_le (by positivity) hE
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) halpha
  have hn0 : 0 < n := by linarith
  have hl0 : 0 < l := by linarith
  have hs := (sqrt_le_left h0.le).mpr hn'
  have h2 : 2*n ≤ M^3 := by
    calc
      _ ≤ M*M^2 := by gcongr;linarith
      _ = _ := by ring
  have hlog := (log_le_self (by positivity : 0 ≤ 2*n)).trans h2
  have hG : |G| ≤ E*M^9 := by
    have hlo := log_nonneg (show 1 ≤ 2*n from by linarith)
    calc
      _ ≤ |G-u*l| + |u*l| := by simpa using abs_add_le (G-u*l) (u*l)
      _ ≤ M*K*Real.sqrt n*log (2*n) + E*M^6 := by rw [abs_of_nonneg hu];gcongr
      _ ≤ M*(E*M^3)*M*M^3 + E*M^8 := by gcongr;norm_num
      _ = 2*E*M^8 := by ring
      _ ≤ M*E*M^8 := by gcongr;linarith
      _ = _ := by ring
  rw [abs_mul,abs_div,abs_of_pos (by positivity : 0 < 2*n),
    abs_of_pos (by positivity : 0 < L*l),← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ M^3*(E*M^9)*M^21 := by gcongr
    _ = E*M^33 := by ring
    _ ≤ E*M^33*(M*l) := le_mul_of_one_le_right (by positivity) (by nlinarith)
    _ = E*M^34*l := by ring
    _ ≤ E*M^40*l := by gcongr;norm_num
    _ ≤ _ := by gcongr

lemma win8 {Y x t : ℝ} (hM : 10000 ≤ M) (hL : M^200 ≤ L)
    (hn : 1 ≤ n) (hn' : n ≤ M^2) (ht : 0 ≤ t) (ht' : t ≤ 1/M^30)
    (hx : |Y-(x+n*t-2*n*(G/(L*l)))|^4*L ≤ M^4)
    (hg : |2*n*(G/(L*l))| ≤ 1/M^21) : |Y-x| ≤ 1/M^20 := by
  have h : 1 ≤ M := by linarith
  have h0 : 0 < M := by linarith
  have hsmall : 1/M^42 ≤ 1/M^21 := by gcongr;norm_num
  have he := (error8 (by linarith) hL hx).trans hsmall
  have hnt : n*t ≤ 1/M^21 := by
    have hn0 : 0 < n := by linarith
    calc
      _ ≤ M^2*(1/M^30) := by gcongr
      _ = 1/M^28 := by field_simp
      _ ≤ _ := by gcongr;norm_num
  have hnt0 : 0 ≤ n*t := mul_nonneg (by linarith) ht
  have hsum : 3*(1/M^21) ≤ 1/M^20 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ M*1*M^20 := by gcongr;linarith
      _ = _ := by ring
  obtain ⟨h1,h2⟩ := abs_le.mp he
  obtain ⟨h3,h4⟩ := abs_le.mp hg
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Estimates

set_option maxHeartbeats 1500000 in
/-- Equation (11) for any unit-at-one side meeting the upper bound
from (5), the growth assumptions and the Fourier inequalities (8)–(10).
The first two screens use explicit floor values, so no asymptotic
prime-product assumption is needed. -/
theorem ratio_lower {p N k L E H : ℕ} {σ : ℤ} {A : ℤ[X]}
    (hr : (p,σ,N,k) ∈ remaining) (ha : Side p σ N k A)
    (hN : N = L*E) (hk : k = L*H) (hu : (A.eval 1).natAbs = 1)
    (u : ℝ) :
    let M := log (2*(N:ℝ))
    let l := log ((p:ℝ)^H)
    let W := (N:ℝ)+1
    let s := (A.natDegree:ℝ)
    let t := s/W
    let K := Real.sqrt (s*M)
    10000 ≤ M → M^10 ≤ E → M^200 ≤ L → l ≤ 3*M →
    s = u*E → s ≤ (E:ℝ)^2*M^4 →
    (∀ n : ℕ, 1 ≤ n → (n:ℝ) ≤ M^2 →
      |(n:ℝ)*(2*rawS A n-rawD A n) -
        (W/(L*l)*(rawD A n-t)+n*t-2*n*(rawG A n/(L*l)))|^4 * L ≤ M^4) →
    (∀ n : ℕ, 1 ≤ n → (n:ℝ) ≤ M^2 →
      |rawG A n - u*l| ≤ M*K*Real.sqrt n*log (2*n)) →
    (∀ n : ℕ, 1 ≤ n → (n:ℝ) ≤ M^2 →
      |rawD A n-t| ≤ M*n*l*(K*Real.sqrt n+M^6)/E) → (L:ℝ) < E*M^40 := by
  intro M l W s t K hM hE hL hl' huE hs h8 h9 h10
  by_contra! halpha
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
  obtain ⟨ha1,ht,ht',hu0,hu',hK⟩ := small_degree hM hE hL hs hs0 huE hW hl hl' halpha
  let J := ⌊M^2⌋₊
  let B := ⌊M^12⌋₊
  have hN0 : 0 < N := hr.2.2.1
  obtain ⟨hj,hb,hlog,he⟩ := prime_window hN0 rfl hM
  have hJ : (J:ℝ) ≤ M^2 := Nat.floor_le (by positivity)
  have hJ' : H*J < E := by
    have hlt : (H:ℝ)*J < E := by
      calc
        _ ≤ M^2*M^2 := by gcongr;nlinarith
        _ = M^4 := by ring
        _ < M^10 := pow_lt_pow_right₀ (by linarith : 1 < M) (by decide)
        _ ≤ _ := hE
    exact_mod_cast hlt
  have hwin : k*J < N := by rw [hk,hN,mul_assoc];exact Nat.mul_lt_mul_of_pos_left hJ' hL0
  have hsum : s/W+1/M^20 < 1 := by
    have h1 : 1/M^20 < 1/2 := by
      apply one_div_lt_one_div_of_lt (by norm_num)
      exact (show 2 < M^1 by simpa using (show 2 < M from by linarith)).trans_le
        (pow_le_pow_right₀ hM1 (by decide))
    have h2 : 1/M^30 ≤ 1/M^20 := by gcongr;norm_num
    linarith
  have hbounds (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ J) :
      |(dint A n:ℝ)-t| ≤ M^10 ∧
      |(yint A n:ℝ) - W/(L*l)*(dint A n-t)| ≤ 1/M^20 := by
    have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have h2 : (n:ℝ) ≤ M^2 := (show (n:ℝ) ≤ J by exact_mod_cast hn').trans hJ
    have hkn : k*n < N := (Nat.mul_le_mul_left k hn').trans_lt hwin
    have hD := rawD_eq hr ha hkn
    have hY : (yint A n:ℝ) = (n:ℝ)*(2*rawS A n-rawD A n) := by
      rw [yint,hD,rawS_eq ha.monic]
      push_cast
      rfl
    rw [hY,← hD]
    refine ⟨win10 hM hE h1 h2 hl hl' (sqrt_nonneg _) hK (h10 n hn h2),?_⟩
    exact win8 hM hL h1 h2 ht ht' (h8 n hn h2)
      (win9 hM hE halpha h1 h2 hl hu0 hu' (sqrt_nonneg _) hK (h9 n hn h2))
  apply small_ratio_exclusion hr ha hu (J:=J) (B:=B) hj hwin hb hlog he ha1 ht hsum
  · intro n h1 h2
    apply Nat.le_floor
    rw [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub]
    obtain ⟨hn,hn'⟩ := abs_le.mp (hbounds n h1 h2).1
    obtain ⟨ho,ho'⟩ := abs_le.mp (hbounds 1 le_rfl (by omega)).1
    have htwo : 2*M^10 ≤ M^12 := by
      calc
        _ ≤ M*M^10 := by gcongr;linarith
        _ = M^11 := by ring
        _ ≤ _ := by gcongr;norm_num
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · exact fun n h1 h2 => (hbounds n h1 h2).2

#print axioms ratio_lower
end Trinomial.SmallWindow
