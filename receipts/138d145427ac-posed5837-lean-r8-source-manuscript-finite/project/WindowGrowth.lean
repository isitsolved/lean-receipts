import RadiusEnergy
import FinalWindow

/-! §§2,4. Transfer from the energy estimate and two coarse degree
inequalities to the growth thresholds used by the two trace windows. -/
noncomputable section
open Real Polynomial Trinomial.FiniteApplication Trinomial.FinalWindow
namespace Trinomial.WindowGrowth
variable {p N k L E H : ℕ} {σ : ℤ} {A : ℤ[X]}

/-- A single comparison with N covers both polynomial thresholds. -/
lemma beats_power {M x : ℝ} (hx : 0 < x) (hm : M = log (2*x))
    (hM : 100000000 ≤ M) : M^604 < x := by
  have hm0 : 0 < M := by linarith
  have hlt := log_le_self (by positivity : (0:ℝ) ≤ M/10000)
  rw [log_div hm0.ne' (by norm_num)] at hlt
  have hlog : log M ≤ M/5000 := by
    linarith [log_le_self (by norm_num : (0:ℝ) ≤ 10000)]
  apply (log_lt_log_iff (by positivity) hx).mp
  rw [log_pow]
  rw [log_mul (by norm_num) hx.ne'] at hm
  norm_num
  linarith [log_le_self (by norm_num : (0:ℝ) ≤ 2)]

lemma transfer {M x l e d : ℝ} (hx : 0 < x) (hm : M = log (2*x))
    (hM : 100000000 ≤ M) (hxle : x = l*e) (hl : 0 ≤ l) (he : 0 ≤ e)
    (h5 : l ≤ d*M^2) (h7 : e ≤ l^2*M^4) (hd : d ≤ e^2*M^4) :
    M^10 ≤ e ∧ M^200 ≤ l := by
  have h1 : 1 ≤ M := by linarith
  have h0 : 0 < M := by linarith
  have hn := beats_power hx hm hM
  constructor
  · by_contra! h
    apply hn.not_ge
    calc
      x = l*e := hxle
      _ ≤ d*M^2*e := by gcongr
      _ ≤ e^2*M^4*M^2*e := by gcongr
      _ = e^3*M^6 := by ring
      _ ≤ (M^10)^3*M^6 := by gcongr
      _ = M^36 := by ring
      _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  · by_contra! h
    apply hn.not_ge
    calc
      x = l*e := hxle
      _ ≤ l*(l^2*M^4) := by gcongr
      _ = l^3*M^4 := by ring
      _ ≤ (M^200)^3*M^4 := by gcongr
      _ = _ := by ring

lemma log_radius (hr : (p,σ,N,k) ∈ remaining) (hN : N = L*E) (hk : k = L*H)
    {R : ℝ} (he : R^N = (p:ℝ)^k) : (1:ℝ)/2 ≤ E*log R := by
  have hn : 0 < N := hr.2.2.1
  have hk0 : 0 < k := hr.2.2.2.1
  have hp : p.Prime := hr.1
  have hL : 0 < L := Nat.pos_of_ne_zero (by intro h; rw [hN,h,zero_mul] at hn;omega)
  have hH : 0 < H := Nat.pos_of_ne_zero (by intro h; rw [hk,h,mul_zero] at hk0;omega)
  have h1 : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hlog := log_half (by exact_mod_cast hp.two_le : (2:ℝ) ≤ p)
  have hval := congrArg Real.log he
  rw [log_pow,log_pow,hN,hk,Nat.cast_mul,Nat.cast_mul,mul_assoc,mul_assoc] at hval
  have hd := mul_left_cancel₀ (show (L:ℝ) ≠ 0 from by positivity) hval
  rw [hd]
  nlinarith

theorem degree_upper (hr : (p,σ,N,k) ∈ remaining) (ha : Side p σ N k A)
    (hu : (A.eval 1).natAbs = 1) (hN : N = L*E) (hk : k = L*H) :
    let M := log (2*(N:ℝ))
    6 ≤ M → A.natDegree ≤ (E:ℝ)^2*M^4 := by
  intro M hm
  obtain ⟨R,hR,he⟩ := scale_exists hr
  have hlow := log_radius hr hN hk he
  have hupp := radius_energy hr ha hu hR he
  have hd : (0:ℝ) < A.natDegree := by exact_mod_cast ha.pos
  have hn : (A.natDegree:ℝ) ≤ N := by exact_mod_cast ha.small
  have hlog : log (2*A.natDegree) ≤ M := log_le_log (by positivity) (by gcongr)
  have hs : sqrt (A.natDegree:ℝ) ≤ E*M^2 := by
    have h1 := mul_le_mul_of_nonneg_left hlow (sqrt_nonneg (A.natDegree:ℝ))
    have h2 := mul_le_mul_of_nonneg_left hupp (show (0:ℝ) ≤ E from by positivity)
    have h3 : 2*(6+log (2*A.natDegree)) ≤ M^2 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ E from by positivity)
    linarith
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  rw [Real.sq_sqrt hd.le,mul_pow,← pow_mul] at hsq
  exact hsq

theorem growth (hr : (p,σ,N,k) ∈ remaining) (ha : Side p σ N k A)
    (hu : (A.eval 1).natAbs = 1) (hN : N = L*E) (hk : k = L*H) :
    let M := log (2*(N:ℝ))
    100000000 ≤ M → (L:ℝ) ≤ A.natDegree*M^2 → (E:ℝ) ≤ (L:ℝ)^2*M^4 →
      M^10 ≤ E ∧ M^200 ≤ L ∧ A.natDegree ≤ (E:ℝ)^2*M^4 := by
  intro M hM h5 h7
  have hn : 0 < N := hr.2.2.1
  have hd := degree_upper hr ha hu hN hk (by change 6 ≤ M;linarith)
  have hh := transfer (by positivity : (0:ℝ) < N) rfl hM (by exact_mod_cast hN)
    (by positivity) (by positivity) h5 h7 hd
  exact ⟨hh.1,hh.2,hd⟩

#print axioms growth
end Trinomial.WindowGrowth
