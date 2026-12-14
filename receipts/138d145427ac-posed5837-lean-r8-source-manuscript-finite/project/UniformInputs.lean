import FourierData

/-! §5. Construct the numerical data for uniform approximation from the
parameters of the actual side. The trace scale is controlled both by
the total degree and by the reduced exponent. -/
noncomputable section
open Polynomial Real Trinomial.FiniteApplication Trinomial.FourierTrace Trinomial.FinalWindow
namespace Trinomial.Uniform
variable {p N k L E H n : ℕ} {s : ℤ} {A : ℤ[X]}

lemma scale_pair (ha : Side p s N k A) (hm : 100000000 ≤ Mlog N)
    (hd : (A.natDegree:ℝ) ≤ (E:ℝ)^2 * Mlog N ^ 5) :
    scale A N ≤ Mlog N * √(N:ℝ) ∧ scale A N ≤ E * Mlog N ^ 4 := by
  let M := Mlog N
  change 100000000 ≤ M at hm
  change (A.natDegree:ℝ) ≤ (E:ℝ)^2 * M ^ 5 at hd
  have h0 : 0 < M := by linarith
  have h1 : 0 ≤ (E:ℝ) := by positivity
  have hx : scale A N ≤ 180*√((A.natDegree:ℝ)*M) :=
    mul_le_mul_of_nonneg_right WindowBridge.scale_bound (sqrt_nonneg _)
  constructor
  · have hN : (A.natDegree:ℝ) ≤ N := by exact_mod_cast ha.small
    have h180 : 180*√M ≤ M := by
      apply le_of_pow_le_pow_left₀ (n:=2) (by decide) h0.le
      rw [mul_pow,sq_sqrt h0.le]
      nlinarith
    calc
      _ ≤ 180*√((A.natDegree:ℝ)*M) := hx
      _ ≤ 180*√((N:ℝ)*M) := by gcongr
      _ = 180*√M*√(N:ℝ) := by rw [mul_comm (N:ℝ),sqrt_mul h0.le,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right h180 (sqrt_nonneg _)
  · have hroot : √((A.natDegree:ℝ)*M) ≤ E*M^3 := by
      apply (sqrt_le_left (by positivity)).mpr
      calc
        _ ≤ (E:ℝ)^2*M^5*M := by gcongr
        _ = _ := by ring
    calc
      _ ≤ 180*√((A.natDegree:ℝ)*M) := hx
      _ ≤ 180*(E*M^3) := by gcongr
      _ ≤ M*(E*M^3) := by gcongr;linarith
      _ = E*M^4 := by ring

lemma step_pair {M : ℝ} (hN : N=L*E) (hm : 100000000 ≤ M)
    (he : M^10 ≤ E) (hL : 1 ≤ (L:ℝ)) (hb : log ((p:ℝ)^k) ≤ 3*L*M)
    (hn' : (n:ℝ) ≤ M^2) :
    step N n * log ((p:ℝ)^k) ≤ 6*M^3/E ∧ step N n * log ((p:ℝ)^k) ≤ 1/2 := by
  have h0 : 0 < M := by linarith
  have h1 : 1 ≤ M := by linarith
  have he0 : 0 < (E:ℝ) := lt_of_lt_of_le (by positivity) he
  have hL0 : 0 < (L:ℝ) := lt_of_lt_of_le (by positivity) hL
  have hw : (L:ℝ)*E ≤ N+1 := by rw [hN,Nat.cast_mul];linarith
  have hstep : step N n * log ((p:ℝ)^k) ≤ 6*M^3/E := by
    rw [step,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) he0]
    calc
      _ ≤ 2*n*(3*L*M)*E := by gcongr
      _ ≤ 2*M^2*(3*L*M)*E := by gcongr
      _ = 6*M^3*((L:ℝ)*E) := by ring
      _ ≤ _ := by gcongr
  refine ⟨hstep,hstep.trans ?_⟩
  rw [div_le_iff₀ he0]
  have haux : 12*M^3 ≤ E := by
    calc
      _ ≤ M*M^3 := by gcongr;linarith
      _ = M^4 := by ring
      _ ≤ _ := (pow_le_pow_right₀ h1 (by decide : 4 ≤ 10)).trans he
  linarith

theorem make_base (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hN : N=L*E) (hk : k=L*H) (hm : 100000000 ≤ Mlog N)
    (he : Mlog N ^ 10 ≤ E) (hL : 1 ≤ (L:ℝ)) (hl : log ((p:ℝ)^H) ≤ 3*Mlog N)
    (hd : (A.natDegree:ℝ) ≤ (E:ℝ)^2 * Mlog N ^ 5)
    (hn : 1 ≤ n) (hn' : (n:ℝ) ≤ Mlog N ^ 2)
    {U : ℝ} (hu : 1 ≤ U) (hf : U^4 = L) :
    Base p N k n A (Mlog N) E L U := by
  have hp : p.Prime := hr.1
  have hk0 : 0 < k := hr.2.2.2.1
  have hH : 0 < H := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hk;omega)
  have hH1 : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hhalf : 1/2 ≤ log ((p:ℝ)^H) := by
    rw [log_pow]
    nlinarith [log_half (by exact_mod_cast hp.two_le : (2:ℝ) ≤ p)]
  have hlog : log ((p:ℝ)^k) = L*log ((p:ℝ)^H) := by
    rw [hk,mul_comm L H,pow_mul,log_pow]
  have hblo : (L:ℝ)/2 ≤ log ((p:ℝ)^k) := by
    rw [hlog]
    linarith [mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg L)]
  have hbhi : log ((p:ℝ)^k) ≤ 3*L*Mlog N := by
    rw [hlog]
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg L)]
  have hheight : |offset A| ≤ log ((p:ℝ)^k) := by
    rw [hlog]
    exact WindowBridge.offset_bound hr ha hk
  obtain ⟨hkn,hshort⟩ := short_parameters hr hN hk hm he hl hn'
  obtain ⟨hsmall,hstep⟩ := step_pair hN hm he hL hbhi hn'
  obtain ⟨hsN,hsE⟩ := scale_pair ha hm hd
  exact ⟨⟨s,hr,ha⟩,rfl,hm,hn,hn',by exact_mod_cast hN,he,hL,hu,hf,hblo,hbhi,
    hd,hheight,hshort,hkn,hsmall,hstep,hsN,hsE⟩

theorem make_data (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hN : N=L*E) (hk : k=L*H) (hm : 100000000 ≤ Mlog N)
    (he : Mlog N ^ 10 ≤ E) (hL : Mlog N ^ 200 ≤ L) (hl : log ((p:ℝ)^H) ≤ 3*Mlog N)
    (hd : (A.natDegree:ℝ) ≤ (E:ℝ)^2 * Mlog N ^ 5)
    (hn : 1 ≤ n) (hn' : (n:ℝ) ≤ Mlog N ^ 2)
    {U : ℝ} (hu : Mlog N ^ 50 ≤ U) (hf : U^4 = L) (hrel : U*Mlog N ^ 40 ≤ E) :
    Data p N k n A (Mlog N) E L U := by
  have hm1 : 1 ≤ Mlog N := by linarith
  have hl1 : 1 ≤ (L:ℝ) := (one_le_pow₀ hm1).trans hL
  have hu1 : 1 ≤ U := (one_le_pow₀ hm1).trans hu
  exact ⟨make_base hr ha hN hk hm he hl1 hl hd hn hn' hu1 hf,hL,hu,hrel⟩

#print axioms make_base
#print axioms make_data
end Trinomial.Uniform
