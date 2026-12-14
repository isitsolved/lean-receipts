import RadiusEnergy

/-! §2. A root exactly on the reference circle forces one of the two
quadratic exceptional families. -/
noncomputable section
open Polynomial
open scoped ComplexConjugate
namespace Trinomial.FiniteApplication
variable {p N k : ℕ} {s : ℤ} {A : ℤ[X]}

lemma pow_remainder {w : ℂ} {d : ℕ} (hw : w^d = 1) (n : ℕ) : w^n = w^(n%d) := by
  conv => lhs; rw [← Nat.mod_add_div n d,pow_add,pow_mul,hw,one_pow,mul_one]

lemma half_degree_exception (hs : s=1 ∨ s= -1) (hp : p=2 ∨ p=3)
    {w : ℂ} (hw : (w+1)^2 = p*w) (hw' : w^(k+1) = (s:ℂ)) : exceptional p s (2*k) k := by
  rcases hp with rfl|rfl
  · have h2 : w^2 = -1 := by push_cast at hw;linear_combination hw
    have h4 : w^4 = 1 := by rw [show 4=2*2 from rfl,pow_mul,h2];norm_num
    rw [pow_remainder h4] at hw'
    refine Or.inr (Or.inr (Or.inl ⟨rfl,rfl,?_⟩))
    have h : (k+1)%4 < 4 := Nat.mod_lt _ (by decide)
    generalize (k+1)%4 = r at *
    rcases hs with rfl|rfl <;> interval_cases r <;> simp only [Int.cast_one,Int.cast_neg,pow_zero,pow_one,h2] at hw' <;>
      grind
  · have h2 : w^2 = w-1 := by push_cast at hw;linear_combination hw
    have h3 : w^3 = -1 := by linear_combination (w+1)*h2
    have h6 : w^6 = 1 := by rw [show 6=3*2 from rfl,pow_mul,h3];norm_num
    rw [pow_remainder h6] at hw'
    refine Or.inr (Or.inr (Or.inr ⟨rfl,rfl,?_⟩))
    have h : (k+1)%6 < 6 := Nat.mod_lt _ (by decide)
    generalize (k+1)%6 = r at *
    have h4 : w^4 = -w := by rw [show 4=3+1 from rfl,pow_succ,h3];ring
    have h5 : w^5 = 1-w := by rw [show 5=3+2 from rfl,pow_add,h3,h2];ring
    rcases hs with rfl|rfl <;> interval_cases r <;> simp only [Int.cast_one,Int.cast_neg,pow_zero,pow_one,h2,h3,h4,h5] at hw' <;>
      grind

theorem no_circle (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    {R : ℝ} (hR : 1 < R) (he : R^N = (p:ℝ)^k) {z : ℂ}
    (hz : z ∈ (cpoly A).roots) : ‖z‖ ≠ R := by
  intro h
  have hp : p.Prime := hr.1
  have hs : s=1 ∨ s= -1 := hr.2.1
  have hn : 0 < N := hr.2.2.1
  have hk : 0 < k := hr.2.2.2.1
  have hs' : (s:ℂ)^2 = 1 := by rcases hs with rfl|rfl <;> norm_num
  have hR0 : (R:ℂ) ≠ 0 := by exact_mod_cast (lt_trans zero_lt_one hR).ne'
  have hR' : (R:ℂ)^N = (p:ℂ)^k := by exact_mod_cast he
  have h0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hx := side_eq ha hz
  let y := z/(R:ℂ)
  have hy : (R:ℂ)*y = z := mul_div_cancel₀ _ hR0
  have hf : (R:ℂ)*y^(N+1)-y^N-(s:ℂ) = 0 := by
    rw [pow_succ,mul_left_comm,hy]
    apply mul_left_cancel₀ (pow_ne_zero N hR0)
    rw [mul_zero,mul_sub,mul_sub,← mul_assoc,← mul_pow,hy,hR']
    linear_combination hx
  have hny : ‖y‖ = 1 := by
    rw [show y = z/(R:ℂ) from rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < R),h,div_self (by linarith)]
  have hy0 : y ≠ 0 := div_ne_zero h0 hR0
  have hc : conj y = y⁻¹ := by
    apply mul_left_cancel₀ hy0
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hny,mul_inv_cancel₀ hy0];norm_num
  have hi := congrArg (conj : ℂ → ℂ) hf
  simp only [map_sub,map_mul,map_pow,map_intCast,map_zero,Complex.conj_ofReal,hc] at hi
  have hd := Scaled.scale_dvd hp hn hy0 hR0 hs' hR' hf hi
  have hNk : N=2*k := by
    obtain ⟨a,ha'⟩ := hd
    have hlt := (box hr).1
    have ha1 : a ≤ 1 := by
      by_contra! hh
      have := Nat.mul_le_mul_left N (show 2 ≤ a by omega)
      nlinarith
    rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl <;> simp at ha' <;> omega
  have hR2 : R^2 = (p:ℝ) := by
    apply (pow_left_inj₀ (by positivity) (by positivity) hk.ne').mp
    rwa [← pow_mul,← hNk]
  have h23 : p=2 ∨ p=3 := by
    have hlt : R < 2 := h ▸ (open_annulus hr hx).2
    have hh : (p:ℝ) < 4 := by nlinarith
    have hh' : p < 4 := by exact_mod_cast hh
    have := hp.two_le
    omega
  have hpair := (Scaled.pair_power hy0 hR0 hs' hf hi).2
  have hz' : z^2 = (p:ℂ)*(z-1) := by
    have he' : (R:ℂ)^2 = (p:ℂ) := by exact_mod_cast hR2
    rw [← he',← hy,mul_pow]
    congr 1
    rw [hpair,add_mul,inv_mul_cancel₀ hy0]; ring
  have hw : (z-1)^(k+1) = (s:ℂ) := by
    rw [hNk,pow_mul,hz',mul_pow,mul_assoc,← pow_succ,mul_comm (s:ℂ)] at hx
    exact mul_left_cancel₀ (pow_ne_zero _ (by exact_mod_cast hp.ne_zero : (p:ℂ) ≠ 0)) hx
  apply hr.2.2.2.2.1
  rw [hNk]
  exact half_degree_exception hs h23 (by simpa using hz') hw

#print axioms no_circle
end Trinomial.FiniteApplication
