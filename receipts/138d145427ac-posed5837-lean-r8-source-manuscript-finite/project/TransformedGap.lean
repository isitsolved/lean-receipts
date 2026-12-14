import NoCircle
import FourierTraceTaylor

/-! §4. The transformation to Y. A reciprocal pair would give a root
on the reference circle, without any limiting argument. -/
noncomputable section
open Polynomial Real
open scoped ComplexConjugate
namespace Trinomial.FiniteApplication
variable {p N k E L H : ℕ} {s : ℤ} {A : ℤ[X]}

def auxY (Q E : ℕ) (z : ℂ) := (Q:ℂ)*(z⁻¹)^E

lemma auxY_formula (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hN : N=L*E) (hk : k=L*H) {z : ℂ} (hz : z ∈ (cpoly A).roots) :
    let y := auxY (p^H) E z
    y ≠ 0 ∧ y*z^E = ((p^H:ℕ):ℂ) ∧ z-1 = (s:ℂ)*y^L := by
  intro y
  have hp : 0 < p := (show p.Prime from hr.1).pos
  have hx := side_eq ha hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one (open_annulus hr hx).1)
  have hy : y*z^E = ((p^H:ℕ):ℂ) := by
    rw [show y = (↑(p^H:ℕ):ℂ)*(z⁻¹)^E from rfl,mul_assoc,inv_pow,
      inv_mul_cancel₀ (pow_ne_zero E hz0),mul_one]
  refine ⟨fun he => by rw [he,zero_mul] at hy; exact (by exact_mod_cast (pow_pos hp H).ne' : (↑(p^H:ℕ):ℂ) ≠ 0) hy.symm,
    hy,?_⟩
  apply mul_right_cancel₀ (pow_ne_zero N hz0)
  rw [mul_comm (z-1),hx,mul_assoc,hN,mul_comm L E,pow_mul,← mul_pow,hy,
    Nat.cast_pow,← pow_mul,mul_comm H L,hk]

theorem auxY_no_pair (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hN : N=L*E) (hk : k=L*H) {x z : ℂ} (hx : x ∈ (cpoly A).roots)
    (hz : z ∈ (cpoly A).roots) :
    auxY (p^H) E x ≠ (auxY (p^H) E z)⁻¹ := by
  let y := auxY (p^H) E x
  intro h
  have h' : auxY (p^H) E z = y⁻¹ := by rw [show y = _ from h,inv_inv]
  obtain ⟨hy0,hy,he⟩ := auxY_formula hr ha hN hk hx
  obtain ⟨_,hb,hb'⟩ := auxY_formula hr ha hN hk hz
  rw [h'] at hb hb'
  have hs : (s:ℂ)^2=1 := by
    rcases (show s=1 ∨ s= -1 from hr.2.1) with rfl|rfl <;> norm_num
  have hs1 : ‖(s:ℂ)‖=1 := by
    rcases (show s=1 ∨ s= -1 from hr.2.1) with rfl|rfl <;> norm_num
  have hxy : x = (s:ℂ)*y^L*z := by
    have h1 : (s:ℂ)*y^L*((s:ℂ)*(y⁻¹)^L) = 1 := by
      rw [mul_mul_mul_comm,← sq,hs,← mul_pow,mul_inv_cancel₀ hy0,one_pow,one_mul]
    rw [← hb',mul_sub,mul_one] at h1
    change x-1=(s:ℂ)*y^L at he
    linear_combination he - h1
  have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one (open_annulus hr (side_eq ha hz)).1)
  have hy' : ‖y‖^(N+2) = 1 := by
    have hu : y*x^E = y⁻¹*z^E := hy.trans hb.symm
    rw [hxy,mul_pow,← mul_assoc] at hu
    have hnorm := congrArg norm (mul_right_cancel₀ (pow_ne_zero E hz0) hu)
    rw [norm_mul,norm_pow,norm_mul,hs1,one_mul,norm_pow,norm_inv] at hnorm
    rw [pow_add,hN,pow_mul,sq,mul_comm _ (‖y‖*‖y‖),mul_assoc,hnorm,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (show y ≠ 0 from hy0))]
  have h1 : ‖y‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) (by norm_num) (show N+2 ≠ 0 by omega)).mp
    rw [hy',one_pow]
  have hn : 0 < N := hr.2.2.1
  obtain ⟨R,hr1,hR⟩ := scale_exists hr
  apply no_circle hr ha hr1 hR hx
  apply (pow_left_inj₀ (norm_nonneg _) (by linarith : 0 ≤ R) hn.ne').mp
  have hu := norm_eq hr.2.1 (side_eq ha hx)
  change x-1=(s:ℂ)*y^L at he
  rwa [he,norm_mul,hs1,norm_pow,h1,one_pow,one_mul,mul_one,← hR] at hu

lemma auxY_log (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hN : N=L*E) (hk : k=L*H) {z : ℂ} (hz : z ∈ (cpoly A).roots)
    (hm : 2 ≤ log (2*(N:ℝ))) :
    |log ‖auxY (p^H) E z‖| ≤ 2*log (2*(N:ℝ))/L := by
  have hn : 0 < N := hr.2.2.1
  have hL : 0 < L := by
    apply Nat.pos_of_ne_zero
    intro heq
    rw [hN,heq,zero_mul] at hn
    omega
  have he := side_eq ha hz
  have hv := open_annulus hr he
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have ht : 1-z⁻¹ ≠ 0 := by
    have hi : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hv.1
    exact sub_ne_zero.mpr (fun h => by rw [← h,norm_one] at hi;linarith)
  have hs : ‖(s:ℂ)‖=1 := by
    rcases (show s=1 ∨ s= -1 from hr.2.1) with rfl|rfl <;> norm_num
  have hw := congrArg norm (auxY_formula hr ha hN hk hz).2.2
  rw [norm_mul,hs,one_mul,norm_pow] at hw
  have hx : z-1 = z*(1-z⁻¹) := by rw [mul_sub,mul_one,mul_inv_cancel₀ hz0]
  have hb := FourierTrace.radial_log hr he
  have hzn := log_nonneg hv.1.le
  have hzu := log_le_sub_one_of_pos (lt_trans zero_lt_one hv.1)
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hg := log_le_log (show (0:ℝ)<2*(N+1) by positivity)
      (show (2:ℝ)*(N+1) ≤ 2*(2*N) by linarith)
  rw [log_mul (by norm_num) (by positivity : (2:ℝ)*N ≠ 0)] at hg
  rw [le_div_iff₀ (by positivity : (0:ℝ)<L),mul_comm,← abs_of_nonneg (Nat.cast_nonneg L : (0:ℝ) ≤ L),
    ← abs_mul,← log_pow,← hw,hx,norm_mul,log_mul (norm_ne_zero_iff.mpr hz0) (norm_ne_zero_iff.mpr ht)]
  exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hzn];linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])

#print axioms auxY_no_pair
#print axioms auxY_log
end Trinomial.FiniteApplication
