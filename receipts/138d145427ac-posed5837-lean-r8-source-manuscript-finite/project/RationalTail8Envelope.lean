import RationalTail8Loss

/-!
§12. A single absolute base for the error in (26). The outer contribution
retains a gain of H² in the base, as required at scale h = H⁴.
-/
noncomputable section
open Trinomial.ResidueRecovery Trinomial.CommutatorError
namespace Trinomial.RationalTail

lemma squareMass_nonneg : 0 ≤ squareMass := tsum_nonneg (fun _ => by positivity)

lemma base_large : 192 ≤ tailBase := by
  unfold tailBase growthBase
  linarith [Real.add_one_le_exp 1]

lemma residueBase_pos : 0 < residueBase := by
  unfold residueBase interpolationBase tailBase growthBase
  positivity

def outerWeight (U c t : ℝ) := (4*U+c*(1+t))*squareMass

lemma outerWeight_nonneg {U c t : ℝ} (hU : 0 ≤ U) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    0 ≤ outerWeight U c t := mul_nonneg (by positivity) squareMass_nonneg

lemma tail_le {H h T : ℕ} (hH : 0 < H) (hh : H+4 ≤ h) (ht0 : 0 < T)
    (hT : (T:ℝ) ≤ 4^h) (hlo : H^2*h ≤ 5*T)
    {U c t : ℝ} (hU : 0 ≤ U) (hc : 0 < c) (ht : 0 ≤ t) :
    tailScale h T (outerCost H T (2^H) U c t) * squareMass ≤
      outerWeight U c t * (tailBase/(H:ℝ)^2)^h := by
  have hq : 24*(h:ℝ)/T ≤ 120/(H:ℝ)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hx : (H:ℝ)^2*h ≤ 5*T := by exact_mod_cast hlo
    linarith
  have he (B : ℝ) : tailScale h T B = B*T*(24*(h:ℝ)/T)^h := by
    rw [tailScale,div_pow,show (T:ℝ)^h = (T:ℝ)^(h-1)*T by
      rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    field_simp
  have hB := outer_le hh hT hU hc.le ht
  have h0 := outer_nonneg H T (2^H) hU hc ht
  have hs := squareMass_nonneg
  rw [he]
  calc
    _ ≤ (4*U+c*(1+t))*growthBase^h * 4^h * (120/(H:ℝ)^2)^h * squareMass := by
      have hg : 0 < growthBase := by unfold growthBase; positivity
      gcongr
    _ = _ := by
      unfold outerWeight tailBase
      rw [mul_div_assoc (growthBase*4),mul_pow (growthBase*4),mul_pow growthBase]
      ring

def envelope (H : ℕ) (U c t E δ : ℝ) :=
  residueBase^(H^4)*(E+δ) + outerWeight U c t*(residueBase/(H:ℝ)^2)^(H^4)

/-- Local errors grow by at most residueBase^h. The exterior error has factor
(residueBase / H²)^h, with residueBase independent of the data and the scales. -/
theorem loss_bound {H A T r : ℕ} (hH : 0 < H) (hh : H+4 ≤ r+1) (hA : A ≤ r+1)
    (ht0 : 0 < T) (hT : (T:ℝ) ≤ 4^(r+1)) (hlo : H^2*(r+1) ≤ 5*T)
    {U c t E δ : ℝ} (hU : 0 ≤ U) (hc : 0 < c) (ht : 0 ≤ t)
    (hE : 0 ≤ E) (hδ : 0 ≤ δ) :
    loss H A (2^H) T r U c t E δ ≤
      residueBase^(r+1)*(E+δ) + outerWeight U c t*(residueBase/(H:ℝ)^2)^(r+1) := by
  have h1 := local_le hT hE hδ
  have h2 := tail_le hH hh ht0 hT hlo hU hc ht
  have h3 := h1.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) base_large _) (add_nonneg hE hδ))
  have hB := outer_nonneg H T (2^H) hU hc ht
  have hs := squareMass_nonneg
  unfold loss
  refine (cost_le (by omega) hA ?_).trans ?_
  · unfold nodeError lemma3Error tailScale
    positivity
  · have hi : 0 ≤ interpolationBase := by unfold interpolationBase;positivity
    refine le_trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (add_le_add h3 h2))
      (pow_nonneg hi (r+1))) (le_of_eq ?_)
    · unfold nodeError lemma3Error
      ring
    · unfold residueBase
      rw [mul_pow interpolationBase, mul_div_assoc interpolationBase,
        mul_pow interpolationBase]
      ring

theorem scaleLoss_le {H : ℕ} (hH : 90 ≤ H)
    {U c t E δ : ℝ} (hU : 0 ≤ U) (hc : 0 < c) (ht : 0 ≤ t)
    (hE : 0 ≤ E) (hδ : 0 ≤ δ) :
    scaleLoss H U c t E δ ≤ envelope H U c t E δ := by
  have h2 : H+5 ≤ H^2 := by nlinarith
  have h4 : H^2 ≤ H^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h6 : H^4 ≤ H^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have ht4 : (H^6/4:ℕ) ≤ 4^(H^4) := by
    have hm : H^4 ≤ 2^(H^4) := Nat.lt_two_pow_self.le
    calc
      _ ≤ H^6 := Nat.div_le_self _ _
      _ ≤ H^8 := Nat.pow_le_pow_right (by omega) (by decide)
      _ = (H^4)^2 := by rw [← pow_mul]
      _ ≤ (2^(H^4))^2 := Nat.pow_le_pow_left hm _
      _ = 4^(H^4) := by rw [← pow_mul,pow_mul'];rfl
  have hpow : H^4-1+1 = H^4 := by omega
  have hlo : H^2*(H^4-1+1) ≤ 5*(H^6/4) := by
    rw [hpow,← pow_add]
    norm_num
    omega
  have hx := loss_bound (H:=H) (A:=H^2) (r:=H^4-1) (T:=H^6/4) (by omega) (by omega)
    (by omega) (by omega) (by rw [hpow]; exact_mod_cast ht4) hlo hU hc ht hE hδ
  rw [hpow] at hx
  exact hx

#print axioms tail_le
#print axioms scaleLoss_le
end Trinomial.RationalTail
