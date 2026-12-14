import LocalBlock8Curve
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Translation to a primitive edge in positive characteristic

The exponent of the auxiliary parameter may be multiplied by a power g of
p. After this base change the successive corrections are honest monomials.
The last discrepancy has order m prime to p and strictly less than 2gh.
-/
noncomputable section
open Polynomial
namespace Trinomial.LocalBlock8
variable {p a P H h j h₀ : ℕ} {K : Type*} [Field K] [IsAlgClosed K]
  [hp : Fact p.Prime] [CharP K p] {z c : K}

def Approximation (p P H : ℕ) (z c : K) : Prop :=
  ∃ (Y : K[X]) (d : K) (m : ℕ), Y.coeff 0 = z ∧ d ≠ 0 ∧ H ≤ m ∧ m < 2*H ∧
    m*(P-1) < H*P ∧ ¬p ∣ m ∧
    C c * X^H * Y - (Y - C z)^P = C d * X^m

lemma approximation_step (ha : 0 < a) (heq : P = p^a) (hH : 0 < H)
    (hc : c ≠ 0) (hi : Approximation p P H z c) :
    Approximation p P (P*H) z c := by
  obtain ⟨Y,d,m,hy,hd,hm,hm2,hmp,hpm,hy'⟩ := hi
  have hpP : p ∣ P := by rw [heq]; exact dvd_pow_self p ha.ne'
  have hP : 2 ≤ P := hp.out.two_le.trans (Nat.le_of_dvd (by rw [heq]; exact pow_pos hp.out.pos _) hpP)
  have hP0 : 0 < P := by omega
  have hm0 : 0 < m := hH.trans_le hm
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq d hP0
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow hP0.ne'] at hb
    exact hd hb.symm
  let Y' := expand K P Y + C b * X^m
  refine ⟨Y',c*b,P*H+m,?_,mul_ne_zero hc hb0,by omega,?_,?_,?_,?_⟩
  · simp only [Y', coeff_add, coeff_expand hP0, dvd_zero, if_true, Nat.zero_div, hy,
      coeff_C_mul, coeff_X_pow, if_neg (Ne.symm hm0.ne'), mul_zero, add_zero]
  · have := Nat.mul_le_mul_right H hP
    omega
  · rw [Nat.mul_comm H P] at hmp
    have hl := Nat.mul_le_mul_left (P*H) hP0
    rw [Nat.add_mul, Nat.mul_sub, Nat.mul_one]
    omega
  · intro hbad
    exact hpm ((Nat.dvd_add_right (dvd_mul_of_dvd_left hpP H)).mp hbad)
  · have hex := congrArg (expand K P) hy'
    simp only [map_sub, map_mul, map_pow, expand_C, expand_X, ← pow_mul] at hex
    have hpow : (Y' - C z)^P = (expand K P Y - C z)^P + C d*X^(P*m) := by
      rw [show Y' - C z = (expand K P Y - C z) + C b * X^m by unfold Y'; ring]
      have hfrob (u v : K[X]) : (u+v)^P = u^P + v^P := by
        rw [heq, add_pow_char_pow]
      rw [hfrob, mul_pow, ← C_pow, hb, ← pow_mul, Nat.mul_comm m P]
    rw [hpow, C_mul, pow_add]
    unfold Y'
    linear_combination hex

lemma approximation_iterate (ha : 0 < a) (heq : P = p^a)
    (h₀pos : 0 < h₀) (hpn : ¬p ∣ h₀) (hz : z ≠ 0) (hc : c ≠ 0) (j : ℕ) :
    Approximation p P (P^j*h₀) z c := by
  have hP : 0 < P := by rw [heq]; exact pow_pos hp.out.pos _
  induction j with
  | zero =>
    rw [pow_zero, one_mul]
    refine ⟨C z, c*z, h₀, by simp, mul_ne_zero hc hz, le_rfl, by omega, ?_, hpn, ?_⟩
    · exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hP (by omega)) h₀pos
    · rw [sub_self, zero_pow hP.ne', sub_zero, C_mul]
      ring
  | succ j ih =>
    rw [pow_succ', Nat.mul_assoc]
    exact approximation_step ha heq (Nat.mul_pos (pow_pos hP j) h₀pos) hc ih

/-- No minimization of the ramification exponent is needed. -/
lemma approximation_exists (ha : 0 < a) (heq : P = p^a)
    (hh : 0 < h) (hz : z ≠ 0) (hc : c ≠ 0) :
    ∃ g, 0 < g ∧ Approximation p P (g*h) z c := by
  obtain ⟨j,h₀,hpn,hval⟩ := Nat.exists_eq_pow_mul_and_not_dvd hh.ne' p hp.out.ne_one
  have h₀pos : 0 < h₀ := Nat.pos_of_ne_zero (fun he => hpn (he ▸ dvd_zero _))
  have hj : j ≤ a*j := by simpa using Nat.mul_le_mul_right j ha
  refine ⟨p^(a*j-j),pow_pos hp.out.pos _,?_⟩
  rw [hval, ← Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hj, pow_mul, ← heq]
  exact approximation_iterate ha heq h₀pos hpn hz hc j

#print axioms approximation_exists
end Trinomial.LocalBlock8
