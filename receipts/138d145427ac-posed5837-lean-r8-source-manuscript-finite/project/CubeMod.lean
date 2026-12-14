import CubeData
import Mathlib.Algebra.Polynomial.Derivative
import AllTwo
noncomputable section
open Polynomial Finset
namespace Trinomial.Cubic

set_option maxHeartbeats 1600000

abbrev M := Int.castRingHom (ZMod 3)

lemma multiple_three {P : ℤ[X]} (hp : P.map M = 0) : C (3 : ℤ) ∣ P := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  have e := congrArg (fun T : (ZMod 3)[X] => T.coeff i) hp
  simp only [coeff_map,coeff_zero] at e
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp e

lemma lift_three {P Z : ℤ[X]} (hp : Z.map M ∣ P.map M) :
    ∃ Q R : ℤ[X], P = Z*Q + C 3*R := by
  obtain ⟨q,hq⟩ := hp
  obtain ⟨Q,rfl⟩ := Polynomial.map_surjective M (ZMod.intCast_surjective (n:=3)) q
  obtain ⟨R,hR⟩ := multiple_three (P := P - Z*Q) (by rw [Polynomial.map_sub,
    Polynomial.map_mul,hq,sub_self])
  exact ⟨Q,R,by linear_combination hR⟩

lemma three_vanish : M 3 = 0 := by change ((3 : ℤ) : ZMod 3) = 0; decide

lemma no_lift {Z Q R : ℤ[X]} (hz : Prime (Z.map M))
    (hh : C 3 = Z*Q + C 3 * (C 3 * R)) : False := by
  have hm := congrArg (Polynomial.map M) hh
  simp only [Polynomial.map_add, Polynomial.map_mul,map_C,three_vanish,C_0,zero_mul,add_zero] at hm
  obtain ⟨L,hL⟩ := multiple_three (mul_eq_zero.mp hm.symm |>.resolve_left hz.ne_zero)
  have hu : (1 : ℤ[X]) = Z*L + C 3 * R := by
    apply mul_left_cancel₀ (show C (3:ℤ) ≠ 0 by simp)
    rw [hL] at hh
    linear_combination hh
  have he := congrArg (Polynomial.map M) hu
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_one,map_C,three_vanish,C_0,
    zero_mul,add_zero] at he
  exact hz.not_isUnit (isUnit_iff_exists_inv.mpr ⟨L.map M,he.symm⟩)

lemma no_joint {A B H : ℤ[X]} (hf : X * H^3 - C 3 = A*B)
    {z : (ZMod 3)[X]} (hz : Prime z) (ha : z ∣ A.map M) (hb : z ∣ B.map M)
    (hc : z ∣ H.map M) : False := by
  obtain ⟨Z,rfl⟩ := Polynomial.map_surjective M (ZMod.intCast_surjective (n:=3)) z
  obtain ⟨U,V,hu⟩ := lift_three ha
  obtain ⟨W,T,hw⟩ := lift_three hb
  obtain ⟨K,L,hk⟩ := lift_three hc
  have hdv : Z ∣ C 3 - C 3 * (C 3 * (X * L^2 * H - V*T)) := by
    have ha' : Z ∣ A*B - C 3 * (C 3 * (V*T)) := by
      refine ⟨U*B + C 3*V*W, ?_⟩
      rw [hu,hw]
      ring
    have hh' : Z ∣ X*H^3 - C 3 * (C 3 * (X * L^2 * H)) := by
      refine ⟨X*H*K*(H+C 3*L), ?_⟩
      rw [hk]
      ring
    convert dvd_sub hh' ha' using 1
    linear_combination -hf
  obtain ⟨Q,hQ⟩ := hdv
  exact no_lift hz (Q:=Q) (R:=X*L^2*H-V*T) (by linear_combination hQ)

namespace Data
variable {d : ℕ} {A B : ℤ[X]} (h : Data d 3 A B)
include h

lemma mod_prod :
    A.map M * B.map M = X * ((X^d+1 : ℤ[X]).map M)^3 := by
  rw [← Polynomial.map_mul,← h.hf,tri,Polynomial.map_sub,Polynomial.map_mul,
    map_X,Polynomial.map_pow,map_C]
  norm_num [M]
  decide

lemma coprime_three : IsCoprime (A.map M) (B.map M) := by
  apply isCoprime_of_prime_dvd (fun hh => (h.hm.map M).ne_zero hh.1)
  intro z hz ha hb
  rcases hz.dvd_or_dvd (show z ∣ X * ((X^d+1 : ℤ[X]).map M)^3 by
    rw [← h.mod_prod]; exact dvd_mul_of_dvd_left ha _) with hx|hx
  · have e := X_dvd_iff.mp (dvd_trans (hz.irreducible.dvd_symm prime_X.irreducible hx) ha)
    rw [coeff_map] at e
    rcases h.hu with hu|hu <;> rw [hu] at e <;> simp at e
  · exact no_joint (H:=X^d+1) (by simpa [tri] using h.hf) hz ha hb (hz.dvd_of_dvd_pow hx)

lemma derivs : derivative (A.map M) = 0 ∧ X * derivative (B.map M) = B.map M := by
  have hX : X ∣ B.map M := by
    refine (prime_X.dvd_or_dvd (show X ∣ A.map M * B.map M by
      rw [h.mod_prod]; exact dvd_mul_right _ _)).resolve_left ?_
    rw [X_dvd_iff,coeff_map]
    rcases h.hu with u|u <;> simp [u]
  have hh := congrArg derivative h.mod_prod
  have h3 : ((3 : ℕ) : ZMod 3) = 0 := by decide
  rw [derivative_mul,derivative_mul,derivative_pow,derivative_X,one_mul,h3,
    C_0,zero_mul,zero_mul,mul_zero,add_zero] at hh
  have hdiv : A.map M ∣ ((X^d+1 : ℤ[X]).map M)^3 := by
    obtain ⟨Q,hQ⟩ := hX
    refine ⟨Q, mul_left_cancel₀ X_ne_zero ?_⟩
    rw [← h.mod_prod,hQ]; ring
  rw [← hh] at hdiv
  have hdd := h.coprime_three.dvd_of_dvd_mul_right
    ((dvd_add_left (dvd_mul_right _ _)).mp hdiv)
  have hder : derivative (A.map M) = 0 := by
    by_contra hn
    have hp : (A.map M).natDegree ≠ 0 := by rw [h.hm.natDegree_map]; exact Nat.ne_of_gt h.ha
    exact (natDegree_derivative_lt hp).not_ge (natDegree_le_of_dvd hdd hn)
  refine ⟨hder, ?_⟩
  rw [hder,zero_mul,zero_add] at hh
  apply mul_left_cancel₀ (h.hm.map M).ne_zero
  rw [← mul_assoc,mul_comm (A.map M) X,mul_assoc,hh,← h.mod_prod]

omit h in
lemma euler_coeff (P : (ZMod 3)[X]) (i : ℕ) :
    (X * derivative P).coeff i = P.coeff i * i := by
  cases i with
  | zero => simp
  | succ k => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]

lemma sparseA (i : ℕ) (hi : i % 3 ≠ 0) : M (A.coeff i) = 0 := by
  have e := euler_coeff (A.map M) i
  rw [h.derivs.1,mul_zero,Polynomial.coeff_zero,coeff_map] at e
  refine (mul_eq_zero.mp e.symm).resolve_right ?_
  rw [ZMod.natCast_eq_zero_iff]
  omega

lemma sparseB (i : ℕ) (hi : i % 3 ≠ 1) : M (B.coeff i) = 0 := by
  have e := euler_coeff (B.map M) i
  rw [h.derivs.2,coeff_map] at e
  have hn : (i : ZMod 3) ≠ 1 := by
    intro he
    have he' := congrArg ZMod.val he
    simp [ZMod.val_natCast] at he'
    exact hi he'
  by_contra hne
  exact hn (mul_left_cancel₀ hne (e.symm.trans (mul_one _).symm))

lemma sparseFlip (i : ℕ) (hi : i % 3 ≠ 1) : (3 : ℤ) ∣ (flip A B).coeff i := by
  have hd : A.natDegree % 3 = 0 := by
    by_contra hn
    have e := h.sparseA _ hn
    rw [h.hm.coeff_natDegree,map_one] at e
    exact one_ne_zero e
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
  change M ((flip A B).coeff i) = 0
  rw [flip,coeff_C_mul,map_mul,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l => A.reverse.coeff k * B.coeff l) i,map_sum]
  refine mul_eq_zero_of_right _ (sum_eq_zero ?_)
  intro k hk
  rw [mem_range] at hk
  rw [map_mul,coeff_reverse]
  by_cases hk' : k ≤ A.natDegree
  · rw [revAt_le hk']
    by_cases he : (i-k)%3 = 1
    · rw [h.sparseA _ (by omega),zero_mul]
    · rw [h.sparseB _ he,mul_zero]
  · rw [revAt_eq_self_of_lt (by omega : A.natDegree < k),
      coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < k),map_zero,zero_mul]
#print axioms sparseFlip

end Data
end Trinomial.Cubic
