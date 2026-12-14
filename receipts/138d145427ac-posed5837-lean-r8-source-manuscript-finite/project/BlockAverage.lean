import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Polynomial
namespace Trinomial.BlockAverage

variable {K : Type*} [Field K]


/-!
The constant term obstruction in Section 5 of Two-Criteria.
Here P is the polynomial in T^L obtained by summing over the roots.
-/

theorem coprime_at_one (G : K[X]) (h : G.eval 1 ≠ 0) :
    IsCoprime (X - 1) G := by
  have hd : (X - 1 : K[X]) ∣ G - C (G.eval 1) := by
    rw [← map_one (C : K →+* K[X]), dvd_iff_isRoot]
    simp [IsRoot.def]
  obtain ⟨Q,hQ⟩ := hd
  refine ⟨-(C (G.eval 1)⁻¹ * Q), C (G.eval 1)⁻¹, ?_⟩
  calc
    _ = C (G.eval 1)⁻¹ * (G - (X-1) * Q) := by ring
    _ = 1 := by rw [← hQ, sub_sub_cancel, ← map_mul, inv_mul_cancel₀ h, map_one]

theorem pullback_one (L : ℕ) (hL : (L : K) ≠ 0) (n : ℕ) (P : K[X])
    (hd : (X - 1)^n ∣ P.comp (X^L)) : (X - 1)^n ∣ P := by
  have hx : (X - 1 : K[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : K)
  have hg : IsCoprime (X - 1 : K[X]) (∑ i ∈ Finset.range L, X^i) := by
    apply coprime_at_one
    simpa [eval_geom_sum] using hL
  induction n generalizing P with
  | zero => simp
  | succ n ih =>
    have h1 : (X - 1 : K[X]) ∣ P.comp (X^L) :=
      dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) hd
    have h2 : (X - 1 : K[X]) ∣ P := by
      rw [← map_one (C : K →+* K[X]), dvd_iff_isRoot, IsRoot.def] at h1 ⊢
      simpa [eval_comp] using h1
    obtain ⟨Q, rfl⟩ := h2
    rw [pow_succ', mul_comp, sub_comp, X_comp, one_comp,
        ← mul_geom_sum, mul_assoc, mul_dvd_mul_iff_left hx] at hd
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih Q (hg.pow_left.dvd_of_dvd_mul_left hd))

theorem average_obstruction (e L : ℕ) (hL : (L : K) ≠ 0) (P : K[X]) (c : K)
    (hp : P.natDegree ≤ e) (h0 : P.eval 0 = 0)
    (hd : (X - 1)^(e+1) ∣ P.comp (X^L) + C c) : c = 0 := by
  have hcomp : (X - 1)^(e+1) ∣ (P + C c).comp (X^L) := by
    simpa [add_comp] using hd
  have hv := pullback_one L hL (e+1) _ hcomp
  have he : P + C c = 0 := by
    by_contra hne
    have hl := natDegree_le_of_dvd hv hne
    have hr : (P + C c).natDegree ≤ e :=
      natDegree_add_le_of_degree_le hp (by simp)
    have hdeg : (X - 1 : K[X]).natDegree = 1 := by
      simpa using natDegree_X_sub_C (1 : K)
    rw [natDegree_pow, hdeg, mul_one] at hl
    exact Nat.not_succ_le_self _ (hl.trans hr)
  simpa [h0] using congrArg (eval (0 : K)) he


theorem averaged_samples {ι : Type*} (S : Finset ι) (e L : ℕ)
    (hL : (L : K) ≠ 0) (P : K[X]) (F : ι → K[X]) (c : ι → K)
    (hp : P.natDegree ≤ e) (h0 : P.eval 0 = 0)
    (hav : ∑ i ∈ S, F i = P.comp (X ^ L))
    (hd : ∀ i ∈ S, (X - 1)^(e+1) ∣ F i + C (c i)) :
    ∑ i ∈ S, c i = 0 := by
  apply average_obstruction e L hL P _ hp h0
  rw [← hav, map_sum, ← Finset.sum_add_distrib]
  exact Finset.dvd_sum hd

theorem sum_of_local_constants (S : Finset K) (e L : ℕ) (hL : (L : K) ≠ 0)
    (D : K[X]) (c : K → K) (hdeg : D.natDegree ≤ e * L) (h0 : D.eval 0 = 0)
    (hpow : ∀ n : ℕ, ¬ L ∣ n → ∑ z ∈ S, z ^ n = 0)
    (hd : ∀ z ∈ S, (X - C z)^(e+1) ∣ D + C (c z)) :
    ∑ z ∈ S, c z = 0 := by
  have hl : L ≠ 0 := by intro h; simp [h] at hL
  have hlp := Nat.pos_of_ne_zero hl
  let H := ∑ z ∈ S, D.comp (C z * X)
  have hcoeff (n : ℕ) : H.coeff n = D.coeff n * ∑ z ∈ S, z ^ n := by
    simp [H, Finset.mul_sum]
  let P := contract L H
  have hp : P.natDegree ≤ e := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    have hn' : D.natDegree < n * L := lt_of_le_of_lt hdeg (Nat.mul_lt_mul_of_pos_right hn hlp)
    simp [P, coeff_contract hl, hcoeff, coeff_eq_zero_of_natDegree_lt hn']
  have hp0 : P.eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero]
    simp [P, coeff_contract hl, hcoeff, coeff_zero_eq_eval_zero, h0]
  have he : H = P.comp (X^L) := by
    rw [← expand_eq_comp_X_pow]
    ext n
    rw [coeff_expand hlp]
    split
    next hn => rw [show P = contract L H from rfl, coeff_contract hl, Nat.div_mul_cancel hn]
    next hn => rw [hcoeff, hpow n hn, mul_zero]
  apply averaged_samples S e L hL P (fun z => D.comp (C z * X)) c hp hp0 he
  intro z hz
  obtain ⟨Q,hQ⟩ := hd z hz
  have hg := congrArg (fun f : K[X] => f.comp (C z * X)) hQ
  rw [add_comp, C_comp, mul_comp, pow_comp, sub_comp, X_comp, C_comp] at hg
  rw [hg, show C z * X - C z = (X-1)*C z by ring, mul_pow, mul_assoc]
  exact dvd_mul_right _ _

theorem rotation_power_sum (S : Finset K) (w : K) (hw : w ≠ 0)
    (hrot : ∀ z ∈ S, w * z ∈ S) (n : ℕ) (hn : w^n ≠ 1) :
    ∑ z ∈ S, z ^ n = 0 := by
  classical
  have he : S.image (fun z => w * z) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      exact hrot a ha
    · rw [Finset.card_image_of_injective _ (mul_right_injective₀ hw)]
  have ha : w^n * (∑ z ∈ S, z ^ n) = ∑ z ∈ S, z ^ n := by
    calc
      _ = ∑ z ∈ S.image (fun z => w * z), z ^ n := by
        rw [Finset.sum_image (mul_right_injective₀ hw).injOn, Finset.mul_sum]
        simp only [mul_pow]
      _ = _ := by rw [he]
  exact (mul_eq_zero.mp (show (w^n-1) * (∑ z ∈ S, z ^ n) = 0 by
    rw [sub_mul, ha, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr hn)

theorem half_partition_impossible (S : Finset K) (e L : ℕ) (hL : (L : K) ≠ 0)
    (D : K[X]) (c : K → K) (hdeg : D.natDegree ≤ e * L) (h0 : D.eval 0 = 0)
    (w : K) (hw : w ≠ 0) (hrot : ∀ z ∈ S, w * z ∈ S)
    (hord : ∀ n : ℕ, w^n = 1 → L ∣ n)
    (hd : ∀ z ∈ S, (X - C z)^(e+1) ∣ D + C (c z))
    (hhalf : 2 * (∑ z ∈ S, c z) = (L : K)) : False := by
  have hpow := fun (n : ℕ) (hn : ¬ L ∣ n) =>
    rotation_power_sum S w hw hrot n (fun h => hn (hord n h))
  have h := sum_of_local_constants S e L hL D c hdeg h0 hpow hd
  rw [h, mul_zero] at hhalf
  exact hL hhalf.symm

#print axioms rotation_power_sum
#print axioms half_partition_impossible
#print axioms sum_of_local_constants
#print axioms averaged_samples
#print axioms coprime_at_one
#print axioms pullback_one
#print axioms average_obstruction

end Trinomial.BlockAverage
