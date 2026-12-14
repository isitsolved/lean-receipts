import CubeEdges

noncomputable section
open Polynomial Finset
namespace Trinomial.Cubic.Data

set_option maxHeartbeats 1400000

private abbrev red13 := Int.castRingHom (ZMod 13)

private lemma period13 {x : ZMod 13} (hx : x ^ 3 = 1) (n : ℕ) :
    x ^ n = x ^ (n % 3) := by
  calc x ^ n = x ^ (n % 3 + 3 * (n / 3)) := by rw [Nat.mod_add_div]
       _ = x ^ (n % 3) := by rw [pow_add, pow_mul, hx, one_pow, mul_one]

private def norm13 (P : ℤ[X]) : ZMod 13 := P.eval₂ red13 9 * P.eval₂ red13 3

private lemma norm13_tri (d : ℕ) :
    norm13 (tri d 3) = 6 ∨ norm13 (tri d 3) = 7 := by
  unfold norm13 tri
  simp only [eval₂_sub, eval₂_mul, eval₂_pow, eval₂_add, eval₂_one, eval₂_X, eval₂_C]
  rw [period13 (by decide : (9 : ZMod 13)^3 = 1) d,
    period13 (by decide : (3 : ZMod 13)^3 = 1) d]
  rcases (show d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 by omega) with hh|hh|hh <;>
    rw [hh] <;> decide

private lemma norm13_corr {d : ℕ} {A B : ℤ[X]} (h : Data d 3 A B) :
    norm13 (flip A B) = norm13 (tri d 3) := by
  let _ : Invertible (3 : ZMod 13) := ⟨9, by decide, by decide⟩
  have hconv (P : ℤ[X]) (hp : P.natDegree ≤ 3*d+1) :
      norm13 P = (P * P.reflect (3*d+1)).eval₂ red13 9 * 3^(3*d+1) := by
    rw [norm13, eval₂_mul, mul_assoc]
    exact congrArg (fun x => P.eval₂ red13 9 * x)
      (eval₂_reflect_mul_pow red13 3 (3*d+1) P hp).symm
  rw [hconv _ h.deg_flip, hconv _ (tri_monic h.hd).2.le, h.corr]

private lemma eval13_sparse {d : ℕ} {A B : ℤ[X]} (h : Data d 3 A B) {t : ℕ}
    (ht : 0 < t) (htn : t ≤ 3*d+1)
    (hs : ∀ i, 0 < i → i ≤ 3*d+1 → i % 3 ≠ 1 → i ≠ t → (flip A B).coeff i = 0)
    {x : ZMod 13} (hx : x^3 = 1) :
    (flip A B).eval₂ red13 x =
      red13 (A.coeff 0 * 5) * x + red13 (-3) * (1-x) +
      red13 ((flip A B).coeff t) * (x^(t % 3)-x) := by
  have hi (i : ℕ) (hh : i ∈ range (3*d+2)) :
      red13 ((flip A B).coeff i) * x^i =
        red13 ((flip A B).coeff i) * x +
        (if i = 0 then red13 (-3) * (1-x) else 0) +
        (if i = t then red13 ((flip A B).coeff t) * (x^(t % 3)-x) else 0) := by
    by_cases hz : i = 0
    · subst i
      rw [h.coeff_zero,if_pos rfl,if_neg ht.ne,pow_zero]
      norm_num
      ring
    rw [if_neg hz,add_zero]
    by_cases hit : i = t
    · subst i
      rw [if_pos rfl,period13 hx t]
      ring
    rw [if_neg hit,add_zero]
    by_cases hm : i % 3 = 1
    · rw [period13 hx i,hm,pow_one]
    rw [mem_range] at hh
    rw [hs _ (by omega) (by omega) hm hit,map_zero,zero_mul,zero_mul]
  rw [eval₂_eq_sum_range' red13 (Nat.lt_succ_of_le h.deg_flip) x, sum_congr rfl hi,
    sum_add_distrib, sum_add_distrib, ← sum_mul, ← map_sum, h.sum_coeff,
    sum_ite_eq', sum_ite_eq', if_pos (mem_range.mpr (by omega)), if_pos (mem_range.mpr (by omega))]
  norm_num

/-- The two cubic roots of unity in 𝔽₁₃ detect a unique exceptional coefficient.
The original product of values is 6 or 7, neither of which occurs after the flip. -/
lemma norm_absurd {d : ℕ} {A B : ℤ[X]} (h : Data d 3 A B) {t : ℕ}
    (ht : 0 < t) (htn : t ≤ 3*d+1) (htm : t % 3 ≠ 1)
    (htv : (flip A B).coeff t = 3 ∨ (flip A B).coeff t = -3)
    (hs : ∀ i, 0 < i → i ≤ 3*d+1 → i % 3 ≠ 1 → i ≠ t → (flip A B).coeff i = 0) :
    False := by
  have hn := norm13_tri d
  rw [← norm13_corr h] at hn
  simp only [norm13, eval13_sparse h ht htn hs (by decide : (9 : ZMod 13)^3 = 1),
    eval13_sparse h ht htn hs (by decide : (3 : ZMod 13)^3 = 1)] at hn
  rcases h.hu with e|e <;> rcases htv with f|f <;>
    rcases (show t % 3 = 0 ∨ t % 3 = 2 by omega) with g|g <;>
    rw [e,f,g] at hn <;> revert hn <;> decide

#print axioms norm_absurd
end Trinomial.Cubic.Data
