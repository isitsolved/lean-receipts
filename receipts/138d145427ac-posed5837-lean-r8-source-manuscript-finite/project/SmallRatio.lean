import TraceWindow
import FiniteRank
import Mathlib.NumberTheory.Chebyshev

/-! §6. The determinant obstruction for the actual traces of the unit-at-one
factor, including the loss of one prime and the size of the first row. -/
noncomputable section
open Polynomial Trinomial.PrimeMultiples
namespace Trinomial.FiniteApplication
variable {p N k : ℕ} {s : ℤ} {A : ℤ[X]}

def primeFloor (J : ℕ) : ℝ :=
  J * Real.log 2 - Real.log (J+1) - 2 * Real.sqrt J * Real.log J - Real.log J

theorem primeFloor_le (p J : ℕ) (hj : 1 ≤ J) :
    primeFloor J ≤ Real.log (modulus (J.primesLE.erase p)) := by
  have ht := Chebyshev.theta_ge J
  rw [Chebyshev.theta_eq_sum_primesLE_log] at ht
  unfold primeFloor modulus
  rw [Nat.cast_prod, Real.log_prod (by
    intro x hx
    exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_erase.mp hx).2).ne_zero)]
  by_cases hp : p ∈ J.primesLE
  · have he := Finset.sum_erase_add J.primesLE (fun i => Real.log i) hp
    have hl := Real.log_le_log (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos :
      (0:ℝ) < p) (by exact_mod_cast (Nat.mem_primesLE.mp hp).1 : (p:ℝ) ≤ J)
    linarith
  · rw [Finset.erase_eq_of_notMem hp]
    linarith [Real.log_nonneg (by exact_mod_cast hj : (1:ℝ) ≤ J)]

lemma moment_bound (ha : Side p s N k A) (f : ℂ → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ z ∈ (cpoly A).roots, ‖f z‖ ≤ r) :
    ‖((cpoly A).roots.map f).sum‖ ≤ N*r := by
  refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ r ?_).trans ?_)
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hy
    exact hf z hz
  · rw [Multiset.card_map,Multiset.card_map,roots_size A ha.monic,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha.small) hr

lemma first_size (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A) :
    (yint A 1).natAbs ≤ 3*N := by
  have hs : ‖powerTrace (cpoly A).roots 1‖ ≤ N*(2:ℝ) := by
    apply moment_bound ha _ (by norm_num)
    intro z hz
    simpa using (open_annulus hr (side_eq ha hz)).2.le
  have ht : ‖inverseTrace (cpoly A).roots 1‖ ≤ N*(1:ℝ) := by
    apply moment_bound ha _ (by norm_num)
    intro z hz
    simpa using inv_le_one_of_one_le₀ (open_annulus hr (side_eq ha hz)).1.le
  rw [sint_eq ha.monic,Complex.norm_intCast] at hs
  rw [tint_eq hr ha (by simpa using (box hr).1),Complex.norm_intCast] at ht
  have hs' : |sint A 1| ≤ (N:ℤ)*2 := by exact_mod_cast hs
  have ht' : |tint A 1| ≤ (N:ℤ)*1 := by exact_mod_cast ht
  simp only [yint,dint,Nat.cast_one,one_mul]
  have := abs_le.mp hs'; have := abs_le.mp ht'
  omega

theorem small_ratio_exclusion (hr : (p,s,N,k) ∈ remaining)
    (ha : Side p s N k A) (hu : (A.eval 1).natAbs = 1)
    {J B : ℕ} (hj : 2 ≤ J) (hwin : k*J < N) (hB : 1 ≤ B)
    (hlog : Real.log ((B*(3*N) : ℕ) : ℝ) < primeFloor J)
    {a t ε : ℝ} (he : 4*(B:ℝ)*ε < 1) (ha1 : 1 ≤ a) (ht : 0 ≤ t) (hm : t+ε < 1)
    (hb : ∀ n, 1 ≤ n → n ≤ J → (dint A n-dint A 1).natAbs ≤ B)
    (hf : ∀ n, 1 ≤ n → n ≤ J → |(yint A n:ℝ)-a*(dint A n-t)| ≤ ε) : False := by
  let P := J.primesLE.erase p
  have hp : ∀ l ∈ P, l.Prime := fun _ hl =>
    Nat.prime_of_mem_primesLE (Finset.mem_erase.mp hl).2
  have hj' : ∀ l ∈ P, l ≤ J := fun _ hl =>
    (Nat.mem_primesLE.mp (Finset.mem_erase.mp hl).2).1
  have hs : B*(yint A 1).natAbs < modulus P := by
    have hmod : 0 < modulus P := Finset.prod_pos fun l hl => (hp l hl).pos
    have hN : 0 < N := hr.2.2.1
    have hpos : 0 < B*(3*N) := by have : 0 < B := hB; positivity
    have hlt := (Real.log_lt_log_iff (by exact_mod_cast hpos : (0:ℝ) < ↑(B*(3*N)))
      (by exact_mod_cast hmod : (0:ℝ) < ↑(modulus P))).mp
      (hlog.trans_le (primeFloor_le p J (by omega)))
    exact (Nat.mul_le_mul_left B (first_size hr ha)).trans_lt (by exact_mod_cast hlt)
  have hw : 2*k < N := by rw [mul_comm]; exact (Nat.mul_le_mul_left k hj).trans_lt hwin
  have hnd : ¬ N ∣ 2*k := fun h => (Nat.not_le_of_lt hw)
    (Nat.le_of_dvd (Nat.mul_pos (by decide) hr.2.2.2.1) h)
  have he' : 2*ε < 1 := by
    have : (1:ℝ) ≤ B := by exact_mod_cast hB
    by_cases he0 : 0 ≤ ε
    · nlinarith
    · linarith
  have hzero := FiniteRank.trace_zero P hp (dint A) (yint A) a t ε B hB he' he
    (fun l hl => window_congruence hr ha (hp l hl) (Finset.mem_erase.mp hl).1
      ((Nat.mul_le_mul_left k (hj' l hl)).trans_lt hwin))
    (fun l _ => dvd_mul_right _ _) hs (fun l hl => hb l (hp l hl).pos (hj' l hl))
    (hf 1 le_rfl (by omega)) (fun l hl => hf l (hp l hl).pos (hj' l hl))
    (sint A 1) (by simp [yint]) ha1 ht hm
  apply trace_nonzero hr ha hu hnd
  rw [sint_eq ha.monic,hzero.2,Int.cast_zero]

#print axioms small_ratio_exclusion
end Trinomial.FiniteApplication
