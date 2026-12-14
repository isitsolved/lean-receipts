import CanonicalHeight8

/-! Using both integral traces saves a factor of two. The estimate at
each root is strict, and the traces of the two complementary factors
add to one. In particular no factor of two is lost to rounding. -/
noncomputable section
open Polynomial
namespace Trinomial.FiniteApplication
variable {p N k m L E H u b : ℕ} {s : ℤ} {A B : ℤ[X]}

lemma sum_norm_strict (T : Multiset ℂ) (ht : 0 < T.card)
    (hb : ∀ x ∈ T, ‖x‖ < 2) : ‖T.sum‖ < (T.card:ℝ)*2 := by
  induction T using Multiset.induction_on with
  | empty => simp at ht
  | cons a T _ =>
    rw [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    have ha := hb a (Multiset.mem_cons_self _ _)
    have h : ‖T.sum‖ ≤ (T.card:ℝ)*2 := by
      refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ 2 ?_).trans ?_)
      · intro y hy
        obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hy
        exact (hb z (Multiset.mem_cons_of_mem hz)).le
      · rw [Multiset.card_map,nsmul_eq_mul]
    exact (norm_add_le _ _).trans_lt (by linarith)

lemma strict_trace (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A) :
    |sint A 1| < (A.natDegree:ℤ)*2 := by
  have h := sum_norm_strict (cpoly A).roots (by rw [roots_size A ha.monic];exact ha.pos)
    (fun z hz => (open_annulus hr (side_eq ha hz)).2)
  have he : powerTrace (cpoly A).roots 1 = (cpoly A).roots.sum := by simp [powerTrace]
  rw [← he,sint_eq ha.monic,Complex.norm_intCast,roots_size A ha.monic] at h
  exact_mod_cast h

theorem RowPair.sharp_height (hr : (p,s,N,k) ∈ remaining)
    (f : RowPair p s N k A B L E H u b) (hn : ¬N ∣ 2*k) : p^H ≤ N := by
  have h1 := trace_nonzero hr f.left f.unit hn
  rw [sint_eq f.left.monic] at h1
  have h2 : sint A 1 ≠ 0 := by exact_mod_cast h1
  have h3 : p^H ∣ (sint A 1).natAbs := Int.natCast_dvd.mp
    (by rw [Nat.cast_pow];exact (f.congruences hr).1)
  apply (Nat.le_of_dvd (Int.natAbs_pos.mpr h2) h3).trans
  have ha := strict_trace hr f.left
  have hb := strict_trace hr f.right
  have hs := (f.other_sums hr (by decide : 0 < 1) f.above).1
  have ht : A.natDegree+B.natDegree=N+1 := by
    rw [f.degA,f.degB,f.splitN,f.count]; ring
  have hA := abs_lt.mp ha
  have hB := abs_lt.mp hb
  omega

/-- Two universal restrictions on the slope in the odd-prime problem. -/
theorem original_slope (hr : (p,m,k) ∈ counterexamples) :
    3*k < 2*m ∧ ¬ (2*m) ∣ 2*(2*k) := by
  obtain ⟨hkm,hpow,he⟩ := small_constants hr
  have hp3 : 3 ≤ p := hr.2.1
  have hk : 0 < k := hr.2.2.2.1
  constructor
  · by_contra! ht
    have hh : (2^3)^k < (p^2)^k := Nat.pow_lt_pow_left
      (lt_of_lt_of_le (by decide : 2^3 < (3:ℕ)^2) (Nat.pow_le_pow_left hp3 _)) hk.ne'
    rw [← pow_mul,← pow_mul,mul_comm 2 k] at hh
    have hx := Nat.pow_le_pow_left hpow 2
    rw [← pow_mul,← pow_mul,mul_comm m 2] at hx
    exact hh.not_ge (hx.trans (Nat.pow_le_pow_right (by decide) ht))
  · intro hd
    have hd' := (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd)
    obtain ⟨t,ht⟩ := hd'
    have ht1 : t = 1 := by
      have ht2 : t < 2 := Nat.lt_of_mul_lt_mul_left (by rw [← ht];omega : m*t < m*2)
      have htp : 0 < t := Nat.pos_of_mul_pos_left (by omega : 0 < m*t)
      omega
    rw [ht1,mul_one] at ht
    have hg : m.gcd k = k := Nat.gcd_eq_right (by rw [← ht];exact dvd_mul_left _ _)
    rw [hg,← ht,Nat.mul_div_cancel _ hk] at he
    omega

#print axioms RowPair.sharp_height
#print axioms original_slope
end Trinomial.FiniteApplication
