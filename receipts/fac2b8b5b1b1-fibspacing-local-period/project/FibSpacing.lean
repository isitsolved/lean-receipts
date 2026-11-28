import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Ring

namespace FibSpacing
open Polynomial
open scoped BigOperators

def IntegralMean (n : ℕ) : Prop := 2 ≤ n ∧ n ∣ ∑ i ∈ Finset.range (n+1), Nat.fib i

private lemma fib_one {K : Type*} [Field K] {p n : ℕ} [CharP K p]
    (hn : IntegralMean n) (hp : p ∣ n) : (Nat.fib (n+2) : K) = 1 := by
  obtain ⟨k,hk⟩ := hp.trans hn.2
  rw [Nat.fib_succ_eq_succ_sum (n+1), hk]
  simp

private lemma binet {K : Type*} [Field K] {r s : K}
    (hr : r^2 = r+1) (hs : s^2 = s+1) (n : ℕ) :
    (Nat.fib n : K) * (r-s) = r^n - s^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ha hb =>
    rw [Nat.fib_add_two, Nat.cast_add, add_mul, ha, hb]
    simp only [pow_succ]
    linear_combination -r^n*hr + s^n*hs

private lemma three_values {K : Type*} [Field K] {A B R S : K}
    (a : A ≠ 0) (b : B ≠ 0) (ne : A-B ≠ 0)
    (h : A*R-B*S = A-B) (j : A*R^2-B*S^2 = A-B) : R=1 ∧ S=1 := by
  have z : A*(R-1)*(R-S) = 0 := by
    linear_combination j - (S+1)*h
  have e : R=S := by
    rcases mul_eq_zero.mp z with t|t
    · have hr := sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left a)
      rw [hr] at h
      have hb : B*(S-1)=0 := by linear_combination -h
      exact hr.trans (sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left b)).symm
    · exact sub_eq_zero.mp t
  subst S
  have eq : (A-B)*(R-1)=0 := by linear_combination h
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left ne), by
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left ne)⟩

private lemma roots {K : Type*} [Field K] [IsAlgClosed K] (five : (5:K) ≠ 0) :
    ∃ r s : K, r^2 = r+1 ∧ s^2 = s+1 ∧ r ≠ s ∧ r ≠ 0 ∧ s ≠ 0 := by
  let f : K[X] := X^2 - (X+1)
  have deg : f.degree ≠ 0 := by
    dsimp [f]
    rw [degree_sub_eq_left_of_degree_lt]
    · simp
    · rw [← C_1, degree_X_add_C, degree_X_pow]; decide
  obtain ⟨r,h⟩ := IsAlgClosed.exists_root f deg
  have hr : r^2 = r+1 := sub_eq_zero.mp (by simpa [IsRoot,f] using h)
  refine ⟨r,1-r,hr,?_,?_,?_,?_⟩
  · linear_combination hr
  · intro e
    apply five
    linear_combination (2*r-1)*e - 4*hr
  · rintro rfl
    simp at hr
  · intro e
    have := sub_eq_zero.mp e
    rw [← this] at hr
    simp at hr

theorem local_period (a d p : ℕ) (prime : p.Prime) (unramified : p ≠ 5) (unit : ¬p ∣ d)
    (H : ∀ j < 3*p, IntegralMean (a+j*d)) :
    p ∣ Nat.fib d ∧ (Nat.fib (d+1) : ZMod p) = 1 := by
  let : Fact p.Prime := ⟨prime⟩
  let K := AlgebraicClosure (ZMod p)
  have five : (5:K) ≠ 0 := by
    change ((5:ℕ):K) ≠ 0
    intro h
    exact unramified ((Nat.prime_dvd_prime_iff_eq prime (by decide)).mp ((CharP.cast_eq_zero_iff K p 5).mp h))
  obtain ⟨r,s,hr,hs,ne,r0,s0⟩ := roots five
  let x : ZMod p := -(a:ZMod p)/(d:ZMod p)
  let i := x.val
  have hi : i < p := x.val_lt
  have h0 : p ∣ a+i*d := by
    apply (CharP.cast_eq_zero_iff (ZMod p) p _).mp
    have hd := mt (CharP.cast_eq_zero_iff (ZMod p) p d).mp unit
    simp [i, x, div_mul_cancel₀ _ hd]
  let n := a+i*d+2
  let q := d*p
  have hit (t : ℕ) (ht : t ≤ 2) : (Nat.fib (n+t*q) : K) = 1 := by
    have hidx : i+t*p < 3*p := by
      have := Nat.mul_le_mul_right p ht
      omega
    have hdiv : p ∣ a+(i+t*p)*d := by
      rw [Nat.add_mul, ← Nat.add_assoc]
      exact dvd_add h0 (dvd_mul_of_dvd_left (dvd_mul_left p t) d)
    rw [show n+t*q = a+(i+t*p)*d+2 by dsimp [n,q]; ring]
    exact fib_one (K := K) (H _ hidx) hdiv
  have hb (t : ℕ) (ht : t ≤ 2) :
      r^n*(r^q)^t - s^n*(s^q)^t = r-s := by
    rw [← pow_mul, ← pow_mul, mul_comm q t, ← pow_add, ← pow_add,
        ← binet hr hs, hit t ht, one_mul]
  have hbase : r^n-s^n = r-s := by simpa using hb 0 (by decide)
  have eqs := three_values (pow_ne_zero n r0) (pow_ne_zero n s0)
    (hbase ▸ sub_ne_zero.mpr ne) (by simpa [hbase] using hb 1 (by decide))
    (by simpa [hbase] using hb 2 (by decide))
  have descend (y : K) (h : y^q=1) : y^d=1 := by
    apply sub_eq_zero.mp
    apply (pow_eq_zero_iff (n := p) prime.ne_zero).mp
    rw [sub_pow_char, one_pow, ← pow_mul, h, sub_self]
  obtain ⟨u,v⟩ := eqs
  have hR := descend r u
  have hS := descend s v
  have hd := binet hr hs d
  rw [hR,hS,sub_self] at hd
  refine ⟨(CharP.cast_eq_zero_iff K p _).mp ((mul_eq_zero.mp hd).resolve_right (sub_ne_zero.mpr ne)), ?_⟩
  have hh := binet hr hs (d+1)
  rw [pow_succ,pow_succ,hR,hS,one_mul,one_mul] at hh
  have hone : (Nat.fib (d+1) : K) = 1 :=
    mul_right_cancel₀ (sub_ne_zero.mpr ne) (hh.trans (one_mul _).symm)
  apply (algebraMap (ZMod p) K).injective
  simpa using hone

theorem fixed_difference_bound (d : ℕ) (hd : 0 < d) :
    ∃ k : ℕ, ∀ a : ℕ, ¬ ∀ j < k, IntegralMean (a+j*d) := by
  obtain ⟨p,large,hp⟩ := Nat.exists_infinite_primes (6+d+Nat.fib d)
  refine ⟨3*p, fun a H => ?_⟩
  have no : ¬p ∣ d := fun h => by have := Nat.le_of_dvd hd h; omega
  have h := (local_period a d p hp (by omega) no H).1
  have := Nat.le_of_dvd (Nat.fib_pos.mpr hd) h
  omega

end FibSpacing
