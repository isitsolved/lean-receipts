import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace FibWitness
open Nat (fib)

abbrev f (m n : ℕ) : ZMod m := (fib n : ZMod m)

lemma step (m n : ℕ) : f m (n+2) = f m n + f m (n+1) := by
  simp [f, Nat.fib_add_two]

lemma invariant (m n : ℕ) :
    ((f m (n+1))^2 - f m n * f m (n+1) - (f m n)^2)^2 = 1 := by
  induction n with
  | zero => simp [f]
  | succ n ih =>
    rw [step]
    convert ih using 1
    ring

lemma shift (t k : ℕ) :
    f (fib t) (t+k) = f (fib t) (t+1) * f (fib t) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [f]
  | one => simp [f]
  | more k h j => rw [← Nat.add_assoc, step, step _ k, h, mul_add, Nat.add_assoc, j]

lemma period (t k : ℕ) : f (fib t) (4*t+k) = f (fib t) k := by
  have u := invariant (fib t) t
  have z : f (fib t) t = 0 := by simp [f]
  rw [z] at u
  simp only [zero_mul, sub_zero, zero_pow (by decide : 2 ≠ 0)] at u
  have h : f (fib t) (t+1)^4 = 1 := by simpa [← pow_mul] using u
  rw [show 4*t+k = t+(t+(t+(t+k))) by omega]
  rw [shift t (t+(t+(t+k))), shift t (t+(t+k)), shift t (t+k), shift t k]
  linear_combination f (fib t) k * h

theorem integral_of_dvd (t : ℕ) (hd : 4*t ∣ fib t+3) :
    fib t ∣ ∑ i ∈ Finset.range (fib t+1), fib i := by
  have mult (b k : ℕ) : f (fib t) ((4*t)*b+k) = f (fib t) k := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.mul_succ, show 4*t*b+4*t+k=4*t+(4*t*b+k) by omega, period, ih]
  obtain ⟨b,hb⟩ := hd
  have zero := mult b 0
  have one := mult b 1
  rw [← hb] at zero one
  simp only [Nat.add_zero, f, Nat.fib_zero, Nat.cast_zero] at zero
  rw [show f (fib t) 1 = 1 by simp [f]] at one
  change f (fib t) (fib t+2+2) = 1 at one
  rw [step, show f (fib t) (fib t+2+1) = 0 from zero, add_zero] at one
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have sum := congrArg (fun n : ℕ => (n : ZMod (fib t))) (Nat.fib_succ_eq_succ_sum (fib t+1))
  change f (fib t) (fib t+2) = _ at sum
  rw [one, Nat.cast_add, Nat.cast_one] at sum
  exact add_right_cancel (show (↑(∑ i ∈ Finset.range (fib t+1), fib i) : ZMod (fib t)) + 1 = 0 + 1 by simpa using sum.symm)

def index : List Bool → ℕ
  | [] => 0
  | b::bs => 2 * index bs + (if b then 1 else 0)

def fast (m : ℕ) : List Bool → ZMod m × ZMod m
  | [] => (0,1)
  | b::bs =>
    let (x,y) := fast m bs
    let p := x * (2*y-x)
    let q := y^2+x^2
    if b then (q,p+q) else (p,q)

theorem fast_correct (m : ℕ) (bs : List Bool) :
    fast m bs = (f m (index bs), f m (index bs+1)) := by
  induction bs with
  | nil => simp [fast, index, f]
  | cons b bs ih =>
    have le : fib (index bs) ≤ 2 * fib (index bs+1) := by
      have := Nat.fib_le_fib_succ (n := index bs)
      omega
    have even : f m (2*index bs) = f m (index bs)*(2*f m (index bs+1)-f m (index bs)) := by
      simp [f, Nat.fib_two_mul, Nat.cast_sub le]
    have odd : f m (2*index bs+1) = f m (index bs+1)^2+f m (index bs)^2 := by
      simp [f, Nat.fib_two_mul_add_one]
    cases b <;> simp [fast, index, ih, step m (2*index bs), even, odd]


def IntegralMean (n : ℕ) : Prop :=
  2 ≤ n ∧ n ∣ ∑ i ∈ Finset.range (n+1), fib i

theorem certified (t : ℕ) (ht : 3 ≤ t) (bs : List Bool) (hi : index bs = t)
    (hz : (fast (4*t) bs).1 + 3 = 0) : IntegralMean (fib t) := by
  refine ⟨Nat.fib_mono ht, integral_of_dvd t ?_⟩
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [fast_correct, hi] at hz
  simpa [f] using hz

set_option maxRecDepth 8192

private def bits1 : List Bool := [true,true,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,true,false,false,false,true,false,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,false,true,true,false,true,false,false,true,false,true,true,false,false,true,false,true]

theorem example1 : IntegralMean (fib 11722668338515531) := by
  exact certified 11722668338515531 (by decide) bits1 (by decide) (by decide +kernel)

private def bits2 : List Bool := [true,false,false,false,false,false,true,false,true,false,true,false,true,false,true,false,true,true,false,false,true,false,false,false,true,true,false,false,false,true,true,false,true,true,true,true,false,true,false,true,false,true,true,true,true,false,false,true,true,true,true,false,true,true]

theorem example2 : IntegralMean (fib 15655599837762881) := by
  exact certified 15655599837762881 (by decide) bits2 (by decide) (by decide +kernel)

private def bits3 : List Bool := [true,false,true,false,false,false,true,true,true,true,true,true,true,false,true,true,true,false,false,false,true,false,false,true,false,false,true,false,false,true,false,true,false,false,false,false,true,true,false,false,false,true,false,true,false,false,false,false,true,true,true,true,false,false,true,false,false,true,false,false,false,false,true,true,true,true,false,false,false,false,true,false,true,false,false,true]

theorem example3 : IntegralMean (fib 43751231619735900774341) := by
  exact certified 43751231619735900774341 (by decide) bits3 (by decide) (by decide +kernel)

theorem conjecture_false :
    ¬ ∀ t : ℕ, 5 ≤ t → Odd t → ¬ IntegralMean (fib t) := by
  intro h
  exact h 11722668338515531 (by decide) ⟨5861334169257765, rfl⟩ example1


private lemma fst_correct (m : ℕ) (bs : List Bool) :
    (fast m bs).1 = f m (index bs) := congrArg Prod.fst (fast_correct m bs)

private lemma snd_correct (m : ℕ) (bs : List Bool) :
    (fast m bs).2 = f m (index bs+1) := congrArg Prod.snd (fast_correct m bs)

theorem residue_table :
    (f 46890673354062124 11722668338515531).val = 46890673354062121 ∧
    (f 62622399351051524 15655599837762881).val = 62622399351051521 ∧
    (f 175004926478943603097364 43751231619735900774341).val =
      175004926478943603097361 := by
  constructor
  · change (f _ (index bits1)).val = _
    rw [← fst_correct 46890673354062124 bits1]
    decide +kernel
  constructor
  · change (f _ (index bits2)).val = _
    rw [← fst_correct 62622399351051524 bits2]
    decide +kernel
  · change (f _ (index bits3)).val = _
    rw [← fst_correct 175004926478943603097364 bits3]
    decide +kernel

theorem first_neighbors :
    (f 46890673354062124 (11722668338515531+1)).val = 10246444951041737 ∧
    (f 46890673354062124 (11722668338515531-1)).val = 10246444951041740 := by
  constructor
  · change (f _ (index bits1+1)).val = _
    rw [← snd_correct 46890673354062124 bits1]
    decide +kernel
  · let bs := bits1.set 0 false
    change (f _ (index bs)).val = _
    rw [← fst_correct 46890673354062124 bs]
    decide +kernel

end FibWitness
