import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic
import Mathlib.Data.List.Sort

namespace Erdos824Witnesses
open ArithmeticFunction

/-- Count below a strict real cutoff with Weisenberg's nontrivial-divisor convention. -/
noncomputable def count (x : ℝ) : ℕ := by
  classical
  exact (((Finset.Ico 1 ⌈x⌉₊) ×ˢ (Finset.Ico 1 ⌈x⌉₊)).filter fun (a,b) =>
    1 < a ∧ a < b ∧ a.Coprime b ∧ Squarefree a ∧ Squarefree b ∧
    sigma 1 a = sigma 1 b ∧ ∀ d, d ∣ a → 1 < d → d < a →
      ∀ e, e ∣ b → 1 < e → e < b → sigma 1 d ≠ sigma 1 e).card

/-- The full analytic statement posed in the paper. -/
def UniformBound : Prop := ∀ ε : ℝ, 0 < ε →
  ∀ᶠ x : ℝ in Filter.atTop, x ^ (2 - ε) < (count x : ℝ)

def GoodFactors : List ℕ → Prop
  | [] => True
  | p :: ps => Nat.Prime p ∧ p.Coprime ps.prod ∧ GoodFactors ps

def values : List ℕ → List ℕ
  | [] => [1]
  | p :: ps =>
    let tail := values ps
    tail ++ tail.map ((p+1) * ·)

def shiftProduct (ps : List ℕ) : ℕ := (ps.map (·+1)).prod

private theorem sigma_prime {p : ℕ} (h : Nat.Prime p) : sigma 1 p = p+1 := by
  simpa [Finset.sum_range_succ, Nat.add_comm] using
    (sigma_one_apply_prime_pow (i:=1) h)

theorem squarefree_prod {ps : List ℕ} (h : GoodFactors ps) : Squarefree ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih => exact (Nat.squarefree_mul h.2.1).mpr ⟨h.1.squarefree,ih h.2.2⟩

theorem divisor_sigma_mem {ps : List ℕ} (h : GoodFactors ps) {d : ℕ}
    (hd : d ∣ ps.prod) : sigma 1 d ∈ values ps := by
  induction ps generalizing d with
  | nil => simp [Nat.eq_one_of_dvd_one hd, values]
  | cons p ps ih =>
    obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp hd
    rcases (Nat.dvd_prime h.1).mp ha with rfl | rfl
    · simp only [one_mul, values, List.mem_append]
      exact Or.inl (ih h.2.2 hb)
    · rw [isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.of_dvd_right hb h.2.1),
        sigma_prime h.1]
      exact List.mem_append_right _ <| List.mem_map.mpr ⟨_,ih h.2.2 hb,rfl⟩

theorem sigma_product {ps : List ℕ} (h : GoodFactors ps) : sigma 1 ps.prod = shiftProduct ps := by
  induction ps with
  | nil => simp [shiftProduct]
  | cons p ps ih =>
    rw [List.prod_cons, isMultiplicative_sigma.map_mul_of_coprime h.2.1, sigma_prime h.1, ih h.2.2]
    rfl

/-- Partition the sigma values by bits of a fixed residue. Equal integers take
the same branch. At the leaves compare the actual natural numbers. -/
private def bitKey (i z : ℕ) : Bool := ((z % 65521 / 2^i) % 2 == 1)

private def bucketCheck (full : ℕ) : ℕ → List ℕ → List ℕ → Bool
  | 0, xs, ys => xs.all fun x => x == 1 || x == full || !(ys.contains x)
  | n+1, xs, ys =>
    bucketCheck full n (xs.filter (bitKey n)) (ys.filter (bitKey n)) &&
    bucketCheck full n (xs.filter fun x => !(bitKey n x)) (ys.filter fun y => !(bitKey n y))

private theorem bucket_sound (full n : ℕ) (xs ys : List ℕ) (s : ℕ)
    (ok : bucketCheck full n xs ys = true) (hs : s ∈ xs) (ht : s ∈ ys) :
    s = 1 ∨ s = full := by
  induction n generalizing xs ys with
  | zero =>
    have hh := List.all_eq_true.mp ok s hs
    simpa [ht] using hh
  | succ n ih =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ok
    cases he : bitKey n s with
    | false =>
      apply ih _ _ hr
      · exact List.mem_filter.mpr ⟨hs, by simp [he]⟩
      · exact List.mem_filter.mpr ⟨ht, by simp [he]⟩
    | true =>
      apply ih _ _ hl
      · exact List.mem_filter.mpr ⟨hs,he⟩
      · exact List.mem_filter.mpr ⟨ht,he⟩

def check (left right : List ℕ) : Bool :=
  bucketCheck (shiftProduct left) (min 9 left.length) (values left) (values right)

theorem check_sound {left right : List ℕ} (h : check left right = true)
    {s : ℕ} (hl : s ∈ values left) (hr : s ∈ values right) :
    s = 1 ∨ s = shiftProduct left :=
  bucket_sound _ _ _ _ _ h hl hr

def NoProperCollision (a b : ℕ) : Prop :=
  ∀ d, d ∣ a → 1 < d → d < a → ∀ e, e ∣ b → 1 < e → e < b → sigma 1 d ≠ sigma 1 e

theorem proper_of_common {left right : List ℕ} (hL : GoodFactors left) (hR : GoodFactors right)
    (hall : ∀ s∈values left, s∈values right → s=1 ∨ s=shiftProduct left) : NoProperCollision left.prod right.prod := by
  intro d hd hd1 hdlt e he _ _ heq
  have hl := divisor_sigma_mem hL hd
  have hr := divisor_sigma_mem hR he
  rw [← heq] at hr
  rcases hall _ hl hr with h1 | hfull
  · have := (sigma_eq_one_iff 1 d).mp h1
    omega
  · obtain ⟨c,hc⟩ := hd
    have hsf := squarefree_prod hL
    rw [hc] at hsf
    have hcop := Nat.coprime_of_squarefree_mul hsf
    rw [← sigma_product hL, hc, isMultiplicative_sigma.map_mul_of_coprime hcop] at hfull
    have hpos : 0 < sigma 1 d := sigma_pos_iff.mpr (by omega)
    have hcone : sigma 1 c = 1 := by nlinarith
    have := (sigma_eq_one_iff 1 c).mp hcone
    simp_all

theorem proper_divisors {left right : List ℕ} (hL : GoodFactors left) (hR : GoodFactors right)
    (test : check left right = true) : NoProperCollision left.prod right.prod :=
  proper_of_common hL hR fun _ hl hr => check_sound test hl hr

def pairAt (a b : ℕ) : Prop :=
  1 < a ∧ 1 < b ∧ a ≠ b ∧ a.Coprime b ∧ Squarefree a ∧ Squarefree b ∧
    sigma 1 a = sigma 1 b ∧ NoProperCollision a b

theorem certify {left right : List ℕ} (hL : GoodFactors left) (hR : GoodFactors right)
    (lhs : 1 < left.prod) (rhs : 1 < right.prod) (hne : left.prod ≠ right.prod)
    (cop : left.prod.Coprime right.prod) (eq : shiftProduct left = shiftProduct right)
    (test : check left right = true) : pairAt left.prod right.prod :=
  ⟨lhs,rhs,hne,cop,squarefree_prod hL,squarefree_prod hR,
    (sigma_product hL).trans (eq.trans (sigma_product hR).symm),proper_divisors hL hR test⟩
end Erdos824Witnesses
