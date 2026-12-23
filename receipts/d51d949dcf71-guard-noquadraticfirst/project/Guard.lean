import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic

namespace Letac
theorem noQuadraticFirst (a : ℝ) (tr norm : ℤ)
    (pos : 0 < a) (lt : a < 1)
    (lo : 1 ≤ 2 * tr) (hi : 2 * tr ≤ 3)
    (poly : a ^ 2 - (tr : ℝ) * a + (norm : ℝ) = 0) : False := by
  have t : tr = 1 := by omega
  rw [t,Int.cast_one] at poly
  have h : (0 : ℝ) < (norm : ℝ) := by nlinarith
  have k : (norm : ℝ) < 1 := by nlinarith [sq_nonneg a]
  have z : 0 < norm := by exact_mod_cast h
  have w : norm < 1 := by exact_mod_cast k
  omega
end Letac
#print axioms Letac.noQuadraticFirst
set_option maxHeartbeats 3200000
namespace Letac.Progression

def Bit (z : ℤ) := z = 0 ∨ z = 1

-- The grid kernels g and h are the stripped rows at multiples of f.
-- D records units in one residue. G and H are its two stripped rows.
def copies (D g : ℕ → ℤ) (i : ℕ) :=
  ∑ j ∈ Finset.range (i+1), D j * g (i-j)

def UniqueThrough (D : ℕ → ℤ) (i : ℕ) :=
  ∀ j < i, ∀ k < i, D j = 1 → D k = 1 → j = k

theorem single (D g : ℕ → ℤ) (i j : ℕ) (u : UniqueThrough D (i+1))
    (d : ∀ k, Bit (D k)) (hj : j ≤ i) (dj : D j = 1) :
    copies D g i = g (i-j) := by
  unfold copies
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))]
  · rw [dj,one_mul]
  · intro k hk hkj
    rcases d k with h|h
    · simp [h]
    · exact (hkj (u k (Finset.mem_range.mp hk) j (by omega) h dj)).elim

theorem bitCopy (D g : ℕ → ℤ) (i : ℕ) (u : UniqueThrough D (i+1))
    (d : ∀ k, Bit (D k)) (b : ∀ k, Bit (g k)) : Bit (copies D g i) := by
  by_cases z : ∃ j ≤ i, D j = 1
  · obtain ⟨j,hj,dj⟩ := z
    rw [single D g i j u d hj dj]
    exact b _
  left
  apply Finset.sum_eq_zero
  intro j hj
  rcases d j with e|e
  · simp [e]
  · exact (z ⟨j,by have := Finset.mem_range.mp hj; omega,e⟩).elim

-- Once an interior pair is known at every occupied grid total,
-- the unit at the end of a proposed copy is forbidden.
def Guard (D G H g h : ℕ → ℤ) (N : ℕ) :=
  ∀ i < N, ∀ j < i, D j = 1 →
    (∀ k, j ≤ k → k < i → G k = g (k-j) ∧ H k = h (k-j)) → D i ≠ 1

def Stream (D G H g h e : ℕ → ℤ) (i : ℕ) :=
  UniqueThrough D i ∧ ∀ k < i, e k = 0 ∧ G k = copies D g k ∧ H k = copies D h k

theorem propagation (D G H g h e : ℕ → ℤ) (N : ℕ) (r : ℤ) (hr : 2 ≤ r)
    (d : ∀ i, Bit (D i)) (b : ∀ i, Bit (h i)) (bh : ∀ i, Bit (H i))
    (guard : Guard D G H g h N)
    (response : ∀ i < N, (∀ j < i, e j = 0) →
      G i = copies D g i + e i ∧ H i = copies D h i + r * e i) :
    Stream D G H g h e N := by
  suffices z : ∀ n ≤ N, Stream D G H g h e n from z N le_rfl
  intro n
  induction n with
  | zero => simp [Stream,UniqueThrough]
  | succ i ih =>
    intro hi
    obtain ⟨u,prev⟩ := ih (by omega)
    have no (j : ℕ) (hj : j < i) (dj : D j = 1) : D i ≠ 1 := by
      apply guard i (by omega) j hj dj
      intro k hk hki
      have uk : UniqueThrough D (k+1) :=
        fun s hs t ht => u s (by omega) t (by omega)
      exact ⟨(prev k hki).2.1.trans (single D g k j uk d hk dj),
             (prev k hki).2.2.trans (single D h k j uk d hk dj)⟩
    have ui : UniqueThrough D (i+1) := by
      intro j hj k hk dj dk
      rcases Nat.eq_or_lt_of_le (show j ≤ i by omega) with rfl|a
      · by_contra ht
        exact no k (by omega) dk dj
      rcases Nat.eq_or_lt_of_le (show k ≤ i by omega) with rfl|c
      · exact (no j a dj dk).elim
      exact u j a k c dj dk
    refine ⟨ui, ?_⟩
    intro k hk
    by_cases hki : k < i
    · exact prev k hki
    have eq : k = i := by omega
    subst k
    obtain ⟨v,w⟩ := response i (by omega) (fun j hj => (prev j hj).1)
    have z := bitCopy D h i ui d b
    have m := bh i
    unfold Bit at z m
    have ez : e i = 0 := by
      rcases lt_trichotomy (e i) 0 with l|l|l
      · have := mul_le_mul_of_nonneg_left (show e i ≤ -1 by omega) (show 0 ≤ r by omega)
        omega
      · exact l
      · have := mul_le_mul_of_nonneg_left (show 1 ≤ e i by omega) (show 0 ≤ r by omega)
        omega
    simp [ez] at v w
    exact ⟨ez,v,w⟩

-- A grid pair of distance d can arise in any of three ways.
def Supply (g h : ℕ → ℤ) (B : ℕ → Prop) (r d : ℕ) :=
  B d ∨ (∃ k, k+1 ≤ d ∧ g k = 1 ∧ B (d-(k+1))) ∨
    (∃ k, k+r ≤ d ∧ h k = 1 ∧ B (d-(k+r)))

-- The unit at i fills its total with the opposite endpoint.
def Compatible (D G H : ℕ → ℤ) (B : ℕ → Prop) (r N : ℕ) :=
  ∀ i < N, D i = 1 →
    (∀ j < i, D j = 1 → ¬ B (i-j)) ∧
    (∀ j, j+1 ≤ i → G j = 1 → ¬ B (i-(j+1))) ∧
    (∀ j, j+r ≤ i → H j = 1 → ¬ B (i-(j+r)))

theorem guard_of_supply (D G H g h : ℕ → ℤ) (B : ℕ → Prop) (r N : ℕ) (hr : 0 < r)
    (occ : ∀ d, 0 < d → d < N → Supply g h B r d)
    (allow : Compatible D G H B r N) : Guard D G H g h N := by
  intro i hi j hj dj cp di
  obtain ⟨unit, one, two⟩ := allow i hi di
  rcases occ (i-j) (by omega) (by omega) with z|⟨k,hk,hg,z⟩|⟨k,hk,hh,z⟩
  · exact unit j hj dj z
  · have eq := (cp (j+k) (by omega) (by omega)).1
    rw [show j+k-j = k by omega,hg] at eq
    rw [show i-j-(k+1) = i-(j+k+1) by omega] at z
    exact one (j+k) (by omega) eq z
  · have eq := (cp (j+k) (by omega) (by omega)).2
    rw [show j+k-j = k by omega,hh] at eq
    rw [show i-j-(k+r) = i-(j+k+r) by omega] at z
    exact two (j+k) (by omega) eq z

-- If every earlier opposite coefficient in this residue vanishes,
-- the first occupied coefficient is an integer in (0,1].
theorem firstUnit (supp unit : ℕ → Prop) (z : ℕ → ℤ)
    (step : ∀ i, (∀ j < i, ¬ supp j) → supp i →
      0 < z i ∧ z i ≤ 1 ∧ (z i = 1 → unit i)) (n : ℕ) (hn : supp n) :
    ∃ i ≤ n, unit i := by
  classical
  have he : ∃ k, supp k := ⟨n,hn⟩
  have s := step (Nat.find he) (fun j hj => Nat.find_min he hj) (Nat.find_spec he)
  exact ⟨Nat.find he,Nat.find_min' he hn,s.2.2 (by omega)⟩

theorem noOffGrid (P Q U V : ℕ → Prop) (N : ℕ)
    (left : ∀ i, P i → ∃ j ≤ i, U j)
    (right : ∀ i, Q i → ∃ j ≤ i, V j)
    (full : ∀ j k, j+k+1 ≤ N → U j → V k → False)
    (i j : ℕ) (ij : i+j+1 = N) (p : P i) (q : Q j) : False := by
  obtain ⟨l,hl,ul⟩ := left i p
  obtain ⟨k,hk,vk⟩ := right j q
  exact full l k (by omega) ul vk

end Letac.Progression
#print axioms Letac.Progression.single
#print axioms Letac.Progression.bitCopy
#print axioms Letac.Progression.guard_of_supply
#print axioms Letac.Progression.propagation
#print axioms Letac.Progression.firstUnit
#print axioms Letac.Progression.noOffGrid

namespace Letac
-- The one surviving rank-three quartic word through six:
-- A = 120002, B = 112330. The three equations below are precisely
-- the convolution at 7, 8 and 9 with the endpoints included.
theorem ninth (a x y z t p q : ℝ)
    (pos : 0 < a) (lt : a < 1) (poly : a^4 + a = 1)
    (ax : x = 0 ∨ x = a ∨ x = a^2)
    (az : z = 0 ∨ z = a ∨ z = a^2)
    (ap : p = 0 ∨ p = a ∨ p = a^2)
    (by7 : y = 0 ∨ y = 1-a ∨ y = 1-a+a^3 ∨ y = a^3)
    (by8 : t = 0 ∨ t = 1-a ∨ t = 1-a+a^3 ∨ t = a^3)
    (by9 : q = 0 ∨ q = 1-a ∨ q = 1-a+a^3 ∨ q = a^3)
    (s7 : x + y + a^2*a^3 + a^2*(1-a) = 1)
    (s8 : z + t + a*y + a^2*(1-a) + x*(1-a) = 1)
    (s9 : p + q + a*t + a^2*y + a^2*(1-a+a^3) + x*(1-a) + z*(1-a) = 1) :
    False := by
  have high : 4*a < 3 := by
    by_contra! h
    have e : 9 ≤ 16*a^2 := by nlinarith
    nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 9) e]
  have low : 1 < 2*a^2 := by
    by_contra! h
    nlinarith [mul_self_le_mul_self (by nlinarith : 0 ≤ 2*a^2) h]
  have sq : a^2 < a := by nlinarith
  have cube : a^3 < a^2 := by nlinarith
  have cubePos : 0 < a^3 := by nlinarith [mul_pos pos (show 0 < a^2 by nlinarith)]
  have ca : 1-a+a^3 < a := by
    nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr lt) (show 1-a-a^2 < 0 by linarith)]
  have poly5 : a^5 + a^2 = a := by nlinarith [congrArg (fun v => a*v) poly]
  have bigger : a^2 < 1-a+a^3 := by
    nlinarith [mul_pos (sub_pos.mpr lt) (sub_pos.mpr (sq.trans lt))]
  have h7 : x + y = 1-a+a^3 := by linarith only [s7,poly5]
  have e7 : x = 0 ∧ y = 1-a+a^3 := by
    rcases ax with h|h|h
    · exact ⟨h,by linarith⟩
    · rcases by7 with k|k|k|k <;> linarith only [h,k,h7,lt,ca,cubePos]
    · rcases by7 with k|k|k|k <;> linarith only [h,k,h7,lt,bigger,sq,cube,low]
  rw [e7.1,e7.2] at s8 s9
  have h8 : z + t = a^3 := by linarith only [s8,poly]
  have e8 : z = 0 ∧ t = a^3 := by
    rcases az with h|h|h
    · exact ⟨h,by linarith⟩
    · rcases by8 with k|k|k|k <;> linarith only [h,k,h8,lt,sq,cube,cubePos]
    · rcases by8 with k|k|k|k <;> linarith only [h,k,h8,lt,cube,cubePos]
  rw [e8.1,e8.2] at s9
  have b : 2*a^3 < 1 := by
    have u : 16*a^2 < 9 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right u pos]
  have c : a < 2*a^3 := by nlinarith
  have h9 : p + q = 2*a^3-a := by linarith only [s9,poly,poly5]
  rcases ap with h|h|h <;> rcases by9 with k|k|k|k <;>
    linarith only [h,k,h9,b,c,sq,lt,cube,cubePos]
end Letac
#print axioms Letac.ninth
