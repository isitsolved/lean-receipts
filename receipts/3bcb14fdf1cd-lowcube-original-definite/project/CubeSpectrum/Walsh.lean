import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

namespace CubeSpectrum

@[reducible] def Cube : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × Cube n

@[instance_reducible] instance cubeFinite (n : ℕ) : Fintype (Cube n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih => exact @instFintypeProd Bool (Cube n) inferInstance ih

instance cubeDec (n : ℕ) : DecidableEq (Cube n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ n ih => exact inferInstanceAs (DecidableEq (Bool × Cube n))

noncomputable section

lemma splitSum (n : ℕ) (f : Cube (n+1) → ℝ) :
    ∑ x, f x = (∑ y, f (false,y)) + ∑ y, f (true,y) := by
  change (∑ x : Bool × Cube n, f x) = _
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  apply add_comm

def character : (n : ℕ) → Cube n → Cube n → ℝ
  | 0, _, _ => 1
  | n+1, (b,s), (c,x) => (if b && c then -1 else 1) * character n s x

def dist : (n : ℕ) → Cube n → Cube n → ℕ
  | 0, _, _ => 0
  | n+1, (b,x), (c,y) => (if b = c then 0 else 1) + dist n x y

def weight : (n : ℕ) → Cube n → ℕ
  | 0, _ => 0
  | n+1, (b,s) => if b then weight n s + 1 else weight n s

lemma weight_le (n) (s : Cube n) : weight n s ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,s⟩ := s
    have := ih s
    cases b <;> simp [weight] <;> omega

lemma char_symm (n) (s x : Cube n) : character n s x = character n x s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,s⟩ := s
    obtain ⟨c,x⟩ := x
    simp only [character, Bool.and_comm b c, ih s x]

lemma orthogonal (n) (s t : Cube n) :
    ∑ x, character n s x * character n t x = if s = t then (2:ℝ)^n else 0 := by
  induction n with
  | zero => cases s; cases t; simp [character, Cube]
  | succ n ih =>
    obtain ⟨b,s⟩ := s
    obtain ⟨c,t⟩ := t
    rw [splitSum]
    cases b <;> cases c <;> by_cases h : s=t <;>
      simp [character, ih, h, Finset.sum_neg_distrib, pow_succ] <;> try ring

def W (n) (f : Cube n → ℝ) (s : Cube n) : ℝ := ∑ x, character n s x * f x

lemma twice (n) (f : Cube n → ℝ) (x : Cube n) : W n (W n f) x = 2^n * f x := by
  simp only [W, Finset.mul_sum]
  simp_rw [← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  have orth (t : Cube n) : ∑ i, character n x i * character n i t =
      if t = x then (2:ℝ)^n else 0 := by
    simpa only [char_symm n _ t, eq_comm (a := t) (b := x)] using
      (show ∑ i, character n x i * character n i t = if x=t then (2:ℝ)^n else 0 by
        simpa only [char_symm n _ t] using orthogonal n x t)
  simp [orth, ite_mul]

def plus (f : ℕ → ℝ) (j : ℕ) := f j + f (j+1)
def minus (f : ℕ → ℝ) (j : ℕ) := f j - f (j+1)

def layer (p m : ℕ) (f : ℕ → ℝ) : ℕ → ℝ := plus^[p] (minus^[m] f)

lemma layerP (p m) (f : ℕ → ℝ) : layer (p+1) m f = plus (layer p m f) := by
  simp [layer, Function.iterate_succ_apply']

lemma layerM (p m) (f : ℕ → ℝ) : layer p (m+1) f = minus (layer p m f) := by
  induction p with
  | zero => simp [layer, Function.iterate_succ_apply']
  | succ p ih => rw [layerP, ih, layerP]; funext j; simp [plus,minus]; ring

lemma row (n) (f : ℕ → ℝ) (s x : Cube n) (j : ℕ) :
    ∑ y, f (j + dist n x y) * character n s y =
      character n s x * layer (n-weight n s) (weight n s) f j := by
  induction n generalizing j with
  | zero => cases s; cases x; simp [Cube, character, layer, dist, weight]
  | succ n ih =>
    obtain ⟨b,s⟩ := s
    obtain ⟨c,x⟩ := x
    have h := weight_le n s
    have hs : n+1-weight n s = (n-weight n s)+1 := by omega
    rw [splitSum]
    cases b <;> cases c <;>
      simp [character, weight, dist, hs, layerP, layerM, plus, minus,
        show ∀ k, j + (1+k) = (j+1)+k by omega, ih, Finset.sum_neg_distrib] <;> try ring

def eigen (n) (f : ℕ → ℝ) (s : Cube n) := layer (n-weight n s) (weight n s) f 0

def form (n) (f : ℕ → ℝ) (w : Cube n → ℝ) :=
  ∑ x, w x * ∑ y, f (dist n x y) * w y

lemma diagonal (n) (f : ℕ → ℝ) (a : Cube n → ℝ) :
    form n f (W n a) = 2^n * ∑ s, eigen n f s * a s ^ 2 := by
  have act (x : Cube n) : ∑ y, f (dist n x y) * W n a y =
      ∑ t, character n t x * eigen n f t * a t := by
    simp only [W, Finset.mul_sum]
    simp_rw [← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [← Finset.sum_mul]
    simp_rw [char_symm n _ t]
    simpa [eigen] using congrArg (· * a t) (row n f t x 0)
  unfold form
  simp_rw [act, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp_rw [show ∀ x, W n a x * (character n t x * eigen n f t * a t) =
    character n t x * W n a x * (eigen n f t * a t) by intro x; ring]
  rw [← Finset.sum_mul]
  change W n (W n a) t * _ = _
  rw [twice]; ring

end
end CubeSpectrum
