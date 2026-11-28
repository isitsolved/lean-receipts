import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Cast.Order

namespace FiveGrid

/-- The one-coordinate third difference on the four signed numerators. -/
def four (f : ℤ → ℚ) : ℚ := -f (-3) + 3 * f (-1) - 3 * f 1 + f 3

/-- Accumulate the first two elementary symmetric functions of the scaled
coordinate factors. Each point coordinate is its integer numerator over four. -/
def quadratic : ℕ → ℤ → ℤ → ℚ
  | 0, _, e => 256 / (e : ℚ)
  | n+1, s, e => four fun x => four fun y =>
      let t := 16 - x*y
      quadratic n (s+t) (e+s*t)

def six (f : ℤ → ℚ) : ℚ :=
  18*(f 1 - f (-1)) - 12*(f 3 - f (-3)) + 2*(f 9 - f (-9))

theorem compress (f : ℤ → ℚ) :
    (four fun x => four fun y => f (x*y)) = six f := by
  norm_num [four, six]
  ring

def value : ℕ → ℤ → ℤ → ℚ
  | 0, _, e => 256 / (e : ℚ)
  | n+1, s, e => six fun p =>
      let t := 16-p
      value n (s+t) (e+s*t)

theorem quadratic_eq (n : ℕ) (s e : ℤ) : quadratic n s e = value n s e := by
  induction n generalizing s e with
  | zero => rfl
  | succ n ih =>
    simp only [quadratic, value, ih]
    exact compress (fun p => value n (s+(16-p)) (e+s*(16-p)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem negative : quadratic 5 0 0 < -(1/51000 : ℚ) := by
  rw [quadratic_eq]
  decide +kernel


@[reducible] def Grid : ℕ → Type
  | 0 => Unit
  | n+1 => Fin 4 × Grid n

@[instance_reducible] instance gridFinite (n : ℕ) : Fintype (Grid n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih => exact @instFintypeProd (Fin 4) (Grid n) inferInstance ih

def digit (i : Fin 4) : ℤ := 2 * (i.val : ℤ) - 3
def weight (i : Fin 4) : ℚ := ![-1,3,-3,1] i

def tensor : (n : ℕ) → Grid n → ℚ
  | 0, _ => 1
  | n+1, (i,x) => weight i * tensor n x

def entry : (n : ℕ) → ℤ → ℤ → Grid n → Grid n → ℚ
  | 0, _, e, _, _ => 256 / (e : ℚ)
  | n+1, s, e, (i,x), (j,y) =>
    let t := 16 - digit i * digit j
    entry n (s+t) (e+s*t) x y

lemma four_sum (f : ℤ → ℚ) : (∑ i, weight i * f (digit i)) = four f := by
  rw [Fin.sum_univ_four]
  change (-1)*f (-3) + 3*f (-1) + (-3)*f 1 + 1*f 3 = _
  unfold four
  ring

lemma split (n : ℕ) (f : Grid (n+1) → ℚ) :
    ∑ x, f x = ∑ i : Fin 4, ∑ x : Grid n, f (i,x) := by
  change (∑ x : Fin 4 × Grid n, f x) = _
  rw [Fintype.sum_prod_type]

theorem grid_form (n : ℕ) (s e : ℤ) :
    (∑ x : Grid n, ∑ y : Grid n, tensor n x * tensor n y * entry n s e x y) =
      quadratic n s e := by
  induction n generalizing s e with
  | zero => simp [Grid, tensor, entry, quadratic]
  | succ n ih =>
    rw [split]
    apply Eq.trans _ (show (∑ i, weight i * (∑ j, weight j *
      quadratic n (s+(16-digit i*digit j)) (e+s*(16-digit i*digit j)))) = _ from by
        let g (a b : ℤ) := quadratic n (s+(16-a*b)) (e+s*(16-a*b))
        change (∑ i, weight i * (∑ j, weight j * g (digit i) (digit j))) = _
        simp only [four_sum (g _)]
        exact four_sum (fun a => four (g a)))
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [split n]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← ih]
    simp only [Finset.mul_sum, tensor, entry]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring

theorem grid_negative :
    (∑ x : Grid 5, ∑ y : Grid 5, tensor 5 x * tensor 5 y * entry 5 0 0 x y)
      < -(1/51000 : ℚ) := by
  rw [grid_form]
  exact negative

end FiveGrid
