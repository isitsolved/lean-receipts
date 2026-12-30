import RGramJac
import Mathlib.LinearAlgebra.Matrix.Block

/-! The finite weighted pairing for the Jacobi recurrence. -/
namespace FiveHan.Gram

def h : ℕ → ℤ
  | 0 => 1
  | i+1 => h i * c i

lemma support (t i : ℕ) (hi : t < i) : u t i = 0 := by
  induction t generalizing i with
  | zero => exact if_neg (by omega)
  | succ t ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [u, ih i (by omega), ih (i+1) (by omega), ih (i+2) (by omega)]
      ring

lemma lead (t : ℕ) : u t t = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [u, ih, support t (t+1) (by omega), support t (t+2) (by omega)]
    ring

def pair (n i j : ℕ) : ℤ := ∑ k : Fin n, u i k.val * (h k.val * u j k.val)

private lemma pair_add (n i j : ℕ) :
    pair (n+1) i j = pair n i j + u i n * (h n * u j n) := by
  unfold pair
  rw [Fin.sum_univ_castSucc]
  rfl

/-- The weighted adjoint identity with its exact boundary term. -/
theorem balance (n i j : ℕ) :
    pair (n+1) (i+1) j - pair (n+1) i (j+1) =
    h (n+1) * (u i (n+1) * u j n - u i n * u j (n+1)) := by
  induction n with
  | zero =>
    rw [pair_add, pair_add, add_sub_add_comm]
    have hz (r s : ℕ) : pair 0 r s = 0 := by simp [pair]
    rw [hz, hz, u, u, show h 1 = h 0 * c 0 from rfl]
    ring
  | succ n ih =>
    rw [pair_add (n+1), pair_add (n+1), add_sub_add_comm, ih, u, u,
      show h (n+2) = h (n+1) * c (n+1) from rfl]
    ring

lemma pair_eq (n i j : ℕ) (hi : i < n) : pair n i j = moment (i+j) := by
  induction i generalizing j with
  | zero =>
    let z : Fin n := ⟨0,hi⟩
    unfold pair
    rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
    · rw [Nat.zero_add]
      change u 0 0 * (h 0 * u j 0) = u j 0
      rw [lead, h, one_mul, one_mul]
    · intro k _ hk
      rw [support 0 k.val (by
        by_contra! he
        exact hk (Fin.ext (show k.val = 0 by omega))), zero_mul]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have eq := balance n i j
      rw [support i (n+1) (by omega), support i n (by omega),
        zero_mul, zero_mul, sub_zero, mul_zero, sub_eq_zero] at eq
      rw [eq, ih (j+1) (by omega), show i+1+j=i+(j+1) by omega]

def U (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j => u j.val i.val

def W (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.diagonal (fun i : Fin n => h i.val)

theorem U_det (n : ℕ) : (U n).det = 1 := by
  rw [Matrix.det_of_upperTriangular]
  · exact Finset.prod_eq_one (fun i _ => lead i.val)
  · intro i j hij
    exact support j.val i.val hij

private lemma at_index {n t : ℕ} (ht : t < n) (k : ℕ) (x : ℤ) :
    (∑ j : Fin n, (if j.val = k then x else 0) * u t j.val) = x * u t k := by
  by_cases hk : k < n
  · rw [Finset.sum_eq_single_of_mem (⟨k,hk⟩ : Fin n) (Finset.mem_univ _)]
    · simp
    · intro j _ hj
      rw [if_neg (show j.val ≠ k from fun he => hj (Fin.ext he)), zero_mul]
  · rw [support t k (by omega), mul_zero]
    exact Finset.sum_eq_zero fun j _ => by rw [if_neg (show j.val ≠ k by omega), zero_mul]

private theorem step (n : ℕ) (i j : Fin n) :
    (J n * U n) i j = u (j.val+1) i.val := by
  rw [Matrix.mul_apply]
  change (∑ k : Fin n, entry i.val k.val * u j.val k.val) = _
  cases hi : i.val with
  | zero =>
    simp only [entry, Nat.succ_ne_zero, if_false, zero_add, add_mul,
      Finset.sum_add_distrib, at_index j.isLt, u]
  | succ k =>
    simp only [entry, Nat.succ.injEq, add_mul, Finset.sum_add_distrib,
      at_index j.isLt, one_mul, u]

theorem factor (n : ℕ) :
    hankel moment n = (U n).transpose * (W n * (J n * U n)) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, W, Matrix.diagonal_mul, step]
  exact (pair_eq n i.val (j.val+1) i.isLt).symm

end FiveHan.Gram
