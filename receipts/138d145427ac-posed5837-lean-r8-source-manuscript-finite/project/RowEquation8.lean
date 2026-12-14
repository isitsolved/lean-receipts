import RowTrinomial8
import Mathlib.RingTheory.Coprime.Lemmas

/-! The infinitesimal symmetry of (X-1)Y^d-s is
d(1-X)∂_X+Y∂_Y.  On a monic factor the symmetry has eigenvalue u.
All equalities are truncated, and neither integer division nor
cancellation of a factorial in the coefficient ring is used. -/
noncomputable section
open Polynomial Finset
namespace Trinomial.RowDerivative
variable {R : Type*} [CommRing R] {u v d n e : ℕ} {s : R}

def convolution (A B : ℕ → R[X]) (n : ℕ) : R[X] :=
  ∑ ij ∈ antidiagonal n, A ij.1 * B ij.2

def up (A : ℕ → R[X]) (n : ℕ) := C ((n+1:ℕ):R) * A (n+1)

def diag (A : ℕ → R[X]) (n : ℕ) := C (n:R) * A n

lemma diag_mul (A B : ℕ → R[X]) (n : ℕ) :
    diag (convolution A B) n = convolution (diag A) B n + convolution A (diag B) n := by
  unfold diag convolution
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro ij hij
  rw [← mem_antidiagonal.mp hij,Nat.cast_add,map_add]
  ring

lemma up_mul (A B : ℕ → R[X]) (n : ℕ) :
    up (convolution A B) n = convolution (up A) B n + convolution A (up B) n := by
  change diag (convolution A B) (n+1) = _
  rw [diag_mul]
  unfold convolution
  rw [Finset.Nat.sum_antidiagonal_succ,Finset.Nat.sum_antidiagonal_succ'
    (f:=fun ij => A ij.1 * diag B ij.2)]
  simp only [diag,up,Nat.cast_zero,map_zero,zero_mul,mul_zero,zero_add]

def err (d : ℕ) (u : R) (A : ℕ → R[X]) (n : ℕ) :=
  C (d:R)*(up A n - diag A n) + X*derivative (A n) - C (u:R)*A n

lemma err_mul (d : ℕ) (u v : R) (A B : ℕ → R[X]) (n : ℕ) :
    err d (u+v) (convolution A B) n =
    convolution (err d u A) B n + convolution A (err d v B) n := by
  unfold err
  rw [up_mul,diag_mul]
  unfold convolution
  rw [map_sum,map_add,← sum_add_distrib,← sum_add_distrib,
    ← sum_sub_distrib,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro ij _
  rw [derivative_mul]
  ring

lemma conv_first {A B : ℕ → R[X]} (h : ∀ j < n, A j = 0) :
    convolution A B n = A n * B 0 := by
  unfold convolution
  rw [sum_eq_single_of_mem (n,0) (by simp)]
  · intro a ha hne
    obtain ⟨i,j⟩ := a
    have hij : i+j = n := mem_antidiagonal.mp ha
    rw [h i (by simp at hne;omega),zero_mul]

lemma conv_comm (A B : ℕ → R[X]) (n : ℕ) : convolution A B n = convolution B A n := by
  unfold convolution
  rw [← Finset.Nat.sum_antidiagonal_swap (f:=fun ij => A ij.1 * B ij.2)]
  simp [mul_comm]

lemma err_short {A : ℕ → R[X]} (hle : (A 0).natDegree = u)
    (hs : ∀ j, 0 < j → ∀ i, u ≤ i → (A j).coeff i = 0) (d n : ℕ) (i : ℕ) (hi : u ≤ i) :
    (err d (u:R) A n).coeff i = 0 := by
  rw [err,coeff_sub,coeff_add,coeff_C_mul,coeff_sub,up,diag,coeff_C_mul,coeff_C_mul,
    hs _ (by omega) _ hi,euler_coeff,coeff_C_mul]
  by_cases hn : n = 0
  · subst n
    rcases hi.eq_or_lt with rfl|hlt
    · simp [mul_comm]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : (A 0).natDegree < i)];ring
  · rw [hs n (by omega) _ hi];ring

lemma kill_row {A B U V : R[X]} (hc : IsCoprime A B) (ha : A.Monic)
    (hd : A.natDegree = u) (hU : ∀ i, u ≤ i → U.coeff i = 0)
    (hs : U*B + V*A = 0) : U = 0 ∧ V = 0 := by
  have hdv : A ∣ U*B := by
    rw [eq_neg_of_add_eq_zero_left hs];exact dvd_neg.mpr (dvd_mul_left _ _)
  have hu := monic_short ha hd (hc.dvd_of_dvd_mul_right hdv) hU
  refine ⟨hu,?_⟩
  rw [hu,zero_mul,zero_add] at hs
  by_contra hv
  have hne : V.leadingCoeff * A.leadingCoeff ≠ 0 := by
    rw [ha.leadingCoeff,mul_one];exact leadingCoeff_ne_zero.mpr hv
  exact hne (by rw [← leadingCoeff_mul' hne,hs,leadingCoeff_zero])

theorem err_vanish {A B : ℕ → R[X]} (hc : IsCoprime (A 0) (B 0))
    (ha : (A 0).Monic) (hd : (A 0).natDegree = u)
    (hs : ∀ j, 0 < j → ∀ i, u ≤ i → (A j).coeff i = 0)
    (h : ∀ n, n+1 < e → err d 0 (convolution A B) n = 0)
    (hn : n+1 < e) : err d (u:R) A n = 0 ∧ err d (-(u:R)) B n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hm := h n hn
    rw [← add_neg_cancel (u:R),err_mul,conv_comm A (err d (-(u:R)) B),
      conv_first (fun j hj => (ih j hj (by omega)).1),
      conv_first (fun j hj => (ih j hj (by omega)).2)] at hm
    exact kill_row hc ha hd (err_short hd hs d n) hm

#print axioms err_vanish
end Trinomial.RowDerivative
