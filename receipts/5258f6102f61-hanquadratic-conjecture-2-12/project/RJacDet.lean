import RJacOrth
import Mathlib.LinearAlgebra.Matrix.Block

/-!
The shift recurrence gives a unit lower triangular row operation.
A last-row expansion then reads off the successive Hankel determinants.
-/
namespace BinaryHan.Jacobi

noncomputable section

variable {c : ℝ} {f w b : ℕ → ℝ} {r : ℕ → ℕ → ℝ}

private def Leading (f : ℕ → ℝ) (n j : ℕ) (g : ℕ → ℝ) : Prop :=
  ∃ a : Fin n → ℝ, (∀ i, i.val = j → a i = 1) ∧
    (∀ i, j < i.val → a i = 0) ∧
    ∀ x : ℕ, ∑ i, a i * f (i.val+x) = g x

private lemma leading_raw (f : ℕ → ℝ) {n : ℕ} (j : ℕ) (hj : j < n) :
    Leading f n j (fun x => f (j+x)) := by
  let t : Fin n := ⟨j,hj⟩
  refine ⟨fun i => if i=t then 1 else 0, ?_, ?_, ?_⟩
  · intro i hi
    exact if_pos (Fin.ext hi)
  · intro i hi
    exact if_neg (show i ≠ t by intro h; subst i; simp [t] at hi)
  · intro x
    simp [ite_mul, t]

private lemma leading_combo {n j p q m : ℕ} {X Y Z T : ℕ → ℝ}
    (hx : Leading f n p X) (hy : Leading f n q Y) (hz : Leading f n m Z)
    (a b : ℝ) (hp : p=j) (hq : q<j) (hm : m<j)
    (ht : ∀ i, T i = X i + a*Y i + b*Z i) : Leading f n j T := by
  subst p
  obtain ⟨x, x1, x0, hx⟩ := hx
  obtain ⟨y, _, y0, hy⟩ := hy
  obtain ⟨z, _, z0, hz⟩ := hz
  refine ⟨fun i => x i + a*y i + b*z i, ?_, ?_, ?_⟩
  · intro i hi
    change x i + a*y i + b*z i = 1
    rw [x1 i hi, y0 i (by omega), z0 i (by omega)]
    ring
  · intro i hi
    change x i + a*y i + b*z i = 0
    rw [x0 i hi, y0 i (by omega), z0 i (by omega)]
    ring
  · intro i
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hx, hy, hz, ht]

private theorem leading_row (hr : Rows c f w b r) {n : ℕ}
    (j k : ℕ) (h : k+j < n) : Leading f n (k+j) (fun x => r j (k+x)) := by
  induction j using Nat.strong_induction_on generalizing k with
  | h j ih =>
    by_cases h0 : j=0
    · subst j
      simp only [Nat.add_zero, hr.first]
      exact leading_raw f k h
    by_cases h1 : j=1
    · subst j
      rw [show (fun x => r 1 (k+x)) = (fun x => f (k+1+x)) by
        funext x; rw [hr.second, show k+x+1=k+1+x by omega]]
      exact leading_raw f (k+1) h
    by_cases h2 : j=2
    · subst j
      refine leading_combo (leading_raw f (k+2) h)
        (leading_raw f (k+1) (show k+1 < n by omega))
        (leading_raw f k (show k<n by omega)) (-2) (2-c) rfl (by omega) (by omega) ?_
      intro i
      rw [hr.two, show k+i+2=k+2+i by omega, show k+i+1=k+1+i by omega]
      ring
    by_cases h3 : j=3
    · subst j
      refine leading_combo (ih 2 (by omega) (k+1) (by omega)) (ih 2 (by omega) k (by omega))
        (leading_raw f k (show k<n by omega)) (1+b 1) (4*(c-1)) (by omega) (by omega)
        (by omega) ?_
      intro i
      rw [hr.three, show k+i+1=k+1+i by omega]
    obtain ⟨m, rfl⟩ : ∃ m, j=m+1 := ⟨j-1, by omega⟩
    refine leading_combo (ih m (by omega) (k+1) (by omega)) (ih m (by omega) k (by omega))
      (ih (m-1) (by omega) k (by omega)) (-U c w b m) (-V c w b m)
      (by omega) (by omega) (by omega) ?_
    intro i
    rw [hr.step m (by omega), show k+i+1=k+1+i by omega]
    ring

/-- The determinant is preserved by the triangular change of rows. -/
theorem change_rows (hr : Rows c f w b r) (n : ℕ) :
    (Matrix.of fun i j : Fin n => r i.val j.val).det =
      (Matrix.of fun i j : Fin n => f (i.val+j.val)).det := by
  have h (i : Fin n) : Leading f n i.val (r i.val) := by
    simpa using leading_row hr i.val 0 (n:=n) (by omega)
  unfold Leading at h
  choose a ha1 ha0 ha using h
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of a
  have t : A.det = 1 := by
    rw [Matrix.det_of_lowerTriangular]
    · exact Finset.prod_eq_one (fun i _ => ha1 i i rfl)
    · intro i j hij
      exact ha0 i j hij
  have he : (Matrix.of fun i j : Fin n => r i.val j.val) =
      A * (Matrix.of fun i j : Fin n => f (i.val+j.val)) := by
    ext i j
    simpa only [Matrix.mul_apply, Matrix.of_apply, A] using (ha i j.val).symm
  rw [he, Matrix.det_mul, t, one_mul]

/-- The exact pivot recurrence for the determinants. -/
theorem det_step (hf : Moments c f) (law : Laws c w b) (hr : Rows c f w b r)
    (n : ℕ) (hn : 2 ≤ n) :
    (Matrix.of fun i j : Fin (n+1) => f (i.val+j.val)).det =
      r n n * (Matrix.of fun i j : Fin n => f (i.val+j.val)).det := by
  rw [← change_rows hr (n+1), ← change_rows hr n]
  rw [Matrix.det_succ_row _ (Fin.last n), Finset.sum_eq_single (Fin.last n)]
  · rw [Fin.succAbove_last, Fin.val_last, Matrix.of_apply, Fin.val_last,
      ← two_mul, pow_mul, show (-1 : ℝ)^2 = 1 by norm_num, one_pow, one_mul]
    rfl
  · intro i _ hi
    have h : i.val < n := by
      by_contra! he
      exact hi (Fin.ext (by simp; omega))
    rw [Matrix.of_apply, Fin.val_last, lower_zero hf law hr n i.val hn h]
    ring
  · exact fun h => False.elim (h (Finset.mem_univ _))

lemma det_two (hf : Moments c f) :
    (Matrix.of fun i j : Fin 2 => f (i.val+j.val)).det = -1 := by
  rw [Matrix.det_fin_two]
  norm_num [hf.zero, hf.one]

end
end BinaryHan.Jacobi
