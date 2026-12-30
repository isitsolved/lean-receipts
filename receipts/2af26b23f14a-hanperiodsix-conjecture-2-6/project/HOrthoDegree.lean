import HPair
import Mathlib.Algebra.Polynomial.Monic

/-! The integral basis changes are triangular with diagonal entries one. -/
namespace Han
open Polynomial
noncomputable section

namespace Ortho

def Shape (p : ℤ[X]) (n : ℕ) : Prop := p.Monic ∧ p.natDegree = n

theorem Shape.mul {p r : ℤ[X]} {m n : ℕ} (hp : Shape p m) (hr : Shape r n) :
    Shape (p*r) (m+n) :=
  ⟨hp.1.mul hr.1, by rw [natDegree_mul hp.1.ne_zero hr.1.ne_zero, hp.2, hr.2]⟩

theorem Shape.sum {p r : ℤ[X]} {m n : ℕ} (hp : Shape p m) (hr : Shape r n)
    (hlt : n < m) : Shape (p+r) m := by
  have h : r.natDegree < p.natDegree := by rw [hr.2, hp.2]; exact hlt
  exact ⟨hp.1.add_of_left (degree_lt_degree h),
    (natDegree_add_eq_left_of_natDegree_lt h).trans hp.2⟩

theorem Shape.double {p : ℤ[X]} {m : ℕ} (hp : Shape p m) : Shape (dbl p) (m*2) := by
  unfold dbl
  exact ⟨hp.1.comp (monic_X.pow 2) (by simp), by rw [natDegree_comp, hp.2]; simp⟩

theorem shapeX (n : ℕ) : Shape (X^n) n :=
  ⟨monic_X.pow n, by simp⟩

theorem shapeT : Shape T 3 := by
  unfold T
  rw [add_comm]
  exact (shapeX 3).sum (shapeX 2) (by decide)

def PairShape (n : ℕ) : Prop :=
  Shape (P n) (3*n) ∧ (n ≠ 0 → Shape (Q n) (3*n-3))

theorem PairShape.sum {n : ℕ} (h : PairShape n) : Shape (P n + Q n) (3*n) := by
  by_cases h0 : n = 0
  · subst n
    rw [Q_zero, add_zero]
    exact h.1
  · exact h.1.sum (h.2 h0) (by omega)

theorem pairShape (n : ℕ) : PairShape n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n = 0
    · subst n
      exact ⟨by simp [Shape], fun h => (h rfl).elim⟩
    have ht := ih (n/2) (by omega)
    by_cases he : n % 2 = 0
    · have ev := ht.sum.double
      have eq := shapeT.mul (ht.2 (by omega)).double
      constructor
      · rw [← show 2*(n/2) = n by omega, P_even]
        convert ev using 1; omega
      intro _
      rw [← show 2*(n/2) = n by omega, Q_even]
      convert eq using 1; omega
    · have ev := shapeT.mul ht.1.double
      have eq := ht.sum.double
      constructor
      · rw [← show 2*(n/2)+1 = n by omega, P_odd]
        convert ev using 1; omega
      intro _
      rw [← show 2*(n/2)+1 = n by omega, Q_odd]
      convert eq using 1; omega

theorem qa_shape (n : ℕ) : Shape (qa n) (6*n) := by
  unfold qa
  rw [show 6*n = 3*n*2 by omega]
  exact (pairShape n).sum.double

theorem qb_shape (n : ℕ) : Shape (qb n) (6*n+2) := by
  unfold qb
  have h : Shape (X : ℤ[X]) 1 := ⟨monic_X, natDegree_X⟩
  rw [show 6*n+2 = (1+3*n)*2 by omega]
  exact (h.mul (pairShape n).1).double

theorem q_shape (i : ℕ) : Shape (q i) i := by
  unfold q
  split
  · convert (shapeX (i%6)).mul (qa_shape (i/6)) using 1; omega
  · convert (shapeX (i%6-2)).mul (qb_shape (i/6)) using 1; omega

end Ortho

theorem q_monic (i : ℕ) : (q i).Monic := (Ortho.q_shape i).1
theorem q_degree (i : ℕ) : (q i).natDegree = i := (Ortho.q_shape i).2

end
end Han
