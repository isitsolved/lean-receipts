import HEvenTab
import HOddTab
import HInitial
import HOutput

/-! The five consequences of the linear certificate for the two lift polynomials. -/
namespace Han.Cert
open Polynomial
noncomputable section

theorem invariant {g : ℕ → ℤ} (hg : Model g) (l : ℕ) : Laws (table g l) := by
  induction l using Nat.binaryRec with
  | zero => exact laws_initial hg
  | bit b l ih =>
    rw [Nat.bit_val]
    cases b
    · change Laws (table g (2*l))
      rw [table_even hg]
      exact ih.evenTab_laws
    · change Laws (table g (2*l+1))
      rw [table_odd hg]
      exact ih.oddTab_laws

def diff (r : ℤ[X]) : ℤ[X] := X * r - r

theorem E_D (g : ℕ → ℤ) (i : ℕ) (r : ℤ[X]) :
    E g i (diff r) = E g (i+1) r - E g i r := by rw [diff, E_sub, E_X]

theorem d_square (r : ℤ[X]) : diff r * diff r = diff (diff (r*r)) := by
  unfold diff; ring

theorem a_cert {g : ℕ → ℤ} (hg : Model g) (l : ℕ) :
    4 ∣ E g 1 (diff (P l + Q l) * diff (P l + Q l)) - 2 := by
  have h := (invariant hg l).output.1
  simp only [table, col] at h
  rw [d_square, show (P l+Q l)*(P l+Q l) =
    P l*P l + P l*Q l + (P l*Q l + Q l*Q l) by ring]
  simp only [E_D, E_add, Nat.reduceAdd]
  omega

theorem b_cert {g : ℕ → ℤ} (hg : Model g) (l : ℕ) :
    let r := diff (X*P l)
    (8 ∣ E g 1 (r*r) - 4*E g 1 r) ∧
    (4 ∣ E g 2 r - E g 1 r - 2*E g 1 r - 2) ∧
    (8 ∣ E g 2 (r*r) - E g 1 (r*r)) ∧
    (2 ∣ E g 1 r - E g 2 r) := by
  have h := (invariant hg l).output.2
  simp only [table, col] at h
  obtain ⟨h1,h2,h3,h4⟩ := h
  dsimp only
  simp only [d_square, show X*P l*(X*P l) = X*(X*(P l*P l)) by ring,
    E_D, E_X, Nat.reduceAdd]
  refine ⟨?_,?_,?_,?_⟩ <;> omega

end
end Han.Cert
