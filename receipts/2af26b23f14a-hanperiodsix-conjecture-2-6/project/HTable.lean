import HDecimation

/-! Five streams and their binary transitions. -/
namespace Han.Cert
open Polynomial
noncomputable section

abbrev StreamZ := ℕ → ℤ
structure Tab where
  p : StreamZ
  q : StreamZ
  pp : StreamZ
  pq : StreamZ
  qq : StreamZ

def col (g : ℕ → ℤ) (f : ℤ[X]) : StreamZ := fun i => E g i f
def table (g : ℕ → ℤ) (l : ℕ) : Tab :=
  ⟨col g (P l), col g (Q l), col g (P l * P l), col g (P l * Q l), col g (Q l * Q l)⟩

def dec (f : StreamZ) (i : ℕ) : ℤ :=
  if i % 2 = 0 then -2 * f (i/2) else f (i/2+1) - f (i/2)
def tr (f : StreamZ) (i : ℕ) : ℤ := f (i+2) + f (i+3)

def evenTab (v : Tab) : Tab :=
  ⟨dec (v.p + v.q), tr (dec v.q),
   dec (v.pp + v.pq + (v.pq + v.qq)), tr (dec (v.pq + v.qq)), tr (tr (dec v.qq))⟩
def oddTab (v : Tab) : Tab :=
  ⟨tr (dec v.p), dec (v.p + v.q), tr (tr (dec v.pp)),
   tr (dec (v.pp + v.pq)), dec (v.pp + v.pq + (v.pq + v.qq))⟩

theorem col_dbl {g : ℕ → ℤ} (hg : Model g) (f : ℤ[X]) :
    col g (dbl f) = dec (col g f) := by
  funext i
  simp only [col, dec]
  split
  · have a := E0 hg (i/2) f
    rwa [show 2*(i/2) = i by omega] at a
  · have a := E1 hg (i/2) f
    rwa [show 2*(i/2)+1 = i by omega] at a

theorem col_t (g : ℕ → ℤ) (p : ℤ[X]) : col g (T * p) = tr (col g p) := by
  funext i
  simp only [col, T, add_mul, E_add, E_shift, tr]

theorem col_add (g : ℕ → ℤ) (p q : ℤ[X]) : col g (p+q) = col g p + col g q := by
  funext i; simp [col, E_add]

theorem table_even {g : ℕ → ℤ} (hg : Model g) (l : ℕ) :
    table g (2*l) = evenTab (table g l) := by
  have e₁ : dbl (P l+Q l) * dbl (P l+Q l) =
      dbl (P l*P l + P l*Q l + (P l*Q l + Q l*Q l)) := by
    rw [← dil_mul]; congr 1; ring
  have e₂ : dbl (P l+Q l) * (T * dbl (Q l)) = T * dbl (P l*Q l + Q l*Q l) := by
    rw [← add_mul, dil_mul]; ring
  have e₃ : T * dbl (Q l) * (T * dbl (Q l)) = T * (T * dbl (Q l*Q l)) := by
    rw [dil_mul]; ring
  simp only [table, P_even, Q_even, e₁, e₂, e₃, col_t, col_dbl hg, col_add, evenTab]

theorem table_odd {g : ℕ → ℤ} (hg : Model g) (l : ℕ) :
    table g (2*l+1) = oddTab (table g l) := by
  have e₁ : dbl (P l+Q l) * dbl (P l+Q l) =
      dbl (P l*P l + P l*Q l + (P l*Q l + Q l*Q l)) := by
    rw [← dil_mul]; congr 1; ring
  have e₂ : T * dbl (P l) * dbl (P l+Q l) = T * dbl (P l*P l + P l*Q l) := by
    rw [← mul_add, dil_mul]; ring
  have e₃ : T * dbl (P l) * (T * dbl (P l)) = T * (T * dbl (P l*P l)) := by
    rw [dil_mul]; ring
  simp only [table, P_odd, Q_odd, e₁, e₂, e₃, col_t, col_dbl hg, col_add, oddTab]

end
end Han.Cert
