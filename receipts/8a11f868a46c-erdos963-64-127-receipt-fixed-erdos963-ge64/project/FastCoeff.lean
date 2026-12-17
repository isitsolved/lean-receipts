import Certificate
open H17Proof
namespace H17Proof

def term (w : ℤ) (n : ℕ) (z : ℤ) : ℤ :=
  if w = 0 then 0 else if n = 0 then 0 else w*z

def fast : List Vec → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ
  | [], a,b,c,d,e,f => if a+b+c+d+e+f = 0 then 1 else 0
  | w::ws, a,b,c,d,e,f =>
    term (w 0) a (fast ws (a-1) b c d e f) +
    term (w 1) b (fast ws a (b-1) c d e f) +
    term (w 2) c (fast ws a b (c-1) d e f) +
    term (w 3) d (fast ws a b c (d-1) e f) +
    term (w 4) e (fast ws a b c d (e-1) f) +
    term (w 5) f (fast ws a b c d e (f-1))

theorem fast_eq (L : List Vec) (v : Fin 6 → ℕ) :
    fast L (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) = recCoeff L v := by
  induction L generalizing v with
  | nil =>
    have h : (v 0 + v 1 + v 2 + v 3 + v 4 + v 5 = 0) ↔ ∀ i, v i = 0 := by
      constructor
      · intro he i
        fin_cases i <;> simp <;> omega
      · intro hv
        simp [hv]
    simp only [recCoeff,fast,h]
  | cons w ws ih =>
    rw [fast,recCoeff]
    simp only [← ih, Fin.sum_univ_succ, Fin.succ_zero_eq_one, add_zero]
    have T (z : ℤ) (n : ℕ) (y : ℤ) :
        term z n y = z * (if n = 0 then 0 else y) := by
      unfold term
      split <;> split <;> simp_all
    simp [T, add_assoc]

#print axioms fast_eq
end H17Proof
