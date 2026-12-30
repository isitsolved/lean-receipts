import HBase
import Mathlib.Data.Nat.BinaryRec

/-! Binary integral lifts of the two successive denominators. -/
namespace Han
open Polynomial
noncomputable section

def dbl (p : ℤ[X]) : ℤ[X] := p.comp (X^2)
def T : ℤ[X] := X^2 + X^3

def pairStep (b : Bool) (_ : ℕ) (z : ℤ[X] × ℤ[X]) : ℤ[X] × ℤ[X] :=
  if b then (T * dbl z.1, dbl (z.1+z.2)) else (dbl (z.1+z.2), T * dbl z.2)

def pq : ℕ → ℤ[X] × ℤ[X] :=
  Nat.binaryRec (motive := fun _ => ℤ[X] × ℤ[X]) (1,0) pairStep

def P (l : ℕ) : ℤ[X] := (pq l).1
def Q (l : ℕ) : ℤ[X] := (pq l).2

@[simp] theorem P_zero : P 0 = 1 := by simp [P, pq]
@[simp] theorem Q_zero : Q 0 = 0 := by simp [Q, pq]

private theorem pq_bit (b : Bool) (l : ℕ) : pq (2*l + b.toNat) = pairStep b l (pq l) := by
  rw [← Nat.bit_val]
  exact Nat.binaryRec_eq b l (.inl (by simp [pairStep, dbl]))

theorem P_even (l : ℕ) : P (2*l) = dbl (P l + Q l) :=
  congrArg Prod.fst (pq_bit false l)
theorem Q_even (l : ℕ) : Q (2*l) = T * dbl (Q l) :=
  congrArg Prod.snd (pq_bit false l)
theorem P_odd (l : ℕ) : P (2*l+1) = T * dbl (P l) :=
  congrArg Prod.fst (pq_bit true l)
theorem Q_odd (l : ℕ) : Q (2*l+1) = dbl (P l + Q l) :=
  congrArg Prod.snd (pq_bit true l)

def qa (l : ℕ) : ℤ[X] := dbl (P l + Q l)
def qb (l : ℕ) : ℤ[X] := dbl (X * P l)
def q (i : ℕ) : ℤ[X] :=
  if i % 6 < 2 then X^(i%6) * qa (i/6) else X^(i%6-2) * qb (i/6)

theorem q_a (l i : ℕ) (hi : i < 2) : q (6*l+i) = X^i * qa l := by
  have hm : (6*l+i)%6 = i := by omega
  have hd : (6*l+i)/6 = l := by omega
  simp [q, hm, hd, hi]

theorem q_b (l i : ℕ) (hi : i < 4) : q (6*l+2+i) = X^i * qb l := by
  have hm : (6*l+2+i)%6 = 2+i := by omega
  have hd : (6*l+2+i)/6 = l := by omega
  simp [q, hm, hd, show ¬ 2+i < 2 by omega]

end
end Han
