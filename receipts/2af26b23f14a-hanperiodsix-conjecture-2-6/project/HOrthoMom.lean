import HOrthoLift
import HParity

/-! The normalized Schur form is alternating modulo two. On its mixed-parity
part, the moments are given by the functional evaluated against X(X+1). -/
namespace Han.Ortho
open Polynomial
open scoped CharTwo
noncomputable section

variable {g : ℕ → ℤ}

def inc (g : ℕ → ℤ) (n : ℕ) : ℤ := (g (n+1) - prev g n) / 2

def dig (g : ℕ → ℤ) (n : ℕ) : F := inc g n

theorem prev_succ (g : ℕ → ℤ) (k : ℕ) : prev g (k+1) = g k := by
  simp [prev]

theorem pred_odd (hg : Model g) (k : ℕ) : (prev g k - g k) % 2 = 1 := by
  cases k with
  | zero => rw [prev, if_pos rfl, hg.zero]
            decide
  | succ k =>
    rw [prev_succ]
    have h₀ := hg.parity k
    have h₁ := hg.parity (k+1)
    omega

theorem prev_double (hg : Model g) (k : ℕ) : prev g (2*k) = -2 * prev g k := by
  cases k with
  | zero => simp [prev]
  | succ k =>
    rw [show 2*(k+1) = (2*k+1)+1 by omega, prev_succ, hg.odd, prev_succ]

theorem dig_digits (hg : Model g) : Digits (dig g) := by
  constructor
  · intro k
    have hd := pred_odd hg k
    have h : (inc g (2*k) : ℤ) ≡ 1 [ZMOD ↑(2:ℕ)] := by
      rw [inc, hg.odd, prev_double hg]
      unfold Int.ModEq
      omega
    unfold dig
    simpa using (ZMod.intCast_eq_intCast_iff _ _ 2).mpr h
  · intro k
    have hd := pred_odd hg k
    have h : inc g (2*k+1) ≡ 1 + inc g k [ZMOD ↑(2:ℕ)] := by
      rw [inc, inc, show 2*k+1+1 = 2*(k+1) by omega,
        prev_succ, hg.even (k+1), hg.even k, prev_succ]
      unfold Int.ModEq
      omega
    unfold dig
    simpa using (ZMod.intCast_eq_intCast_iff _ _ 2).mpr h

def cut (d : ℕ → F) (i : ℕ) : F := d (i+4) + d (i+2)
def cutMom (g : ℕ → ℤ) (p : ℤ[X]) : ℤ := fm g (van (van p)) / 2

theorem cutMom_mono (hg : Model g) (i : ℕ) (c : ℤ) :
    cutMom g (monomial i c) = (inc g (i+4) - inc g (i+2)) * c := by
  have h : van (van (monomial i c)) =
      (monomial (i+4) c - monomial (i+2) c) -
      (monomial (i+2) c - monomial i c) := by
    simp only [van, ← C_mul_X_pow_eq_monomial, pow_add]
    ring
  have e : g (i+4+1) - g (i+2+1) - (g (i+2+1) - g (i+1)) =
      2 * (inc g (i+4) - inc g (i+2)) := by
    rw [inc, inc, prev_succ, prev_succ, mul_sub]
    change g (i+3+2) - g (i+3) - (g (i+1+2) - g (i+1)) = _
    rw [Int.mul_ediv_cancel' (hg.step (i+3)), Int.mul_ediv_cancel' (hg.step (i+1))]
  rw [cutMom, h]
  simp only [map_sub, fm, mom_monomial, ← sub_mul]
  rw [e, mul_assoc, Int.mul_ediv_cancel_left _ (by decide : (2:ℤ) ≠ 0)]

theorem cutMom_cast (hg : Model g) (p : ℤ[X]) :
    (cutMom g p : F) = lm (cut (dig g)) (rd p) := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    have h : cutMom g (a+b) = cutMom g a + cutMom g b := by
      have e : van (van (a+b)) = van (van a) + van (van b) := by simp [van, mul_add]
      have h₁ := fm_van_even g hg (van a)
      have h₂ := fm_van_even g hg (van b)
      unfold cutMom
      rw [e, map_add]
      omega
    rw [h, Int.cast_add, ha, hb, map_add, map_add]
  | monomial i c =>
    have h : rd (monomial i c) = monomial i (c : F) :=
      Polynomial.map_monomial (Int.castRingHom F)
    rw [cutMom_mono hg, h, lm_mono, Int.cast_mul, Int.cast_sub, CharTwo.sub_eq_add]
    rfl

theorem sch_cast (hg : Model g) (p r : ℤ[X]) :
    (sch g p r : F) = lm (cut (dig g)) (rd p * rd r) := by
  have h : beta g p r = cutMom g (p*r) := by
    unfold beta cutMom
    rw [show van p * van r = van (van (p*r)) by unfold van; ring]
  rw [← map_mul, ← cutMom_cast hg]
  have hm : sch g p r ≡ cutMom g (p*r) [ZMOD ↑(2:ℕ)] := by
    unfold sch
    rw [h]
    unfold Int.ModEq
    omega
  exact (ZMod.intCast_eq_intCast_iff _ _ 2).mpr hm

variable {d : ℕ → F}

theorem Digits.cut_even (hd : Digits d) (j : ℕ) : cut d (2*j) = 0 := by
  rw [cut, show 2*j+4 = 2*(j+2) by omega, show 2*j+2 = 2*(j+1) by omega,
    hd.even, hd.even, CharTwo.add_self_eq_zero]

theorem Digits.cut_odd (hd : Digits d) (j : ℕ) :
    cut d (2*j+1) = d (j+2) + d (j+1) := by
  rw [cut, show 2*j+1+4 = 2*(j+2)+1 by omega, show 2*j+1+2 = 2*(j+1)+1 by omega,
    hd.odd, hd.odd, add_add_add_comm, CharTwo.add_self_eq_zero, zero_add]

theorem Digits.alternating (hd : Digits d) (p : R) : lm (cut d) (p^2) = 0 := by
  induction p using by_powers with
  | z => simp
  | x j => rw [← pow_mul, Nat.mul_comm, lm_pow, hd.cut_even]
  | a p q hp hq => rw [CharTwo.add_sq, map_add, hp, hq, zero_add]

theorem Digits.mixed (hd : Digits d) (p : R) :
    lm (cut d) (X*p^2) = lm d (X*(X+1)*p) := by
  induction p using by_powers with
  | z => simp
  | x j =>
    have h : (X : R)*(X+1)*X^j = X^(j+2)+X^(j+1) := by
      rw [pow_add, pow_succ]
      ring
    rw [← pow_mul, Nat.mul_comm, ← pow_succ', lm_pow, hd.cut_odd, h, map_add,
      lm_pow, lm_pow]
  | a p q hp hq => rw [CharTwo.add_sq, mul_add, mul_add, map_add, map_add, hp, hq]

end
end Han.Ortho
