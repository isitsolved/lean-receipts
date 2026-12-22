import Mathlib

/-!
# Power-series infrastructure

* `ser e g = ∑ⱼ g j X^(e j)` for exponent maps with `j ≤ e j`;
* `ev S`, `od S`: the even and odd parts, `S = ev S (X²) + X · od S (X²)`;
* `DivBy m S`: every coefficient of `S` is divisible by `m`;
* `frob`: `S² ≡ S(X²) (mod 2)`.
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace Solution

noncomputable section

/-- Substitution `X ↦ X²`. -/
abbrev e2 : ℤ⟦X⟧ →ₐ[ℤ] ℤ⟦X⟧ := PowerSeries.expand 2 two_ne_zero

/-! ## Series `∑ g j X^(e j)` -/

/-- `∑ⱼ g j X^(e j)`; meaningful when `j ≤ e j` for all `j`. -/
def ser (e : ℕ → ℕ) (g : ℕ → ℤ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => ∑ j ∈ Finset.range (n + 1), if n = e j then g j else 0

theorem hasSum_ser (e : ℕ → ℕ) (he : ∀ j, j ≤ e j) (g : ℕ → ℤ) :
    HasSum (fun j => monomial (e j) (g j)) (ser e g) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  simp only [coeff_monomial, ser, coeff_mk]
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  simp only [Finset.mem_range, not_lt] at hj
  have := he j
  rw [if_neg]
  omega

theorem ser_eq_of_hasSum {e : ℕ → ℕ} (he : ∀ j, j ≤ e j) {g : ℕ → ℤ} {S : ℤ⟦X⟧}
    (h : HasSum (fun j => monomial (e j) (g j)) S) : S = ser e g :=
  h.unique (hasSum_ser e he g)

theorem coeff_ser_apply {e : ℕ → ℕ} (he : ∀ j, j ≤ e j) (hi : Function.Injective e)
    (g : ℕ → ℤ) (j : ℕ) : coeff (e j) (ser e g) = g j := by
  simp only [ser, coeff_mk]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [if_neg]
    intro h
    exact hij (hi h).symm
  · intro hj
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (he j))) hj

theorem coeff_ser_of_ne {e : ℕ → ℕ} (g : ℕ → ℤ) {n : ℕ} (hn : ∀ j, n ≠ e j) :
    coeff n (ser e g) = 0 := by
  simp only [ser, coeff_mk]
  exact Finset.sum_eq_zero fun j _ => if_neg (hn j)

theorem ser_add (e : ℕ → ℕ) (he : ∀ j, j ≤ e j) (g h : ℕ → ℤ) :
    ser e g + ser e h = ser e (fun j => g j + h j) := by
  apply ser_eq_of_hasSum he
  convert (hasSum_ser e he g).add (hasSum_ser e he h) using 1
  funext j
  simp [map_add]

theorem C_mul_ser (e : ℕ → ℕ) (he : ∀ j, j ≤ e j) (c : ℤ) (g : ℕ → ℤ) :
    C c * ser e g = ser e (fun j => c * g j) := by
  apply ser_eq_of_hasSum he
  have h := (hasSum_ser e he g).mul_left (C c)
  have hf : (fun j => C c * monomial (e j) (g j)) = fun j => monomial (e j) (c * g j) := by
    funext j
    rw [← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add]
  rw [hf] at h
  exact h

theorem X_mul_ser (e : ℕ → ℕ) (he : ∀ j, j ≤ e j) (g : ℕ → ℤ) :
    X * ser e g = ser (fun j => e j + 1) g := by
  apply ser_eq_of_hasSum (fun j => (he j).trans (Nat.le_succ _))
  have h := (hasSum_ser e he g).mul_left X
  have hf : (fun j => X * monomial (e j) (g j)) = fun j => monomial (e j + 1) (g j) := by
    funext j
    rw [X_eq, monomial_mul_monomial, one_mul, add_comm]
  rw [hf] at h
  exact h

theorem expand_ser (p : ℕ) (hp : p ≠ 0) (e : ℕ → ℕ) (he : ∀ j, j ≤ e j) (g : ℕ → ℤ) :
    PowerSeries.expand p hp (ser e g) = ser (fun j => p * e j) g := by
  have he' : ∀ j, j ≤ p * e j := fun j =>
    (he j).trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hp))
  apply ser_eq_of_hasSum he'
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  have h := ((WithPiTopology.hasSum_iff_hasSum_coeff ℤ).1 (hasSum_ser e he g))
  rw [coeff_expand]
  split_ifs with hn
  · obtain ⟨m, rfl⟩ := hn
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp)]
    convert h m using 1
    funext j
    simp only [coeff_monomial]
    congr 1
    exact propext ⟨fun h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp) h,
      fun h => by rw [h]⟩
  · convert hasSum_zero using 1
    funext j
    simp only [coeff_monomial]
    rw [if_neg]
    rintro rfl
    exact hn ⟨_, rfl⟩

/-! ## Even and odd parts -/

/-- Even part: `ev S = ∑ coeff (2n) S · Xⁿ`. -/
def ev (S : ℤ⟦X⟧) : ℤ⟦X⟧ := PowerSeries.mk fun n => coeff (2 * n) S

/-- Odd part: `od S = ∑ coeff (2n+1) S · Xⁿ`. -/
def od (S : ℤ⟦X⟧) : ℤ⟦X⟧ := PowerSeries.mk fun n => coeff (2 * n + 1) S

@[simp] theorem coeff_ev (S : ℤ⟦X⟧) (n : ℕ) : coeff n (ev S) = coeff (2 * n) S := by
  simp [ev]

@[simp] theorem coeff_od (S : ℤ⟦X⟧) (n : ℕ) : coeff n (od S) = coeff (2 * n + 1) S := by
  simp [od]

theorem coeff_e2_two_mul (S : ℤ⟦X⟧) (n : ℕ) : coeff (2 * n) (e2 S) = coeff n S :=
  coeff_expand_mul 2 two_ne_zero S n

theorem coeff_e2_odd (S : ℤ⟦X⟧) (n : ℕ) : coeff (2 * n + 1) (e2 S) = 0 :=
  coeff_expand_of_not_dvd 2 two_ne_zero _ (by omega)

theorem coeff_X_mul_e2_two_mul (S : ℤ⟦X⟧) (n : ℕ) : coeff (2 * n) (X * e2 S) = 0 := by
  rcases n with _ | n
  · simp
  · rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, coeff_succ_X_mul, coeff_e2_odd]

theorem coeff_X_mul_e2_odd (S : ℤ⟦X⟧) (n : ℕ) : coeff (2 * n + 1) (X * e2 S) = coeff n S := by
  rw [coeff_succ_X_mul, coeff_e2_two_mul]

theorem decomp (S : ℤ⟦X⟧) : S = e2 (ev S) + X * e2 (od S) := by
  ext n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · simp [coeff_e2_two_mul, coeff_X_mul_e2_two_mul]
  · simp [coeff_e2_odd, coeff_X_mul_e2_odd]

theorem ev_decomp (E O : ℤ⟦X⟧) : ev (e2 E + X * e2 O) = E := by
  ext n
  simp [coeff_e2_two_mul, coeff_X_mul_e2_two_mul]

theorem od_decomp (E O : ℤ⟦X⟧) : od (e2 E + X * e2 O) = O := by
  ext n
  simp [coeff_e2_odd, coeff_X_mul_e2_odd]

theorem mul_decomp (S T : ℤ⟦X⟧) :
    S * T = e2 (ev S * ev T + X * (od S * od T)) + X * e2 (ev S * od T + od S * ev T) := by
  conv_lhs => rw [decomp S, decomp T]
  simp only [map_add, map_mul, e2, expand_X]
  ring

theorem ev_mul (S T : ℤ⟦X⟧) : ev (S * T) = ev S * ev T + X * (od S * od T) := by
  rw [mul_decomp, ev_decomp]

theorem od_mul (S T : ℤ⟦X⟧) : od (S * T) = ev S * od T + od S * ev T := by
  rw [mul_decomp, od_decomp]

@[simp] theorem ev_add (S T : ℤ⟦X⟧) : ev (S + T) = ev S + ev T := by ext; simp
@[simp] theorem od_add (S T : ℤ⟦X⟧) : od (S + T) = od S + od T := by ext; simp
@[simp] theorem ev_sub (S T : ℤ⟦X⟧) : ev (S - T) = ev S - ev T := by ext; simp
@[simp] theorem od_sub (S T : ℤ⟦X⟧) : od (S - T) = od S - od T := by ext; simp
@[simp] theorem ev_neg (S : ℤ⟦X⟧) : ev (-S) = -ev S := by ext; simp
@[simp] theorem od_neg (S : ℤ⟦X⟧) : od (-S) = -od S := by ext; simp

@[simp] theorem ev_e2 (S : ℤ⟦X⟧) : ev (e2 S) = S := by
  simpa using ev_decomp S 0
@[simp] theorem od_e2 (S : ℤ⟦X⟧) : od (e2 S) = 0 := by
  simpa using od_decomp S 0

@[simp] theorem ev_X_mul (S : ℤ⟦X⟧) : ev (X * S) = X * od S := by
  rw [ev_mul]
  have h1 : ev (X : ℤ⟦X⟧) = 0 := by ext n; simp [coeff_X]
  have h2 : od (X : ℤ⟦X⟧) = 1 := by
    ext n; simp [coeff_X, coeff_one]
  simp [h1, h2]
@[simp] theorem od_X_mul (S : ℤ⟦X⟧) : od (X * S) = ev S := by
  rw [od_mul]
  have h1 : ev (X : ℤ⟦X⟧) = 0 := by ext n; simp [coeff_X]
  have h2 : od (X : ℤ⟦X⟧) = 1 := by
    ext n; simp [coeff_X, coeff_one]
  simp [h1, h2]

@[simp] theorem ev_C_mul (c : ℤ) (S : ℤ⟦X⟧) : ev (C c * S) = C c * ev S := by
  ext; simp only [coeff_ev, coeff_C_mul]
@[simp] theorem od_C_mul (c : ℤ) (S : ℤ⟦X⟧) : od (C c * S) = C c * od S := by
  ext; simp only [coeff_od, coeff_C_mul]

@[simp] theorem ev_one : ev (1 : ℤ⟦X⟧) = 1 := by
  simpa using ev_e2 1
@[simp] theorem od_one : od (1 : ℤ⟦X⟧) = 0 := by
  simpa using od_e2 1

/-- Multiplication by a series in `X²`. -/
theorem od_e2_mul (E S : ℤ⟦X⟧) : od (e2 E * S) = E * od S := by
  rw [od_mul]; simp
theorem ev_e2_mul (E S : ℤ⟦X⟧) : ev (e2 E * S) = E * ev S := by
  rw [ev_mul]; simp

/-! ## Divisibility of all coefficients -/

/-- Every coefficient of `S` is divisible by `m`. -/
def DivBy (m : ℤ) (S : ℤ⟦X⟧) : Prop := ∀ n, m ∣ coeff n S

namespace DivBy

theorem zero (m : ℤ) : DivBy m 0 := fun n => by simp

theorem add {m : ℤ} {S T : ℤ⟦X⟧} (hS : DivBy m S) (hT : DivBy m T) : DivBy m (S + T) :=
  fun n => by rw [map_add]; exact dvd_add (hS n) (hT n)

theorem sub {m : ℤ} {S T : ℤ⟦X⟧} (hS : DivBy m S) (hT : DivBy m T) : DivBy m (S - T) :=
  fun n => by rw [map_sub]; exact dvd_sub (hS n) (hT n)

theorem neg {m : ℤ} {S : ℤ⟦X⟧} (hS : DivBy m S) : DivBy m (-S) :=
  fun n => by rw [map_neg]; exact (hS n).neg_right

theorem mul_left {m : ℤ} {S : ℤ⟦X⟧} (T : ℤ⟦X⟧) (hS : DivBy m S) : DivBy m (T * S) := by
  intro n
  rw [coeff_mul]
  exact Finset.dvd_sum fun p _ => (hS p.2).mul_left _

theorem mul_right {m : ℤ} {S : ℤ⟦X⟧} (T : ℤ⟦X⟧) (hS : DivBy m S) : DivBy m (S * T) := by
  rw [mul_comm]; exact hS.mul_left T

theorem C_mul_self (m : ℤ) (T : ℤ⟦X⟧) : DivBy m (C m * T) := fun n => by
  rw [coeff_C_mul]; exact dvd_mul_right _ _

theorem C_mul {m : ℤ} {S : ℤ⟦X⟧} (c : ℤ) (hS : DivBy m S) : DivBy (c * m) (C c * S) :=
  fun n => by rw [coeff_C_mul]; exact mul_dvd_mul_left c (hS n)

theorem of_dvd {a b : ℤ} {S : ℤ⟦X⟧} (hab : a ∣ b) (hS : DivBy b S) : DivBy a S :=
  fun n => hab.trans (hS n)

theorem ev' {m : ℤ} {S : ℤ⟦X⟧} (hS : DivBy m S) : DivBy m (ev S) := fun n => by
  rw [coeff_ev]; exact hS _

theorem od' {m : ℤ} {S : ℤ⟦X⟧} (hS : DivBy m S) : DivBy m (od S) := fun n => by
  rw [coeff_od]; exact hS _

theorem e2' {m : ℤ} {S : ℤ⟦X⟧} (hS : DivBy m S) : DivBy m (e2 S) := fun n => by
  rw [coeff_expand]; split_ifs
  · exact hS _
  · exact dvd_zero _

/-- Cancel a factor with constant coefficient `1`. -/
theorem of_mul_unit {m : ℤ} {U S : ℤ⟦X⟧} (hU : constantCoeff U = 1) (h : DivBy m (U * S)) :
    DivBy m S := by
  have : S = invOfUnit U 1 * (U * S) := by
    rw [← mul_assoc, invOfUnit_mul U 1 (by simpa using hU), one_mul]
  rw [this]
  exact h.mul_left _

theorem exists_eq {m : ℤ} {S : ℤ⟦X⟧} (hS : DivBy m S) : ∃ T, S = C m * T := by
  refine ⟨PowerSeries.mk fun n => coeff n S / m, ?_⟩
  ext n
  rw [coeff_C_mul, coeff_mk, Int.mul_ediv_cancel' (hS n)]

end DivBy

theorem C_mul_cancel {m : ℤ} (hm : m ≠ 0) {S T : ℤ⟦X⟧} (h : C m * S = C m * T) : S = T := by
  refine mul_left_cancel₀ ?_ h
  intro h0
  apply hm
  simpa using congrArg (coeff 0) h0

/-! ## Frobenius modulo 2 -/

theorem zmod2_sq (x : ZMod 2) : x * x = x := by fin_cases x <;> rfl

theorem frob (S : ℤ⟦X⟧) : DivBy 2 (S ^ 2 - e2 S) := by
  intro n
  rw [show (2:ℤ) = ((2:ℕ):ℤ) by rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd, map_sub, pow_two,
    coeff_mul, coeff_expand, Int.cast_sub, sub_eq_zero, Int.cast_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  set s : ℕ → ZMod 2 := fun i => ((coeff i S : ℤ) : ZMod 2) with hs
  have key : ∑ i ∈ Finset.range (n + 1),
      (s i * s (n - i) - if 2 * i = n then s i else 0) = 0 := by
    refine Finset.sum_involution (fun i _ => n - i) ?_ ?_ ?_ ?_
    · intro i hi
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases h2 : 2 * i = n
      · have : n - i = i := by omega
        simp only [this, if_pos h2, zmod2_sq, sub_self, add_zero]
      · rw [if_neg h2, if_neg (by omega), sub_zero, sub_zero, Nat.sub_sub_self hi', mul_comm,
          CharTwo.add_self_eq_zero]
    · intro i hi hne heq
      apply hne
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h2 : 2 * i = n := by omega
      have : n - i = i := by omega
      rw [this, if_pos h2, zmod2_sq, sub_self]
    · intro i _
      simp only [Finset.mem_range]
      omega
    · intro i hi
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      omega
  rw [Finset.sum_sub_distrib, sub_eq_zero] at key
  have hfin : ∑ x ∈ Finset.range (n + 1), s x * s (n - x) =
      (((if 2 ∣ n then coeff (n / 2) S else 0 : ℤ)) : ZMod 2) := by
    rw [key, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    split_ifs with h
    · obtain ⟨m, rfl⟩ := h
      rw [Finset.sum_eq_single m]
      · rw [Nat.mul_div_cancel_left _ two_pos]
      · intro b hb hbm
        simp only [Finset.mem_filter] at hb
        omega
      · intro hm
        exfalso
        simp only [Finset.mem_filter, Finset.mem_range] at hm
        exact hm ⟨by omega, trivial⟩
    · rw [Finset.sum_eq_zero]
      · simp
      intro i hi
      simp only [Finset.mem_filter] at hi
      exact absurd ⟨i, hi.2.symm⟩ h
  simpa [s, Nat.succ_eq_add_one] using hfin

end

end Solution
