import Solution.Series

/-!
# Theta-type series

* `psi = ∑_{j≥0} X^{T_j}`, `T_j = j(j+1)/2` (Ramanujan's `ψ(q)`);
* `jac = ∑_{j≥0} (-1)^j (2j+1) X^{T_j}` (right side of Jacobi's identity for `(q;q)³`);
* `aser = ∑_{j≥0} c_j X^{T_j}`, `c_j = j+1` (j even), `-j` (j odd);
* `hser = ∑_{j≥0} h_j X^{T_j}`, `h_j = j/2+1` (j even), `-(j/2)` (j odd);
* `V = ∑_{k≥1} X^{k²}`, `VM = ∑_{k≥1} (-1)^k X^{k²}`, so `φ(q) = 1 + 2V`, `φ(-q) = 1 + 2VM`.
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace Solution

noncomputable section

/-- Triangular numbers. -/
def tri (j : ℕ) : ℕ := j * (j + 1) / 2

theorem two_mul_tri (j : ℕ) : 2 * tri j = j * (j + 1) := by
  unfold tri
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self j).two_dvd

theorem tri_succ (j : ℕ) : tri (j + 1) = tri j + (j + 1) := by
  have h1 := two_mul_tri j
  have h2 := two_mul_tri (j + 1)
  nlinarith

theorem le_tri (j : ℕ) : j ≤ tri j := by
  have := two_mul_tri j
  nlinarith

theorem tri_strictMono : StrictMono tri :=
  strictMono_nat_of_lt_succ fun j => by rw [tri_succ]; omega

theorem tri_injective : Function.Injective tri := tri_strictMono.injective

/-- Exponents of the positive squares: `(k+1)²`. -/
def sqe (k : ℕ) : ℕ := (k + 1) ^ 2

theorem le_sqe (k : ℕ) : k ≤ sqe k := by unfold sqe; nlinarith

def psi : ℤ⟦X⟧ := ser tri fun _ => 1
def jac : ℤ⟦X⟧ := ser tri fun j => (-1) ^ j * (2 * (j : ℤ) + 1)
def cA (j : ℕ) : ℤ := if j % 2 = 0 then (j : ℤ) + 1 else -(j : ℤ)
def aser : ℤ⟦X⟧ := ser tri cA
def cH (j : ℕ) : ℤ := if j % 2 = 0 then ((j / 2 : ℕ) : ℤ) + 1 else -((j / 2 : ℕ) : ℤ)
def hser : ℤ⟦X⟧ := ser tri cH
def V : ℤ⟦X⟧ := ser sqe fun _ => 1
def VM : ℤ⟦X⟧ := ser sqe fun k => (-1) ^ (k + 1)
/-- `φ(q) = ∑_{n∈ℤ} q^{n²}`. -/
def phi : ℤ⟦X⟧ := 1 + 2 * V
/-- `φ(-q) = ∑_{n∈ℤ} (-1)^n q^{n²}`. -/
def phiM : ℤ⟦X⟧ := 1 + 2 * VM

theorem neg_one_pow_of_mod_two_eq_zero {j : ℕ} (h : j % 2 = 0) : (-1 : ℤ) ^ j = 1 :=
  Even.neg_one_pow (Nat.even_iff.mpr h)
theorem neg_one_pow_of_mod_two_eq_one {j : ℕ} (h : j % 2 = 1) : (-1 : ℤ) ^ j = -1 :=
  Odd.neg_one_pow (Nat.odd_iff.mpr h)

/-- `2A = ψ + J`. -/
theorem two_aser : 2 * aser = psi + jac := by
  rw [psi, jac, aser, ser_add tri le_tri, ← map_ofNat C 2, C_mul_ser tri le_tri]
  congr 1
  funext j
  unfold cA
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · rw [if_pos h, neg_one_pow_of_mod_two_eq_zero h]; push_cast; ring
  · rw [if_neg (by omega), neg_one_pow_of_mod_two_eq_one h]; push_cast; ring

/-- `4H = J + 3ψ`. -/
theorem four_hser : 4 * hser = jac + 3 * psi := by
  rw [psi, jac, hser, ← map_ofNat C 3, C_mul_ser tri le_tri, ser_add tri le_tri,
    ← map_ofNat C 4, C_mul_ser tri le_tri]
  congr 1
  funext j
  unfold cH
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · rw [if_pos h, neg_one_pow_of_mod_two_eq_zero h]
    have : (j : ℤ) = 2 * ((j / 2 : ℕ) : ℤ) := by omega
    rw [this]; push_cast; ring
  · rw [if_neg (by omega), neg_one_pow_of_mod_two_eq_one h]
    have : (j : ℤ) = 2 * ((j / 2 : ℕ) : ℤ) + 1 := by omega
    rw [this]; push_cast; ring

/-- `h_j` is even whenever `T_j` is odd. -/
theorem cH_even_of_tri_odd (j : ℕ) (h : tri j % 2 = 1) : 2 ∣ cH j := by
  have h2 := two_mul_tri j
  have hm : j * (j + 1) % 4 = 2 := by omega
  have hr : j % 4 = 1 ∨ j % 4 = 2 := by
    have : j * (j + 1) % 4 = (j % 4) * ((j % 4 + 1) % 4) % 4 := by
      rw [Nat.mul_mod, Nat.add_mod]
    have hj : j % 4 < 4 := Nat.mod_lt _ (by norm_num)
    interval_cases hjj : j % 4 <;> simp_all
  unfold cH
  rcases hr with hr | hr
  · rw [if_neg (by omega)]
    exact ⟨-((j / 4 : ℕ) : ℤ), by omega⟩
  · rw [if_pos (by omega)]
    exact ⟨((j / 4 : ℕ) : ℤ) + 1, by omega⟩

/-- The odd part of `H` has even coefficients. -/
theorem divBy_od_hser : DivBy 2 (od hser) := by
  intro n
  rw [coeff_od, hser]
  by_cases hex : ∃ j, 2 * n + 1 = tri j
  · obtain ⟨j, hj⟩ := hex
    rw [hj, coeff_ser_apply le_tri tri_injective]
    exact cH_even_of_tri_odd j (by omega)
  · push_neg at hex
    rw [coeff_ser_of_ne _ hex]
    exact dvd_zero _

/-! ## Dissection of a series over the positive squares -/

theorem sq_odd (m : ℕ) : (2 * m + 1) ^ 2 = 2 * (2 * (2 * tri m)) + 1 := by
  rw [two_mul_tri]; ring

theorem ser_sqe (g : ℕ → ℤ) :
    ser sqe g = e2 (e2 (ser sqe fun m => g (2 * m + 1))) +
      X * e2 (e2 (e2 (ser tri fun m => g (2 * m)))) := by
  have hev : ∀ m, m ≤ 2 * (2 * (2 * tri m)) + 1 := fun m => by have := le_tri m; omega
  have hod : ∀ m, m ≤ 2 * (2 * sqe m) := fun m => by have := le_sqe m; omega
  have h1 : X * e2 (e2 (e2 (ser tri fun m => g (2 * m)))) =
      ser (fun m => 2 * (2 * (2 * tri m)) + 1) fun m => g (2 * m) := by
    rw [expand_ser _ _ _ le_tri, expand_ser _ _ _ (fun m => by have := le_tri m; omega),
      expand_ser _ _ _ (fun m => by have := le_tri m; omega), X_mul_ser _ (fun m => by
        have := le_tri m; omega)]
  have h2 : e2 (e2 (ser sqe fun m => g (2 * m + 1))) =
      ser (fun m => 2 * (2 * sqe m)) fun m => g (2 * m + 1) := by
    rw [expand_ser _ _ _ le_sqe, expand_ser _ _ _ (fun m => by have := le_sqe m; omega)]
  rw [h1, h2, add_comm]
  symm
  apply ser_eq_of_hasSum le_sqe
  refine HasSum.even_add_odd ?_ ?_
  · have := hasSum_ser _ hev fun m => g (2 * m)
    convert this using 2 with m
    simp only [sqe]
    rw [sq_odd]
  · have := hasSum_ser _ hod fun m => g (2 * m + 1)
    convert this using 2 with m
    simp only [sqe]
    ring_nf

theorem V_dissect : V = e2 (e2 V) + X * e2 (e2 (e2 psi)) := by
  show ser sqe (fun _ => 1) = _
  rw [ser_sqe]; rfl

theorem VM_dissect : VM = e2 (e2 V) - X * e2 (e2 (e2 psi)) := by
  have h1 : (fun m : ℕ => (-1 : ℤ) ^ (2 * m + 1 + 1)) = fun _ => 1 := by
    funext m; rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul]; norm_num
  have h2 : (ser tri fun m => (-1 : ℤ) ^ (2 * m + 1)) = C (-1) * psi := by
    rw [psi, C_mul_ser tri le_tri]
    congr 1
    funext m
    rw [pow_succ, pow_mul]; norm_num
  show ser sqe (fun k => (-1) ^ (k + 1)) = _
  rw [ser_sqe, h1, h2]
  simp only [map_mul, map_neg, map_one, e2, expand_C]
  change e2 (e2 V) + _ = _
  simp only [e2, expand_C, map_neg, map_one]
  ring

end

end Solution
