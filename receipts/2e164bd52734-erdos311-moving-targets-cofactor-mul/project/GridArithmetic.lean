import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Int.GCD

namespace ReciprocalGrid
open Finset

def cofactor (S : Finset ℕ) (p : ℕ) : ℕ := ∏ q ∈ S.erase p, q
def modulus (S : Finset ℕ) : ℕ := ∏ q ∈ S, q

theorem cofactor_mul {S : Finset ℕ} {p : ℕ} (h : p ∈ S) :
    cofactor S p * p = modulus S := S.prod_erase_mul id h

theorem cofactor_coprime {S : Finset ℕ} {p : ℕ} (h : p ∈ S)
    (hs : ∀ q ∈ S, Nat.Prime q) : (cofactor S p).Coprime p := by
  apply Nat.Coprime.symm
  rw [cofactor, Nat.coprime_prod_right_iff]
  intro q hq
  obtain ⟨hne, hh⟩ := Finset.mem_erase.mp hq
  exact (Nat.coprime_primes (hs p h) (hs q hh)).mpr (Ne.symm hne)

/-- A full residue system fits inside the usable middle half of the old grid. -/
theorem choose_digit {D p w : ℕ} (hp : 0 < p) (hwide : 4*p ≤ D)
    (hw : w.Coprime p) (a : ℕ) :
    ∃ b : ℕ, D ≤ 2*b ∧ 4*b ≤ 3*D ∧ w*b ≡ a [MOD p] := by
  obtain ⟨m, hm, he⟩ := Nat.exists_mul_mod_eq_of_coprime a hw hp.ne'
  let t := D/2 - m
  let b := m + p * (t/p) + p
  have ht : t + m = D/2 := Nat.sub_add_cancel (by omega)
  have hdiv := Nat.mod_add_div t p
  have hrem := Nat.mod_lt t hp
  have hb : b ≡ m [MOD p] := by simp [Nat.ModEq, b, Nat.add_mod]
  refine ⟨b, ?_, ?_, (hb.mul_left w).trans he⟩ <;> dsimp [b] <;> omega

theorem digit_congruence {S : Finset ℕ} {a : ℕ} (b : ℕ → ℕ)
    (hs : ∀ p ∈ S, (cofactor S p)*b p ≡ a [MOD p]) :
    ∀ p ∈ S, (∑ q ∈ S, cofactor S q*b q) ≡ a [MOD p] := by
  intro p hp
  apply Nat.ModEq.trans _ (hs p hp)
  apply Nat.sum_modEq_single (fun h => False.elim (h hp))
  intro q hq hne
  apply Nat.modEq_zero_iff_dvd.mpr
  apply dvd_mul_of_dvd_left _ (b q)
  exact Finset.dvd_prod_of_mem id (Finset.mem_erase.mpr ⟨Ne.symm hne,hp⟩)

theorem residual_divides {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) {a v : ℕ}
    (hva : v ≤ a) (hv : ∀ p ∈ S, v ≡ a [MOD p]) : modulus S ∣ a-v := by
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq hne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hne)
  · intro p hp
    exact (Nat.modEq_iff_dvd' hva).mp (hv p hp)

/-- Exact, nonnegative CRT lifting from the old middle digits, including the residual range. -/
theorem bounded_grid_digits {S : Finset ℕ} {D m a : ℕ}
    (hs : ∀ p ∈ S, Nat.Prime p) (hw : ∀ p ∈ S, 4*p ≤ D) (hm : 2*m ≤ D)
    (hlo : m*modulus S + ∑ p ∈ S, cofactor S p * D ≤ a)
    (hhi : a ≤ D*modulus S) :
    ∃ b₀ : ℕ, ∃ b : ℕ → ℕ, m ≤ b₀ ∧ b₀ ≤ D ∧ (∀ p ∈ S, m ≤ b p ∧ b p ≤ D) ∧
      b₀*modulus S + ∑ p ∈ S, cofactor S p * b p = a := by
  classical
  have hex : ∀ p, ∃ n : ℕ, p ∈ S → D ≤ 2*n ∧ 4*n ≤ 3*D ∧ cofactor S p*n ≡ a [MOD p] := by
    intro p
    by_cases h : p ∈ S
    · obtain ⟨n, hn⟩ := choose_digit (hs p h).pos (hw p h) (cofactor_coprime h hs) a
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun hp => False.elim (h hp)⟩
  choose b hb using hex
  have hbounds : ∀ p ∈ S, m ≤ b p ∧ b p ≤ D := by
    intro p hp
    obtain ⟨h₁,h₂,_⟩ := hb p hp
    constructor <;> omega
  let v := ∑ p ∈ S, cofactor S p * b p
  have hv : v ≤ ∑ p ∈ S, cofactor S p * D :=
    Finset.sum_le_sum fun p hp => Nat.mul_le_mul_left _ (hbounds p hp).2
  have hl : m*modulus S + v ≤ a := by omega
  obtain ⟨r, hr⟩ := residual_divides hs (show v ≤ a by omega)
    (digit_congruence b fun p hp => (hb p hp).2.2)
  have he : r*modulus S + v = a := by rw [Nat.mul_comm r, ← hr]; omega
  have hpos : 0 < modulus S := Finset.prod_pos fun p hp => (hs p hp).pos
  refine ⟨r,b, ?_, ?_, hbounds, he⟩
  · exact Nat.le_of_mul_le_mul_right (show m*modulus S ≤ r*modulus S by omega) hpos
  · exact Nat.le_of_mul_le_mul_right (show r*modulus S ≤ D*modulus S by omega) hpos

end ReciprocalGrid
