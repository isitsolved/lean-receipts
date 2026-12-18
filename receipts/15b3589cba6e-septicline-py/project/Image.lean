import Std
namespace Septic.Image
set_option autoImplicit false
set_option maxHeartbeats 8000000
variable {R : Type} [Lean.Grind.CommRing R]
theorem factors (x : R) (h : (2:R)=0) :
    (x+1)*(x^3+x^2+1)=x^4+x^2+x+1 ∧
    (x+1)*(x^3+x+1)=x^4+x^3+x^2+1 ∧
    (x+1)*(x^3+1)=x^4+x^3+x+1 ∧
    (x^3+x^2+1)*(x^3+x+1)*(x+1)=x^7-1 := by
  have hh : ∀ a : R, a+a=0 := by
    intro a
    have H : a+a=2*a := by grind
    rw [H,h];grind
  have h₀ := hh 1
  have h₁ := hh x
  have h₂ := hh (x^2)
  have h₃ := hh (x^3)
  have h₄ := hh (x^4)
  have h₅ := hh (x^5)
  have h₆ := hh (x^6)
  grind

theorem irreducible_test : ∀ x : Fin 2, x^3+x+1 ≠ 0 ∧ x^3+x^2+1 ≠ 0 :=
  by decide +kernel

theorem sylow (n h : Nat) (hd : h ∣ 168) (h3 : 3 ∣ h) (h7 : 7 ∣ h)
    (hn : n ∣ h / 7) (hc : n % 7 = 1) : n=1 ∨ h=168 := by
  have hp : h ≤ 168 := Nat.le_of_dvd (by decide) hd
  have np : n ≤ 24 := by
    have hp' : h / 7 > 0 := by
      have hnz : h ≠ 0 := by intro hz; rw [hz] at hd; exact (by decide : ¬(0:Nat) ∣ 168) hd
      omega
    exact Nat.le_trans (Nat.le_of_dvd hp' hn) (by omega)
  have test : ∀ a ∈ List.range 169, ∀ b ∈ List.range 25, a ∣ 168 → 3 ∣ a →
      7 ∣ a → b ∣ a / 7 → b % 7 = 1 → b=1 ∨ a=168 := by decide +kernel
  exact test h (List.mem_range.mpr (by omega)) n (List.mem_range.mpr (by omega)) hd h3 h7 hn hc

theorem conductor : 13 % 7 = 6 ∧ 6^2 % 7 = 1 ∧ ¬(3:Nat) ∣ 7 := by decide
#print axioms factors
#print axioms irreducible_test
#print axioms sylow
#print axioms conductor
end Septic.Image
