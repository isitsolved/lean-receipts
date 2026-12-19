import LinSinghal.Main
import LinSinghal.Model34
import LinSinghal.Model33
import LinSinghal.Model42
import LinSinghal.Model52
/-!
# The main theorems applied to the monomial models

The corrected hypothesis packages are satisfiable by monomial models (`facts34`, `facts33`,
`facts42`, `facts52` and `vfacts52`), so the main theorems apply to genuine instances.  In
particular the extremal quartic Hilbert function of `J = (x⁴, y⁴, z⁴, yz³)`, of length 52, meets
the bound for four quartics with equality.  Nothing here is used to prove the main theorems.
-/
namespace LS

/-- `H'_2(4,3) = 52`: the Lin–Singhal value for four quartic surfaces in `ℙ³`. -/
theorem HLS_3_4_4 : HLS 3 4 4 = 52 := by decide +kernel

theorem total_extremal34 : total [1,3,6,10,11,10,7,3,1] = 52 := by decide

/-- The main quartic theorem applied to the model's extremal instance (`a₀ + ⋯ + a₄ = 31 = 35 - 4`).
With `total_extremal34` and `HLS_3_4_4` the bound is attained. -/
theorem main34_extremal : total [1,3,6,10,11,10,7,3,1] ≤ HLS 3 4 4 :=
  main34 facts34 extremal34 (by decide) (by decide +kernel) (by decide +kernel)

/-- Consequences for the models (not inputs to them): every monomial Hilbert function obeys the
Artinian bound. -/
theorem model34_bound : ∀ {a}, P34 3 a → boundB 3 4 a = true := bound34 facts34
theorem model33_bound : ∀ {a}, P33 3 a → boundB 3 3 a = true := bound33 facts33
theorem model42_bound : ∀ {a}, P42 4 a → boundB 4 2 a = true := bound42 facts42
theorem model52_bound : ∀ {a}, P52 5 a → boundB 5 2 a = true := bound52 facts52 vfacts52

/-- **Non-vacuity of the four corrected packages**, each with the Hilbert function of the complete
intersection `(x₁^d,…,x_m^d)` (all `m` variables effective) and, for quartics, the extremal one. -/
theorem satisfiable :
    (∃ P : Nat → List Nat → Prop, Facts 4 P ∧ P 3 [1,3,6,10,11,10,7,3,1] ∧ P 3 [1,3,6,10,12,12,10,6,3,1]) ∧
    (∃ P : Nat → List Nat → Prop, Facts 3 P ∧ P 3 [1,3,6,7,6,3,1]) ∧
    (∃ P : Nat → List Nat → Prop, Facts 2 P ∧ P 4 [1,4,6,4,1]) ∧
    (∃ P : Nat → List Nat → Prop, Facts 2 P ∧ VFacts P ∧ P 5 [1,5,10,10,5,1]) :=
  ⟨⟨P34, facts34, extremal34, List.contains_iff_mem.mp (by decide +kernel)⟩,
   ⟨P33, facts33, List.contains_iff_mem.mp (by decide +kernel)⟩,
   ⟨P42, facts42, List.contains_iff_mem.mp (by decide +kernel)⟩,
   ⟨P52, facts52, vfacts52, List.contains_iff_mem.mp (by decide +kernel)⟩⟩

end LS
