import DecayModelBounds
import DecayTriangleModels
import DecayEquivalence

namespace DecayClassification
open PaletteGraph

/-- A single triangle-free r-palette factor, powered on the same labels, pays
for two further palette doublings. The exponent does not depend on r. -/
theorem powered_order (D r : ℕ) (hr : 32 ≤ r) :
    weight (D+1) (4*r) ≤ (r^(r/16))^(256*(D+1)+1) := by
  have base : 4*r ≤ r^2 := by nlinarith [Nat.mul_le_mul_right r (show 4 ≤ r by omega)]
  have div : r ≤ 32*(r/16) := by omega
  calc
    (4*r)^((D+1)*(4*r)) ≤ (r^2)^((D+1)*(4*r)) := Nat.pow_le_pow_left base _
    _ = r^(2*((D+1)*(4*r))) := (pow_mul ..).symm
    _ ≤ r^((r/16)*(256*(D+1)+1)) := Nat.pow_le_pow_right (by omega)
      (by nlinarith [Nat.mul_le_mul_left (8*(D+1)) div])
    _ = _ := pow_mul ..

def ModelStage (A D K r : ℕ) : Prop :=
  ∃ n, ∃ G : PaletteGraph n r K, G.Fits A D ∧ Enough D r n

/-- Stages need only be constructed at doublings. Every intermediate cutoff
lies below the next doubling and has enough vertices for integer rounding. -/
theorem stage_at_cutoff (P : ℕ → Prop) (R : ℕ) (hr : 0 < R) (initial : P R)
    (advance : ∀ r ≥ R, P r → P (r+r)) :
    ∀ x ≥ R, ∃ r, R ≤ r ∧ r ≤ x ∧ x < 2*r ∧ P r := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    by_cases small : x < 2*R
    · exact ⟨R,le_rfl,hx,small,initial⟩
    · obtain ⟨r,hrR,lower,upper,step⟩ := ih (x/2) (by omega) (by omega)
      exact ⟨r+r,by omega,by omega,by omega,advance r hrR step⟩

theorem regular_models : RegularModels := by
  intro D hD
  obtain ⟨R,R32,bases⟩ := eventually_triangle_models
  let t := 256*(D+1)
  let K := 2^(t+1)
  let A := weight D R
  have Apos : 0 < A := pow_pos (by omega : 0 < R) _
  have Kpos : 1 ≤ K := pow_pos (by decide : 0 < 2) _
  have build (r : ℕ) (hr : R ≤ r) : ∃ m, ∃ G : PaletteGraph m r K, weight (D+1) (4*r) ≤ m := by
    obtain ⟨B⟩ := bases r hr
    exact ⟨_, B.power t, powered_order D r (by omega)⟩
  have initial : ModelStage A D K R := by
    obtain ⟨m,G,price⟩ := build R le_rfl
    exact ⟨m,G,initial_fits G D,(weight_mono (D+1) (show 2*R ≤ 4*R by omega)).trans price⟩
  have advance (r : ℕ) (hr : R ≤ r) (s : ModelStage A D K r) : ModelStage A D K (r+r) := by
    obtain ⟨n,G,hfit,hroom⟩ := s
    obtain ⟨m,H,hm⟩ := build r hr
    have fits := apart_fits G H hfit Apos (enough_appending (by omega : 1 ≤ r) hroom)
    have npos : 1 ≤ n := (size_at_cutoff (by omega : 1 ≤ r) (by omega : 0+1 ≤ 2*r) hroom).2
    have order : Enough D (r+r) (n*m) := by
      change weight (D+1) (2*(r+r)) ≤ n*m
      rw [show 2*(r+r)=4*r by omega]
      exact hm.trans (by simpa using Nat.mul_le_mul_right m npos)
    have packed : ∃ F : PaletteGraph (n*m) (r+r) (max K K), F.Fits A D := ⟨G.apart H,fits⟩
    rw [max_self] at packed
    obtain ⟨F,hF⟩ := packed
    exact ⟨n*m,F,hF,order⟩
  refine ⟨(A:ℝ),by exact_mod_cast Apos,K+1,by omega,?_⟩
  intro L
  refine ⟨max R L,?_⟩
  intro J hJ
  obtain ⟨r,hr,lower,upper,n,G,fit,room⟩ :=
    stage_at_cutoff (ModelStage A D K) R (by omega) initial advance (J+1) (by omega)
  have size := size_at_cutoff (by omega : 1 ≤ r) upper.le room
  refine ⟨n,by omega,G.labels,?_,bounded_of_fits G fit,round_at_cutoff Apos size.1,G.no_clique Kpos⟩
  intro e _
  have : G.labels e < r := (G.color ..).isLt
  omega

/-- The full Decay-Ramsey classification, with the finite graph construction,
tail transfer, scaling and both implications all included. -/
theorem decay_ramsey_classification : Classification :=
  classification_of_regular_models regular_models

/-- Expanded statement of the classification at any admissible color profile. -/
theorem decay_ramsey_iff_tail_test (a : ℕ → ℝ) (ha : Admissible a) :
    DecayRamsey a ↔ TailTest a := decay_ramsey_classification a ha

#print axioms eventually_triangle_models
#print axioms regular_models
#print axioms decay_ramsey_iff_tail_test

end DecayClassification
