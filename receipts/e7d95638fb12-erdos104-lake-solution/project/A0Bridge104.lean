import A0Normalize104
import ActualPlaces104

namespace Erdos104.A0
open Finset Erdos104C4 CapScaleVal101 CapVal101 WithZero
variable {F ι : Type} [Field F] {U : ι → Valuation F ℤᵐ⁰} {Z : Finset ι}
noncomputable section

open Erdos104.Poincare
variable {α β : Type} [DecidableEq α] {K : Finset β} {W : Finset α} {support : β → Finset α}
  {P : α → F × F} {C : β → F × F} {γ : ℝ} {m : ι → ℤ}

open Erdos104Valuation

theorem hh_nat (D : Principal U) (x : F) :
    hh D x = (sizeH D.divisors x:ℝ) := by
  classical
  change hh D x = (((D.domain x).toList.map (fun p => debt (place (U p)) x)).sum : ℕ)
  rw [←List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset,Nat.cast_sum]
  apply sum_congr rfl
  intro p _
  by_cases a : x=0
  · subst x
    simp [localPole,ν,debt]
  · simp only [localPole,ν,debt,if_neg a,pole]
    rw [←Int.cast_natCast,Int.ofNat_toNat,Int.cast_max,Int.cast_neg,Int.cast_zero]

def chord (p q : F × F) := (p.1-q.1)*(p.2-q.2)

theorem chord_same {a : F} (na : a≠0) (o p q : F × F) :
    chord (placeAt a o p) (placeAt a o q) = chord p q := by
  simp only [chord,placeAt,turn,Prod.fst_sub,Prod.snd_sub,sub_sub_sub_cancel_right]
  rw [←sub_div,←sub_mul]
  field_simp

theorem chord_bound (h : Height F) (p q : F × F) :
    h.h (chord p q) ≤ mass h p + mass h q := by
  unfold chord mass
  linarith only [h.mul (p.1-q.1) (p.2-q.2),h.sub p.1 q.1,h.sub p.2 q.2]

variable [Algebra ℂ F] [Algebra RF F] [IsScalarTower ℂ RF F] [FiniteDimensional RF F]

theorem hh_nonconstant {x : F} (non : ¬∃ c : ℂ, algebraMap ℂ F c=x) :
    1 ≤ hh (functionPrincipal F) x := by
  rw [hh_nat]
  exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (mt (constant_iff F x).mp non) :
    1 ≤ sizeH (ffDiv F) x)

theorem scale_pos (A : Physical K support W P C) (D : Design K support W γ)
    {Z : Finset _} (cov : Covers (functionPlaces F) Z P C K support)
    (m : _ → ℤ) {x y : α} (hx : x ∈ W) (hy : y ∈ W)
    (non : ¬∃ c : ℂ, algebraMap ℂ F c=chord (P x) (P y)) :
    let S := scale (functionPlaces F) Z m P C K support
    0 < S ∧ 1 ≤ 2 * (factor γ * S) := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  intro S
  obtain ⟨e,_,u,_,v,_,na,_,_,b,_⟩ := normalize A D (functionPrincipal F) cov m
  have c := hh_nonconstant non
  rw [←chord_same na (P v)] at c
  have d := c.trans (chord_bound (budget (functionPrincipal F)) _ _)
  have z : 1 ≤ 2 * (factor γ * S) := by
    rw [two_mul];exact d.trans (add_le_add (b x hx) (b y hy))
  refine ⟨?_,z⟩
  have g := D.pos
  have p : 0 < factor γ := by unfold factor;positivity
  exact pos_of_mul_pos_right (by linarith : 0 < factor γ * S) p.le

end

end Erdos104.A0
