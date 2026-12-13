import CapFFResidue101
import CapComplexCycles101
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace CapScaleVal101
open CapVal101 WithZero CapProjectionIX101 CapWindowIX101
noncomputable section
open Classical
abbrev RF := RatFunc ℂ
abbrev AC := AlgebraicClosure RF
variable (K : Type) [Field K] [Algebra ℂ K]
    [Algebra RF K] [IsScalarTower ℂ RF K] [FiniteDimensional RF K]
def ffDiv : Divisors (fun p => place (tower (rational ℂ) AC K p)) :=
  (tower_principal (rational ℂ) AC K (rational_principal ℂ)).divisors

theorem constant_zero (c : ℂ) : sizeH (ffDiv K) (algebraMap ℂ K c) = 0 := by
  by_cases h : c = 0
  · rw [h,map_zero,sizeH_zero]
  have hn := (map_ne_zero_iff _ (algebraMap ℂ K).injective).mpr h
  apply CapAD101.mass_zero
  intro p _
  rw [debt,if_neg hn,pole,ord_place,tower_const p c h,log_one]
  rfl

theorem ffResidue : ConstantResidue (ffDiv K) := by
  intro p x y hx hy he
  obtain ⟨c,h⟩ := one_step p hx hy he
  exact ⟨_,constant_zero K c,h⟩

/-- The principal divisor formula forces a globally regular element
to equal its constant residue at any one place. -/
theorem constant_iff (z : K) :
    sizeH (ffDiv K) z = 0 ↔ ∃ c : ℂ, algebraMap ℂ K c = z := by
  refine ⟨fun h => ?_,by rintro ⟨c,rfl⟩; exact constant_zero K c⟩
  by_cases hz : z = 0
  · exact ⟨0,by rw [map_zero,hz]⟩
  let p : Option ℂ × (K →ₐ[RF] AC) := (none, IsAlgClosed.lift)
  let w := place (tower (rational ℂ) AC K p)
  have he : w.ord z = 0 := zero_height_orders (ffDiv K) hz h p
  obtain ⟨c,hc⟩ := one_step p hz one_ne_zero (he.trans w.one.symm)
  rw [mul_one] at hc
  refine ⟨c,?_⟩
  by_contra hn
  have h' := sub_ne_zero.mpr (Ne.symm hn)
  have b := sizeH_sub (ffDiv K) z (algebraMap ℂ K c)
  rw [h,constant_zero,add_zero] at b
  have o : w.ord (z-algebraMap ℂ K c) = 0 :=
    zero_height_orders (ffDiv K) h' (Nat.eq_zero_of_le_zero b) p
  have j : w.ord z + 1 ≤ w.ord (z-algebraMap ℂ K c) := hc.resolve_left h'
  omega
def ffScalars : Scalars (ffDiv K) ℝ where
  map a := algebraMap ℂ K a
  I := algebraMap ℂ K Complex.I
  zero := by simp
  one := by simp
  add a b := by simp
  sub a b := by simp
  mul a b := by simp
  real a := constant_zero K a
  imag := constant_zero K Complex.I
  sq := by rw [←map_mul,Complex.I_mul_I,map_neg,map_one]
  split z hz := by
    obtain ⟨c, rfl⟩ := (constant_iff K z).mp hz
    exact ⟨c.re,c.im,by rw [←map_mul,←map_add,mul_comm Complex.I,Complex.re_add_im]⟩
  separate a b h := by
    rw [←map_mul,←map_add] at h
    have hc : (a : ℂ) + Complex.I*b = 0 :=
      (map_eq_zero_iff _ (algebraMap ℂ K).injective).mp h
    exact ⟨by simpa using congrArg Complex.re hc,by simpa using congrArg Complex.im hc⟩

theorem scalar_iff (z : K) :
    IsScalar (ffScalars K) z ↔ ∃ c : ℂ, algebraMap ℂ K c = z := by
  constructor
  · rintro ⟨a,b,rfl⟩
    exact (constant_iff K _).mp ((ffScalars K).const a b)
  · exact fun h => (ffScalars K).split z ((constant_iff K _).mpr h)
end
end CapScaleVal101
#print axioms CapScaleVal101.ffDiv
#print axioms CapScaleVal101.ffResidue
#print axioms CapScaleVal101.constant_iff
#print axioms CapScaleVal101.ffScalars
#print axioms CapScaleVal101.scalar_iff
