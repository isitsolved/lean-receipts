import C3Gauge104
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! Absolute value extension to the rational function field. -/
namespace Erdos104C3.Gauge
open Polynomial
noncomputable section
variable {R : Type*} [CommRing R] [IsDomain R] (g : Gauge R)
    (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]

theorem extend : ∃ G : Gauge F, ∀ x, G.v (algebraMap R F x) = g.v x := by
  let φ := algebraMap R F
  have inj : Function.Injective φ := IsFractionRing.injective R F
  have nz {b} (h : b ≠ 0) : φ b ≠ 0 := fun e => h (inj (e.trans (map_zero _).symm))
  have rep (z : F) : ∃ a b : R, b ≠ 0 ∧ φ b*z=φ a := by
    obtain ⟨a,b,hb,h⟩ := IsFractionRing.div_surjective R z
    have nb := nonZeroDivisors.ne_zero hb
    exact ⟨a,b,nb, by rw [mul_comm]; exact ((div_eq_iff (nz nb)).mp h).symm⟩
  choose a b nb he using rep
  let V (z : F) := g.v (a z) / g.v (b z)
  have paid {z : F} {p q : R} (h : q ≠ 0) (e : φ q*z=φ p) :
      V z*g.v q = g.v p := by
    have id : a z * q = p * b z := by
      apply inj
      rw [map_mul,map_mul,←he,←e]
      ring
    rw [show V z = g.v (a z)/g.v (b z) by rfl, div_mul_eq_mul_div,
      ←map_mul,id,map_mul,mul_div_cancel_right₀ _ (g.v.eq_zero.not.mpr (nb z))]
  have nn (x : F) : 0 ≤ V x := div_nonneg (g.v.nonneg _) (g.v.nonneg _)
  have plus (x y : F) : V (x+y) ≤ max (V x) (V y) := by
    have px : 0 < g.v (b x * b y) := g.v.pos_iff.mpr (mul_ne_zero (nb x) (nb y))
    apply le_of_mul_le_mul_right _ px
    rw [paid (mul_ne_zero (nb x) (nb y))
          (show φ (b x * b y) * (x+y) = φ (a x * b y + b x * a y) by
            rw [map_add,map_mul,map_mul,map_mul,←he,←he];ring),
        max_mul_of_nonneg _ _ px.le]
    apply le_trans (g.ultra _ _)
    apply max_le_max
    · rw [map_mul,map_mul,←mul_assoc,paid (nb x) (he x)]
    · rw [map_mul,map_mul,mul_left_comm (V y),paid (nb y) (he y)]
  have times (x y : F) : V (x*y)=V x*V y := by
    have px := g.v.eq_zero.not.mpr (mul_ne_zero (nb x) (nb y))
    apply mul_right_cancel₀ px
    rw [paid (mul_ne_zero (nb x) (nb y))
          (show φ (b x * b y) * (x*y) = φ (a x * a y) by
            rw [map_mul,map_mul,←he,←he];ring),
        map_mul,map_mul,mul_mul_mul_comm (V x),
        paid (nb x) (he x),paid (nb y) (he y)]
  have zero (x : F) : V x = 0 ↔ x=0 := by
    rw [←show V x *g.v (b x)=0 ↔ V x=0 by rw [mul_eq_zero,or_iff_left (g.v.eq_zero.not.mpr (nb x))],paid (nb x) (he x),
      g.v.eq_zero,←inj.eq_iff,map_zero,←he,mul_eq_zero,or_iff_right (nz (nb x))]
  let abs : AbsoluteValue F ℝ := ⟨⟨V,times⟩,nn,zero,fun x y =>
    (plus x y).trans (max_le (le_add_of_nonneg_right (nn y)) (le_add_of_nonneg_left (nn x)))⟩
  refine ⟨⟨abs,plus⟩, fun x => ?_⟩
  have t := paid (z:=φ x) (one_ne_zero (α:=R)) (p:=x) (by simp)
  rw [map_one,mul_one] at t
  exact t

omit [IsDomain R] in
theorem negate_val [Nontrivial R] (t : ℝ) (p : R[X]) :
    (g.poly t).v (p.comp (-X)) = (g.poly t).v p := by
  have e (i : ℕ) : g.v ((p.comp (-X)).coeff i) = g.v (p.coeff i) := by
    simpa [map_mul,map_pow] using
      congrArg g.v (Polynomial.comp_C_mul_X_coeff (p:=p) (r:=-1) (n:=i))
  apply le_antisymm
  · obtain ⟨i,h⟩ := g.term t (p.comp (-X))
    rw [h,e]
    exact g.coeff_le _ _ _
  obtain ⟨i,h⟩ := g.term t p
  rw [h,←e]
  exact g.coeff_le _ _ _

variable (E : Type*) [Field E] [Algebra R[X] E] [IsFractionRing R[X] E]

theorem parity (t : ℝ) :
    ∃ G : Gauge E, ∃ σ : E →+* E,
    (∀ f, G.v (algebraMap R[X] E f) = (g.poly t).v f) ∧
    (∀ x, G.v (σ x) = G.v x) ∧
    (∀ p, σ (algebraMap R[X] E p) = algebraMap R[X] E (p.comp (-X))) := by
  obtain ⟨G,h⟩ := (g.poly t).extend E
  let φ := algebraMap R[X] E
  let ψ := φ.comp (compRingHom (-X))
  have p (f : R[X]) : ψ f = φ (f.comp (-X)) := rfl
  have eq (f : R[X]) : G.v (ψ f) = G.v (φ f) := by
    rw [p,h,h,g.negate_val]
  have inj : Function.Injective ψ := by
    intro a b w
    have k := eq (a-b)
    rw [map_sub,w,sub_self,map_zero,eq_comm,G.v.eq_zero,map_sub,sub_eq_zero] at k
    exact (IsFractionRing.injective R[X] E) k
  let σ : E →+* E := IsFractionRing.lift inj
  have u (f : R[X]) : σ (φ f) = ψ f := IsFractionRing.lift_algebraMap inj _
  refine ⟨G,σ,h,?_,u⟩
  intro x
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective R[X] x
  change G.v (σ (φ a / φ b)) = G.v (φ a / φ b)
  rw [map_div₀,u,u,map_div₀,map_div₀,eq,eq]

end
end Erdos104C3.Gauge
