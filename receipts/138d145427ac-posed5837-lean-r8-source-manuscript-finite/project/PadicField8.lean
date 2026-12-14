import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import SupportGroup8Reduction

/-! §7. A normalized rational-valued additive valuation on the algebraic
closure of the p-adic field, with its actual norm topology. -/
noncomputable section
namespace Trinomial.PadicField

variable (p : ℕ) [hp : Fact p.Prime]
abbrev F := PadicAlgCl p

lemma pbig : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt

def q (x : F p) : ℚ :=
  (((minpoly ℚ_[p] x).coeff 0).valuation:ℚ) / (minpoly ℚ_[p] x).natDegree

lemma norm_q {x : F p} (hx : x ≠ 0) : ‖x‖ = (p:ℝ)^(-(q p x:ℝ)) := by
  have hne := minpoly.coeff_zero_ne_zero ((Algebra.IsAlgebraic.isAlgebraic (R:=ℚ_[p]) x).isIntegral) hx
  rw [← PadicAlgCl.spectralNorm_eq,spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow,
    Padic.norm_eq_zpow_neg_valuation hne,← Real.rpow_intCast,← Real.rpow_mul (by positivity)]
  unfold q
  push_cast
  congr 1
  ring


open Classical in
def val (x : F p) : WithTop ℚ := if x=0 then ⊤ else q p x

lemma val_le (x : F p) (a : ℚ) : (a:WithTop ℚ) ≤ val p x ↔ ‖x‖ ≤ (p:ℝ)^(-(a:ℝ)) := by
  by_cases hx : x = 0
  · rw [hx,val,if_pos rfl,norm_zero]
    exact iff_of_true le_top (by positivity)
  rw [val,if_neg hx,WithTop.coe_le_coe,norm_q p hx,Real.rpow_le_rpow_left_iff (pbig p),
    neg_le_neg_iff]
  exact_mod_cast Iff.rfl

lemma value_of_norm {x : F p} (hx : x ≠ 0) (a : ℚ) (he : ‖x‖=(p:ℝ)^(-(a:ℝ))) :
    val p x = (a:WithTop ℚ) := by
  have hb := pbig p
  rw [norm_q p hx,Real.rpow_right_inj (by linarith) hb.ne',neg_inj] at he
  rw [val,if_neg hx,show q p x=a by exact_mod_cast he]

lemma val_mul (x y : F p) : val p (x*y) = val p x + val p y := by
  by_cases hx : x=0
  · simp [hx,val]
  by_cases hy : y=0
  · simp [hy,val]
  rw [show val p x=(q p x:WithTop ℚ) by rw [val,if_neg hx],
    show val p y=(q p y:WithTop ℚ) by rw [val,if_neg hy],← WithTop.coe_add]
  apply value_of_norm p (mul_ne_zero hx hy)
  rw [norm_mul,norm_q p hx,norm_q p hy,Rat.cast_add,neg_add,Real.rpow_add (by linarith [pbig p])]

lemma val_add (x y : F p) : min (val p x) (val p y) ≤ val p (x+y) := by
  by_cases hx : x=0
  · rw [hx,zero_add];exact min_le_right _ _
  by_cases hy : y=0
  · rw [hy,add_zero];exact min_le_left _ _
  have ex : val p x=(q p x:WithTop ℚ) := by rw [val,if_neg hx]
  have ey : val p y=(q p y:WithTop ℚ) := by rw [val,if_neg hy]
  rw [ex,ey,← WithTop.coe_min,val_le]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  apply max_le <;> rw [← val_le]
  · rw [ex];exact WithTop.coe_le_coe.mpr (min_le_left _ _)
  · rw [ey];exact WithTop.coe_le_coe.mpr (min_le_right _ _)

def v : AddValuation (F p) (WithTop ℚ) :=
  AddValuation.of (val p) (by simp [val])
    (by rw [← WithTop.coe_zero];exact value_of_norm p one_ne_zero 0 (by simp))
    (val_add p) (val_mul p)

lemma hv : v p (p:F p) = 1 := by
  have h0 : 0 < p := hp.out.pos
  rw [v,AddValuation.of_apply,← WithTop.coe_one]
  apply value_of_norm p (x:=(p:F p)) (by exact_mod_cast h0.ne')
  rw [← PadicAlgCl.valuation_coe,PadicAlgCl.valuation_p,Real.rpow_neg (by positivity)]
  simp

lemma hc (b : ℕ) : IsClosed {x : F p | ↑(b:ℚ) ≤ v p x} := by
  simp only [v,AddValuation.of_apply,val_le]
  exact isClosed_le continuous_norm continuous_const

#print axioms hv
#print axioms hc
end Trinomial.PadicField

