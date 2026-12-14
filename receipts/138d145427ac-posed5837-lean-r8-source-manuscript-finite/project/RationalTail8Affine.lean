import RationalTail8Geometric

/-! §13. Both scalar tests of the affine trace theorem follow on the
common window scales, including the exponentially small upper and lower
estimates for the reciprocal sum. -/
noncomputable section
open Filter Trinomial.AffineTail Trinomial.CommutatorError
namespace Trinomial.RationalTail

namespace TraceWindow
variable (z : TraceWindow)
def affineError := affError z.H z.U z.E
def affineLoss := affLoss z.H z.ℓ z.U z.ε z.E
def affineBarrier := affBarrier z.H z.ℓ z.U z.ε z.E
lemma order : z.H^4-1+1 = z.H^4 := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by have := z.hH;omega))
lemma affine_bound (hn : z.affine) (hb : z.affineBarrier < 1) (hs : 3*z.affineLoss < z.c) :
    z.c*z.t ≤ z.affineLoss :=
  (trace_affine z.hH z.hr z.ha hn z.hw z.hc z.hl z.hL z.h15 z.h16 z.h18 z.ht z.hu hb hs).1
end TraceWindow

namespace WindowScales
variable {ι : Type*} {F : Filter ι} {A : ι → TraceWindow} (s : WindowScales F A)
include s

lemma jmoderate : moderate F (fun x => (A x).H) (fun x => (((A x).H^6:ℕ):ℝ)) := by
  simpa only [Nat.cast_pow] using (moderate.nat s.tendsto).pow 6

lemma coefficients : moderateH F (fun x => (A x).H)
    (fun x => abCost (A x).U (A x).E) :=
  ((moderateH.const s.tendsto 26).mul s.data).add
    ((moderateH.const s.tendsto 4).mul s.tolerance.toModerateH) s.tendsto

lemma exterior : moderate F (fun x => (A x).H)
    (fun x => outside ((A x).H^6) (A x).U (A x).E) :=
  (((moderate.const s.tendsto 4).mul s.data.toModerate).mul (s.jmoderate.pow 3)).add
    (s.coefficients.toModerate.mul
      (s.jmoderate.add (moderate.const s.tendsto 1) s.tendsto)) s.tendsto

theorem affine_error :
    negligible F (fun x => (A x).H) (fun x => (A x).affineError) := by
  have h2 := moderate.exponential F (fun x => (A x).H) 2
  have h1 := (((moderate.const s.tendsto 2).mul s.jmoderate).add
    (moderate.const s.tendsto 1) s.tendsto)
  have hi := ((s.tolerance.mul_left s.jmoderate).mul_right h2).mul_left h1
  have ho := (tailScale_small s.tendsto s.exterior).mul_right (moderate.const s.tendsto squareMass)
  have hp : moderate F (fun x => (A x).H) (fun x => (2:ℝ)^((A x).H^4-1)) := by
    apply h2.dominate
    exact Eventually.of_forall (fun x => by
      rw [abs_of_pos (by positivity),abs_of_pos (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) (by omega))
  have hj := (s.tolerance.mul_left (moderate.const s.tendsto 12)).mul_left hp
  simpa only [TraceWindow.affineError,affError,lemma3Error,TraceWindow.order] using
    (hi.add ho s.tendsto).add hj s.tendsto

theorem affine_loss :
    negligible F (fun x => (A x).H) (fun x => (A x).affineLoss) := by
  have h2 := moderate.exponential F (fun x => (A x).H) 2
  have hmain := (s.eps.mul_left h2).mul_right
    (s.ell.mul (moderate.const s.tendsto (2:ℝ)⁻¹))
  have hi := (((moderate.exponential F (fun x => (A x).H) (113*Real.exp 1)).mul
    (moderate.const s.tendsto (12:ℝ)⁻¹)).mul (moderate.const s.tendsto (2:ℝ)⁻¹))
  simpa only [TraceWindow.affineLoss,affLoss,tailBound,low,TraceWindow.order,
    TraceWindow.affineError,div_eq_mul_inv,mul_inv_rev,inv_inv,one_mul] using
    (hmain.add s.affine_error s.tendsto).mul_right hi

theorem affine_barrier : ∀ᶠ x in F, (A x).affineBarrier < 1 := by
  have h2 := moderate.exponential F (fun x => (A x).H) 2
  have he := (moderateH.const s.tendsto 2).mul s.invEll
  have hsmall := (s.eps.mul_left h2).add (s.affine_error.mul_left he.toModerate) s.tendsto
  have hcoef := (he.mul ((moderateH.const s.tendsto 2).mul s.coefficients)).mul
    (moderateH.const s.tendsto 12)
  filter_upwards [hsmall.half s.tendsto,hcoef.high_term s.tendsto] with x hh hx
  unfold TraceWindow.affineError at hh
  unfold TraceWindow.affineBarrier affBarrier
  rw [TraceWindow.order,div_eq_mul_inv 2]
  linarith

theorem affine_test : ∀ᶠ x in F, 3*(A x).affineLoss < (A x).c :=
  eventually_small_of_inv s.tendsto s.affine_loss
    (Eventually.of_forall (fun x => (A x).hc)) s.invC.toModerate

#print axioms affine_barrier
#print axioms affine_loss
#print axioms affine_test
end WindowScales
end Trinomial.RationalTail
