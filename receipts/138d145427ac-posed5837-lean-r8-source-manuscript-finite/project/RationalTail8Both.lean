import RationalTail8Affine
import FourierInverse8WindowScales

/-!
§§12–13. A common conclusion on the actual trace windows. The branch may
vary with the parameter. We truncate the coefficient solely in the error
bound for the nonaffine branch. This leaves that bound unchanged whenever
it is used, even if c grows much faster on the affine subsequence.
-/
noncomputable section
open Filter Trinomial.RankWindow Trinomial.CommutatorError
namespace Trinomial.RationalTail

namespace TraceWindow
variable (z : TraceWindow)

def boundedC := min z.c (cap (z.H^6) z.U z.E + 1)

lemma boundedC_pos : 0 < z.boundedC := by
  have hU := z.hU
  have hE := z.hE
  exact lt_min z.hc (by unfold cap; positivity)

lemma boundedC_eq (hn : ¬ z.affine) : z.boundedC = z.c := by
  have h0 := z.hU
  have h15 (n : ℕ) (hn : n ≤ z.H^6) :
      |fourier z.W z.L n| + |sample z.W z.L n| ≤ z.U*(1+((z.H^6:ℕ):ℝ))^2 := by
    refine (z.h15 n).trans ?_
    gcongr
  have h17 := equation17 z.hr z.ha z.hw z.hL z.hl
    (fun n _ hn => (le_add_of_nonneg_right (abs_nonneg _)).trans (h15 n hn)) z.h16 z.h18
  have hc := nonaffine_cap hn z.hc z.ht z.hu h0
    (fun n _ hn => (le_add_of_nonneg_left (abs_nonneg _)).trans (h15 n hn)) h17
  exact min_eq_left (hc.trans (le_add_of_nonneg_right zero_le_one))

def rationalLoss := traceLoss z.H z.L z.ℓ z.B z.U z.ε z.boundedC z.t

lemma nonaffine_bound (hn : ¬ z.affine) (hr : z.rank)
    (hb : traceBarrier z.H z.L z.ℓ z.B z.U z.ε z.c < 1)
    (hs : 3*z.rationalLoss < z.c) : z.c*z.t ≤ z.rationalLoss := by
  obtain ⟨Q,δ,u,κ,g₀,hq,h1,h2,h9,h⟩ := hr hn
  rw [rationalLoss,z.boundedC_eq hn] at hs ⊢
  exact (trace_to_26 z.hH z.hr z.ha hn z.hw hq z.hc z.hl z.hL h1 h2 h9 z.h15
    z.h16 z.h18 h z.hb z.ht z.hu hb hs).1

end TraceWindow

namespace WindowScales
variable {ι : Type*} {F : Filter ι} {A : ι → TraceWindow} (s : WindowScales F A)
include s

lemma coefficient : moderate F (fun x => (A x).H) (fun x => (A x).boundedC) := by
  have hm := ((moderate.const s.tendsto 3).mul s.jmoderate).mul
    (s.poly.add s.tolerance.is_moderate s.tendsto)
  apply (hm.add (moderate.const s.tendsto 1) s.tendsto).dominate
  exact Eventually.of_forall (fun x => by
    rw [abs_of_pos (A x).boundedC_pos]
    exact (min_le_right _ _).trans (le_abs_self _))

lemma weight : moderate F (fun x => (A x).H)
    (fun x => outerWeight (A x).U (A x).boundedC (A x).t) := by
  have h1 := moderate.const s.tendsto 1
  have ht : moderate F (fun x => (A x).H) (fun x => (A x).t) := by
    apply h1.dominate
    exact Eventually.of_forall (fun x => by
      rw [abs_one,abs_of_nonneg (A x).ht]
      linarith [(A x).hu])
  have hm := ((moderate.const s.tendsto 4).mul s.data.toModerate).add
    (s.coefficient.mul (h1.add ht s.tendsto)) s.tendsto
  exact hm.mul (moderate.const s.tendsto squareMass)

theorem rational_loss :
    negligible F (fun x => (A x).H) (fun x => (A x).rationalLoss) := by
  obtain ⟨B,hB,hb⟩ := s.weight
  refine scaleLoss_negligible (U:=fun x => (A x).U) (c:=fun x => (A x).boundedC)
    (t:=fun x => (A x).t) s.tendsto ?_ (s.tolerance.add s.delta s.tendsto) ?_
  · exact Eventually.of_forall fun x => ⟨(A x).hU,(A x).boundedC_pos,(A x).ht,
      (A x).hE,(A x).hδ⟩
  · exact ⟨B,by linarith,hb.mono (fun x hx => (le_abs_self _).trans hx)⟩

theorem rational_test : ∀ᶠ x in F, 3*(A x).rationalLoss < (A x).c :=
  eventually_small_of_inv s.tendsto s.rational_loss
    (Eventually.of_forall (fun x => (A x).hc)) s.invC.toModerate

/-- The common conclusion (26), allowing arbitrary switching between
affine and nonaffine windows. No scalar smallness tests remain. -/
theorem ct (hr : ∀ᶠ x in F, (A x).rank) :
    negligible F (fun x => (A x).H) (fun x => (A x).c*(A x).t) := by
  intro b hb
  have hb' : 0 < b := by linarith
  filter_upwards [hr,s.barrier,s.rational_test,s.affine_barrier,s.affine_test,
    s.rational_loss b hb,s.affine_loss b hb] with x hx hbar htest ha ht hr' ha'
  rw [abs_of_nonneg (mul_nonneg (A x).hc.le (A x).ht)]
  by_cases hn : (A x).affine
  · have he := ((A x).affine_bound hn ha ht).trans (le_abs_self _)
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans ha'
  · have he := ((A x).nonaffine_bound hn hx hbar htest).trans (le_abs_self _)
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans hr'

theorem t (hr : ∀ᶠ x in F, (A x).rank) :
    negligible F (fun x => (A x).H) (fun x => (A x).t) := by
  have he : (fun x => (A x).t) = (fun x => (A x).c⁻¹*((A x).c*(A x).t)) := by
    funext x
    rw [inv_mul_cancel_left₀ (A x).hc.ne']
  rw [he]
  exact (s.ct hr).mul_left s.invC.toModerate

#print axioms rational_loss
#print axioms ct
#print axioms t
end WindowScales
end Trinomial.RationalTail
