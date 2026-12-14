import RationalTail8Trace

/-!
The asymptotic nonaffine conclusion of §12 on actual trace families.
Only the input errors ε and 1/L must already be negligible at H⁴.
The upper bound on c, integrality of the continuation, the transfer
estimates and the test 3 · traceLoss < c are all discharged internally.
-/
noncomputable section
open Filter Trinomial.RankWindow Trinomial.CommutatorError
namespace Trinomial.RationalTail

structure Scales {ι : Type*} (F : Filter ι) (A : ι → NonaffineTrace) : Prop where
  tendsto : Tendsto (fun x => (A x).H) F atTop
  data : moderate F (fun x => (A x).H) (fun x => (A x).U)
  ell : moderate F (fun x => (A x).H) (fun x => (A x).ℓ)
  invEll : moderate F (fun x => (A x).H) (fun x => (A x).ℓ⁻¹)
  invC : moderate F (fun x => (A x).H) (fun x => (A x).c⁻¹)
  invL : negligible F (fun x => (A x).H) (fun x => ((A x).L:ℝ)⁻¹)
  eps : negligible F (fun x => (A x).H) (fun x => (A x).ε)

namespace Scales
variable {ι : Type*} {F : Filter ι} {A : ι → NonaffineTrace} (s : Scales F A)
include s

lemma height : moderate F (fun x => (A x).H) (fun x => (A x).B) := by
  refine ⟨2,by norm_num,?_⟩
  filter_upwards [s.tendsto.eventually (eventually_ge_atTop 1)] with x h
  rw [abs_of_nonneg (A x).hB]
  exact ((le_add_of_nonneg_right (abs_nonneg _)).trans (A x).hb).trans
    (pow_le_pow_right₀ (by norm_num) (le_self_pow₀ h (by decide)))

lemma poly : moderate F (fun x => (A x).H)
    (fun x => (A x).U*(1+(((A x).H^6:ℕ):ℝ))^2) := by
  have hc := moderate.const s.tendsto 1
  have hp := (moderate.nat s.tendsto).pow 6
  simpa only [Nat.cast_pow] using s.data.mul ((hc.add hp s.tendsto).pow 2)

lemma tolerance : negligible F (fun x => (A x).H) (fun x => (A x).E) := by
  have h1 := ((moderate.const s.tendsto 2).mul s.invEll).mul s.poly
  have h2 := (s.height.add h1 s.tendsto).add s.eps.is_moderate s.tendsto
  have hi := s.invL.mul_right (moderate.const s.tendsto (2:ℝ)⁻¹)
  simpa only [NonaffineTrace.E,traceTolerance,tolerance17,div_eq_mul_inv,mul_inv_rev] using
    hi.mul_left h2

theorem coefficient : moderate F (fun x => (A x).H) (fun x => (A x).c) := by
  have h6 : moderate F (fun x => (A x).H) (fun x => (((A x).H^6:ℕ):ℝ)) := by
    simpa only [Nat.cast_pow] using (moderate.nat s.tendsto).pow 6
  have hm := ((moderate.const s.tendsto 3).mul h6).mul
    (s.poly.add s.tolerance.is_moderate s.tendsto)
  apply hm.dominate
  exact Eventually.of_forall (fun x => by
    rw [abs_of_pos (A x).hc]
    exact (A x).data.1.trans (le_abs_self _))

lemma weight : moderate F (fun x => (A x).H)
    (fun x => outerWeight (A x).U (A x).c (A x).t) := by
  have h1 := moderate.const s.tendsto 1
  have ht : moderate F (fun x => (A x).H) (fun x => (A x).t) := by
    apply h1.dominate
    exact Eventually.of_forall (fun x => by
      rw [abs_one,abs_of_nonneg (A x).ht]
      linarith [(A x).hu])
  have hm := ((moderate.const s.tendsto 4).mul s.data).add
    (s.coefficient.mul (h1.add ht s.tendsto)) s.tendsto
  exact hm.mul (moderate.const s.tendsto squareMass)

theorem traceLoss_negligible :
    negligible F (fun x => (A x).H) (fun x => (A x).error) := by
  have hd : negligible F (fun x => (A x).H) (fun x => (A x).ℓ/2*(A x).ε) := by
    simpa only [div_eq_mul_inv] using
      s.eps.mul_left (s.ell.mul (moderate.const s.tendsto (2:ℝ)⁻¹))
  obtain ⟨B,hB,hb⟩ := s.weight
  refine scaleLoss_negligible (U:=fun x => (A x).U) (c:=fun x => (A x).c)
    (t:=fun x => (A x).t) s.tendsto ?_ (s.tolerance.add hd s.tendsto) ?_
  · exact Eventually.of_forall fun x => ⟨(A x).hU,(A x).hc,(A x).ht,(A x).data.2,
      mul_nonneg (div_nonneg (A x).hl.le (by norm_num)) (A x).hε⟩
  · exact ⟨B,by linarith,hb.mono (fun x hx => (le_abs_self _).trans hx)⟩

theorem test : ∀ᶠ x in F, 3*(A x).error < (A x).c :=
  eventually_small_of_inv s.tendsto s.traceLoss_negligible
    (Eventually.of_forall fun x => (A x).hc) s.invC

/-- Equation (26) at scale h, including the claimed smallness of ct. -/
theorem ct : negligible F (fun x => (A x).H) (fun x => (A x).c*(A x).t) := by
  apply s.traceLoss_negligible.dominate
  filter_upwards [s.test] with x hx
  rw [abs_of_nonneg (mul_nonneg (A x).hc.le (A x).ht)]
  exact ((A x).bound hx).trans (le_abs_self _)

theorem t : negligible F (fun x => (A x).H) (fun x => (A x).t) := by
  have he : (fun x => (A x).t) = (fun x => (A x).c⁻¹*((A x).c*(A x).t)) := by
    funext x
    rw [inv_mul_cancel_left₀ (A x).hc.ne']
  rw [he]
  exact s.ct.mul_left s.invC

#print axioms coefficient
#print axioms traceLoss_negligible
#print axioms ct
#print axioms t
end Scales
end Trinomial.RationalTail
