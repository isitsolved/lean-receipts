module
public import Localisation_I_Maximal_v001
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
/-!
# From small trace tests to almost sure convergence, with no rate
-/
@[expose] public section
noncomputable section
namespace Ballistic.Dual
open MeasureTheory Filter Set Function
open scoped RealInnerProductSpace Topology
variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Event projections and their integer translates, tested through pairings.
For one orbital the reference functional is the trace per site. -/
structure EventTests (P : Measure Ω) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] where
  q : Set Ω → ℤ → E
  empty : ∀ k, q ∅ k = 0
  station : ∀ A B, MeasurableSet A → MeasurableSet B →
    ∀ a b, ⟪q A a,q B b⟫ = ⟪q A (a-b),q B 0⟫
  pos : ∀ A B, MeasurableSet A → MeasurableSet B → ∀ a, 0 ≤ ⟪q A a,q B 0⟫
  bound : ∀ (s : Finset ℕ) (d : ℕ → Set Ω), (∀ i, MeasurableSet (d i)) →
    Pairwise (Disjoint on d) → ∀ A, MeasurableSet A → ∀ a, ∑ j ∈ s, ⟪q A a,q (d j) 0⟫ ≤ P.real A

variable (T : EventTests P E)
theorem EventTests.union (z : E) (a : ℕ → Set Ω) (ha : ∀ n, MeasurableSet (a n))
    {δ : ℝ} (hd : 0 < δ)
    (test : ∀ n A, MeasurableSet A → A ⊆ a n → δ*P.real A ≤ ⟪avg (T.q A) n,z⟫) :
    δ^2 * P.real (⋃ n, a n) ≤ 4*‖z‖^2 := by
  let d := disjointed a
  have md := MeasurableSet.disjointed ha
  have hdj := disjoint_disjointed a
  rw [← iUnion_disjointed]
  have hm : Tendsto (fun i => P.real (accumulate d i)) atTop (𝓝 (P.real (⋃ i, d i))) :=
    (ENNReal.tendsto_toReal (measure_ne_top P _)).comp tendsto_measure_iUnion_accumulate
  apply le_of_tendsto (hm.const_mul (δ^2))
  filter_upwards with N
  have hs : Tests (Finset.Iic N) (fun n => T.q (d n)) (fun n => P.real (d n)) :=
    ⟨fun _ _ => measureReal_nonneg,
      fun i _ j _ => T.station _ _ (md i) (md j),
      fun i _ j _ => T.pos _ _ (md i) (md j),
      fun i _ => T.bound _ d md hdj _ (md i)⟩
  have eq : accumulate d N = ⋃ n ∈ Finset.Iic N, d n := by simp [accumulate]
  rw [eq,measureReal_biUnion_finset (hdj.set_pairwise _) (fun i _ => md i)]
  exact hs.maximal hd (fun i _ => test i (d i) (md i) (disjointed_subset a i))

/-- A single small vector controls every sufficiently late time through a
pairing on arbitrary events. The hypothesis contains no supremum or a.s. limit. -/
def Small (T : EventTests P E) (f : ℕ → Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ z : E, ‖z‖^2 < η ∧
    ∀ᶠ n in atTop, ∀ A, MeasurableSet A → A ⊆ {ω | ε ≤ f n ω} →
      (ε^2/4)*P.real A ≤ ⟪avg (T.q A) n,z⟫

variable {T} {f : ℕ → Ω → ℝ}
theorem Small.eventual (h : Small T f) (hf : ∀ n, Measurable (f n))
    (ε : ℝ) (he : 0 < ε) : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, f n ω < ε := by
  let B := {ω | ¬ ∀ᶠ n in atTop, f n ω < ε}
  rw [ae_iff,← measureReal_eq_zero_iff]
  change P.real B = 0
  by_contra hn
  have hb := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
  let δ := ε^2/4
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨z,hz,N,hN⟩ := (show ∃ z : E, ‖z‖^2 < δ^2 * P.real B / 4 ∧
      ∃ N, ∀ n ≥ N, ∀ A, MeasurableSet A → A ⊆ {ω | ε ≤ f n ω} →
        δ*P.real A ≤ ⟪avg (T.q A) n,z⟫ from by
    obtain ⟨z,hz,hz'⟩ := h ε he (δ^2 * P.real B / 4) (by positivity)
    exact ⟨z,hz,eventually_atTop.mp hz'⟩)
  let a := fun n => if N ≤ n then {ω | ε ≤ f n ω} else ∅
  have ma : ∀ n, MeasurableSet (a n) := by
    intro n; unfold a; split
    · exact measurableSet_le measurable_const (hf n)
    · exact MeasurableSet.empty
  have sub : B ⊆ ⋃ n, a n := by
    intro ω hw
    by_contra nh
    apply hw
    filter_upwards [eventually_ge_atTop N] with n hnn
    exact lt_of_not_ge fun hh => nh (mem_iUnion.mpr ⟨n,by simpa [a,hnn] using hh⟩)
  have hh : δ^2 * P.real (⋃ n, a n) ≤ 4*‖z‖^2 := by
    apply T.union z a ma hd
    intro n A hA hs
    unfold a at hs
    split at hs
    · rename_i hnn; exact hN n hnn A hA hs
    · have eq := Set.eq_empty_of_subset_empty hs
      simp [eq,avg,T.empty]
  linarith [mul_le_mul_of_nonneg_left (measureReal_mono (μ := P) sub) (sq_nonneg δ)]

theorem Small.ae (h : Small T f) (hf : ∀ n, Measurable (f n)) (hn : ∀ n ω, 0 ≤ f n ω) :
    ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 0) := by
  have all := ae_all_iff.mpr fun k : ℕ => h.eventual hf (1/(k+1:ℝ)) (by positivity)
  filter_upwards [all] with ω hω
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt he
  filter_upwards [hω k] with n hn'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hn n ω)]
  exact hn'.trans hk

#print axioms Small.ae
end Ballistic.Dual
