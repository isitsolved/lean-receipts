import N18.Restriction.Cost

/-!
# Countable witnesses to a nonlinear response

Events with a common lower probability bound recur with at least that
probability on a finite measure space. This requires no independence.
-/
namespace N18.Restriction
open MeasureTheory Filter
open scoped Topology
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem recurrence {d : ℝ} (E : ℕ → Set Ω) (he : ∀ k, MeasurableSet (E k))
    (hm : ∀ k, d ≤ μ.real (E k)) :
    ∃ U : Set Ω, MeasurableSet U ∧ d ≤ μ.real U ∧
      ∀ ω ∈ U, ∃ j k, j ≠ k ∧ ω ∈ E j ∧ ω ∈ E k := by
  let T (n : ℕ) := ⋃ j ≥ n, E j
  have ht (n : ℕ) : MeasurableSet (T n) :=
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => he j
  have ha : Antitone T := by
    intro m n h ω hw
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hw
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hj
    exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨h.trans k, hk⟩⟩
  refine ⟨⋂ n, T n, MeasurableSet.iInter ht, ?_, ?_⟩
  · have htend := tendsto_measure_iInter_atTop (μ := μ)
      (fun n => (ht n).nullMeasurableSet) ha ⟨0, measure_ne_top μ _⟩
    have hc := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp htend
    apply ge_of_tendsto hc
    refine Eventually.of_forall fun n => (hm n).trans ?_
    change μ.real (E n) ≤ μ.real (T n)
    exact measureReal_mono (fun _ h => Set.mem_iUnion.mpr
      ⟨n,Set.mem_iUnion.mpr ⟨le_rfl,h⟩⟩) (measure_ne_top μ _)
  · intro ω hw
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hw 0)
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hw (j+1))
    obtain ⟨_,hj'⟩ := Set.mem_iUnion.mp hj
    obtain ⟨he',hk'⟩ := Set.mem_iUnion.mp hk
    exact ⟨j,k,ne_of_lt he',hj',hk'⟩

variable {p t R V : ℝ} {f : Strategy Ω}

omit [IsProbabilityMeasure μ] in
theorem anomaly_meas (sim : Simulates p μ f) (h : Pair t R) (k : ℕ) :
    MeasurableSet (anomaly f h k) :=
  (measurableSet_eq_fun (sim.1 _) measurable_const).inter
    ((measurableSet_eq_fun (sim.1 _) measurable_const).union
      (measurableSet_eq_fun (sim.1 _) measurable_const))

theorem witness (hp : 1/2 < p) (hq : p < 1) (sim : Simulates p μ f)
    (h : Pair t R) (hv : V^2 ≤ 1) :
    ∃ S : Set Ω, MeasurableSet S ∧ cost p t R V ≤ μ.real S ∧
      ∀ ω ∈ S, ¬ ∃ X : Direction, IsSign X (f.alice ω) := by
  obtain ⟨U,hu,hl,hr⟩ := recurrence (anomaly f h) (anomaly_meas sim h)
    (fun k => anomaly_cost sim h k hv)
  obtain ⟨N,hN,hn,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp (north hp hq sim))
  refine ⟨U \ N, hu.diff hn, ?_, ?_⟩
  · rwa [measureReal_sdiff_null ((measureReal_eq_zero_iff _).mpr hz)]
    exact measure_ne_top μ N
  · rintro ω ⟨hw,hn'⟩ ⟨X,hX⟩
    have hh : 0 ≤ X.z := by
      by_contra he
      exact hn' (hN (fun he' => he (he' X hX)))
    obtain ⟨j,k,hne,hj,hk⟩ := hr ω hw
    exact hne (anomaly_unique hX hh hj hk)

theorem approach (hp : 1/2 < p) (hq : p < 1) (sim : Simulates p μ f)
    (hr : 0 < R) (hR : R^2 ≤ 1) (hv : V^2 ≤ 1) :
    ∃ S : Set Ω, MeasurableSet S ∧ cost p 0 R V ≤ μ.real S ∧
      ∀ ω ∈ S, ¬ ∃ X : Direction, IsSign X (f.alice ω) := by
  let r (n : ℕ) := R / ((n+2 : ℕ) : ℝ)
  have h (n : ℕ) : Pair (r n) R := by
    unfold r
    refine ⟨by positivity,?_,hR⟩
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    push_cast
    nlinarith [mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) n)]
  choose S hs hm hn using fun n => witness hp hq sim (h n) hv
  refine ⟨⋃ n, S n, MeasurableSet.iUnion hs, ?_, ?_⟩
  · have ht : Tendsto r atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat R).comp (tendsto_add_atTop_nat 2)
    have hc : Continuous fun x => cost p x R V := by
      unfold cost height
      fun_prop
    apply le_of_tendsto (hc.continuousAt.tendsto.comp ht)
    exact Eventually.of_forall fun n => (hm n).trans
      (measureReal_mono (Set.subset_iUnion S n))
  · intro ω hw
    obtain ⟨n,he⟩ := Set.mem_iUnion.mp hw
    exact hn n ω he

end
end N18.Restriction

