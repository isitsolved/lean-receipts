import Std
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Two obstructions to finite statistical-basin coverage

The first section gives the finite-cover obstruction for infinitely many
distinct positive-volume basins. The identity-flow section uses actual
continuous-time interval averages, measure expectation profiles, and the
normalized arc-length measure on the additive circle ℝ/ℤ.
-/

namespace Palis

universe u v w r

def StatisticalBasin
    {X : Type u} {Test : Type v} {Value : Type w} {Horizon : Type r}
    (average : Test → X → Horizon → Value)
    (converges : (Horizon → Value) → Value → Prop)
    (profile : Test → Value) (x : X) : Prop :=
  ∀ test, converges (average test x) (profile test)

theorem statisticalBasins_disjoint
    {X : Type u} {Test : Type v} {Value : Type w} {Horizon : Type r}
    (average : Test → X → Horizon → Value)
    (converges : (Horizon → Value) → Value → Prop)
    (limitUnique : ∀ {f a b}, converges f a → converges f b → a = b)
    {profile other : Test → Value} {x : X}
    (hx : StatisticalBasin average converges profile x)
    (hx' : StatisticalBasin average converges other x) :
    profile = other := by
  funext test
  exact limitUnique (hx test) (hx' test)

/-- A finite family covers almost everywhere if the points outside its basins are null. -/
def CoversAlmostEverywhere
    {X : Type u} {Profile : Type v}
    (null : (X → Prop) → Prop) (basin : Profile → X → Prop)
    (profiles : List Profile) : Prop :=
  null (fun x => ¬ ∃ profile ∈ profiles, basin profile x)

structure NullSets (X : Type u) where
  null : (X → Prop) → Prop
  mono : ∀ {s t : X → Prop}, (∀ x, s x → t x) → null t → null s
  empty : null (fun _ => False)
  union : ∀ {s t : X → Prop}, null s → null t → null (fun x => s x ∨ t x)
  singleton : ∀ x, null (fun y => y = x)
  nontrivial : ¬ null (fun _ => True)

/-- If distinct test observations separate points, each identity-flow basin is
empty or a singleton. Here identity dynamics give constant time averages. -/
theorem identityBasin_null
    {X : Type u} {Test : Type v} {Value : Type w} {Horizon : Type r}
    (reference : NullSets X) (observe : Test → X → Value)
    (separates : ∀ x y, (∀ test, observe test x = observe test y) → x = y)
    (converges : (Horizon → Value) → Value → Prop)
    (limitUnique : ∀ {f a b}, converges f a → converges f b → a = b)
    (constantLimit : ∀ a, converges (fun _ => a) a)
    (profile : Test → Value) :
    reference.null (StatisticalBasin (fun test x _ => observe test x) converges profile) := by
  classical
  by_cases inhabited : ∃ x, StatisticalBasin (fun test x _ => observe test x) converges profile x
  · obtain ⟨x, hx⟩ := inhabited
    apply reference.mono (t := fun y => y = x) _ (reference.singleton x)
    intro y hy
    apply separates y x
    intro test
    have atY := limitUnique (constantLimit (observe test y)) (hy test)
    have atX := limitUnique (constantLimit (observe test x)) (hx test)
    exact atY.trans atX.symm
  · apply reference.mono (t := fun _ => False) _ reference.empty
    intro x hx
    exact inhabited ⟨x, hx⟩

private theorem unionOfList_null
    {X : Type u} {Profile : Type v} (reference : NullSets X)
    (basin : Profile → X → Prop) (eachNull : ∀ p, reference.null (basin p))
    (profiles : List Profile) :
    reference.null (fun x => ∃ p ∈ profiles, basin p x) := by
  induction profiles with
  | nil =>
    apply reference.mono (t := fun _ => False) _ reference.empty
    rintro x ⟨p, hp, _⟩
    simp at hp
  | cons head tail ih =>
    apply reference.mono (t := fun x => basin head x ∨ ∃ p ∈ tail, basin p x) _
      (reference.union (eachNull head) ih)
    rintro x ⟨p, hp, hx⟩
    rcases List.mem_cons.mp hp with h | h
    · exact Or.inl (h ▸ hx)
    · exact Or.inr ⟨p, h, hx⟩

/-- On a nonzero, nonatomic reference space with separating observations, no
finite family of statistical basins covers the identity flow almost everywhere. -/
theorem identity_noFiniteFullBasinCover
    {X : Type u} {Test : Type v} {Value : Type w} {Horizon : Type r}
    (reference : NullSets X) (observe : Test → X → Value)
    (separates : ∀ x y, (∀ test, observe test x = observe test y) → x = y)
    (converges : (Horizon → Value) → Value → Prop)
    (limitUnique : ∀ {f a b}, converges f a → converges f b → a = b)
    (constantLimit : ∀ a, converges (fun _ => a) a)
    (profiles : List (Test → Value)) :
    ¬ CoversAlmostEverywhere reference.null
        (StatisticalBasin (fun test x _ => observe test x) converges) profiles := by
  classical
  intro covered
  apply reference.nontrivial
  have coveredNull := unionOfList_null reference _
    (identityBasin_null reference observe separates converges limitUnique constantLimit) profiles
  apply reference.mono _ (reference.union coveredNull covered)
  intro x _
  exact Classical.em _

private theorem labelEventuallyAbsent
    {Profile : Type u} (label : Nat → Profile)
    (distinct : ∀ {m n}, label m = label n → m = n) (profiles : List Profile) :
    ∃ cutoff, ∀ n, cutoff ≤ n → label n ∉ profiles := by
  classical
  induction profiles with
  | nil => exact ⟨0, by simp⟩
  | cons head tail ih =>
    obtain ⟨cutoff, olderAbsent⟩ := ih
    by_cases headIsLabel : ∃ k, label k = head
    · obtain ⟨k, hk⟩ := headIsLabel
      refine ⟨max cutoff (k + 1), ?_⟩
      intro n hn hmem
      have hcut : cutoff ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
      have hkn : k + 1 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
      rcases List.mem_cons.mp hmem with h | h
      · have same := distinct (h.trans hk.symm)
        omega
      · exact olderAbsent n hcut h
    · refine ⟨cutoff, ?_⟩
      intro n hn hmem
      rcases List.mem_cons.mp hmem with h | h
      · exact headIsLabel ⟨n, h⟩
      · exact olderAbsent n hn h

/-- Countably many distinct statistical profiles whose basins have positive
reference volume preclude an almost-everywhere cover by any finite family. -/
theorem infinitelyManyPositiveBasins_noFiniteFullBasinCover
    {X : Type u} {Profile : Type v}
    (null : (X → Prop) → Prop)
    (nullMono : ∀ {s t : X → Prop}, (∀ x, s x → t x) → null t → null s)
    (basin : Profile → X → Prop)
    (unique : ∀ {p q x}, basin p x → basin q x → p = q)
    (label : Nat → Profile) (distinct : ∀ {m n}, label m = label n → m = n)
    (positive : ∀ n, ¬ null (basin (label n))) (profiles : List Profile) :
    ¬ CoversAlmostEverywhere null basin profiles := by
  obtain ⟨n, absent⟩ := labelEventuallyAbsent label distinct profiles
  intro covered
  apply positive n
  apply nullMono _ covered
  intro x hx hcover
  obtain ⟨p, hp, hpx⟩ := hcover
  apply absent n (Nat.le_refl n)
  rwa [unique hx hpx]

/-- Specialization of the finite-cover obstruction to basins defined by
convergence of all test averages. -/
theorem infinitelyManyStatisticalBasins_noFiniteFullBasinCover
    {X : Type u} {Test : Type v} {Value : Type w} {Horizon : Type r}
    (null : (X → Prop) → Prop)
    (nullMono : ∀ {s t : X → Prop}, (∀ x, s x → t x) → null t → null s)
    (average : Test → X → Horizon → Value)
    (converges : (Horizon → Value) → Value → Prop)
    (limitUnique : ∀ {f a b}, converges f a → converges f b → a = b)
    (label : Nat → Test → Value) (distinct : ∀ {m n}, label m = label n → m = n)
    (positive : ∀ n, ¬ null (StatisticalBasin average converges (label n)))
    (profiles : List (Test → Value)) :
    ¬ CoversAlmostEverywhere null (StatisticalBasin average converges) profiles :=
  infinitelyManyPositiveBasins_noFiniteFullBasinCover null nullMono
    (StatisticalBasin average converges) (statisticalBasins_disjoint average converges limitUnique)
    label distinct positive profiles

end Palis

#print axioms Palis.identityBasin_null
#print axioms Palis.identity_noFiniteFullBasinCover
#print axioms Palis.infinitelyManyStatisticalBasins_noFiniteFullBasinCover

namespace Palis

open Filter MeasureTheory Set
open scoped Topology

section IdentityFlow

variable {X : Type*}

variable [MeasurableSpace X] in

private def measureNullSets (volume : Measure X) [NoAtoms volume]
    (positiveVolume : volume Set.univ ≠ 0) : NullSets X where
  null region := volume {x | region x} = 0
  mono := fun subset nullLarger => measure_mono_null (fun _ hx => subset _ hx) nullLarger
  empty := measure_empty
  union := measure_union_null
  singleton := measure_singleton
  nontrivial := positiveVolume

variable [MetricSpace X]

/-- The identity flow has a constant path at every initial point. -/
def identityFlow (_ : ℝ) (x : X) : X := x

/-- The statistical basin is defined using the actual continuous-time integral. -/
def identityFlowBasin (profile : C(X, ℝ) → ℝ) (x : X) : Prop :=
  ∀ test : C(X, ℝ), Tendsto
    (fun horizon => ((∫ time in (0 : ℝ)..horizon, test (identityFlow time x)) / horizon))
    atTop (𝓝 (profile test))

private theorem identityFlowBasin_eq_constantBasin (profile : C(X, ℝ) → ℝ) (x : X) :
    identityFlowBasin profile x ↔ StatisticalBasin
      (fun (test : C(X, ℝ)) y (_ : ℝ) => test y)
      (fun (f : ℝ → ℝ) a => Tendsto f atTop (𝓝 a)) profile x := by
  apply forall_congr'
  intro test
  apply tendsto_congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with horizon h
  simp [identityFlow, intervalIntegral.integral_const, mul_div_cancel_left₀, ne_of_gt h]

private theorem continuousRealTests_separatePoints (x y : X)
    (same : ∀ test : C(X, ℝ), test x = test y) : x = y := by
  let test : C(X, ℝ) := ⟨fun z => dist z y, continuous_id.dist continuous_const⟩
  have h := same test
  change dist x y = dist y y at h
  simpa using h

variable [MeasurableSpace X]

/-- Every statistical basin of the continuous-time identity flow has zero
volume. This applies in particular to probability-measure integral profiles. -/
theorem identityFlowBasin_measure_zero (volume : Measure X) [NoAtoms volume]
    (positiveVolume : volume Set.univ ≠ 0) (profile : C(X, ℝ) → ℝ) :
    volume {x | identityFlowBasin profile x} = 0 := by
  have h := identityBasin_null (measureNullSets volume positiveVolume) (fun test x => test x)
    continuousRealTests_separatePoints (fun (f : ℝ → ℝ) a => Tendsto f atTop (𝓝 a))
    (fun h₁ h₂ => tendsto_nhds_unique h₁ h₂) (fun _ => tendsto_const_nhds) profile
  change volume {x | StatisticalBasin
    (fun (test : C(X, ℝ)) y (_ : ℝ) => test y)
    (fun (f : ℝ → ℝ) a => Tendsto f atTop (𝓝 a)) profile x} = 0 at h
  simpa only [← identityFlowBasin_eq_constantBasin] using h

/-- No finite family of continuous-time statistical basins of the identity
flow covers almost every point of a nonzero atomless reference measure. -/
theorem identityFlow_noFiniteFullBasinCover (volume : Measure X) [NoAtoms volume]
    (positiveVolume : volume Set.univ ≠ 0) (profiles : List (C(X, ℝ) → ℝ)) :
    volume {x | ¬ ∃ profile ∈ profiles, identityFlowBasin profile x} ≠ 0 := by
  have h := identity_noFiniteFullBasinCover (measureNullSets volume positiveVolume) (fun test x => test x)
    continuousRealTests_separatePoints (fun (f : ℝ → ℝ) a => Tendsto f atTop (𝓝 a))
    (fun h₁ h₂ => tendsto_nhds_unique h₁ h₂) (fun _ => tendsto_const_nhds) profiles
  change volume {x | ¬ ∃ profile ∈ profiles, StatisticalBasin
    (fun (test : C(X, ℝ)) y (_ : ℝ) => test y)
    (fun (f : ℝ → ℝ) a => Tendsto f atTop (𝓝 a)) profile x} ≠ 0 at h
  simpa only [← identityFlowBasin_eq_constantBasin] using h


/-- The profile of a measure is its expectation against each continuous test. -/
noncomputable def measureProfile (target : Measure X) (test : C(X, ℝ)) : ℝ :=
  ∫ x, test x ∂target

/-- The actual statistical basin of a target measure under the identity flow. -/
def identityMeasureBasin (target : Measure X) (x : X) : Prop :=
  identityFlowBasin (measureProfile target) x

/-- A finite list of target measures cannot have full basin volume. This holds
for arbitrary measures, hence for finite lists of invariant probabilities. -/
theorem identityFlow_noFiniteFullMeasureBasinCover (volume : Measure X) [NoAtoms volume]
    (positiveVolume : volume Set.univ ≠ 0) (targets : List (Measure X)) :
    volume {x | ¬ ∃ target ∈ targets, identityMeasureBasin target x} ≠ 0 := by
  intro covered
  apply identityFlow_noFiniteFullBasinCover volume positiveVolume (targets.map measureProfile)
  apply measure_mono_null _ covered
  intro x hx hxCovered
  obtain ⟨target, htarget, hbasin⟩ := hxCovered
  exact hx ⟨measureProfile target, List.mem_map.mpr ⟨target, htarget, rfl⟩, hbasin⟩

end IdentityFlow

/-- Concrete compact, boundaryless counterexample to the universal statement.
The circle is ℝ/ℤ, and the reference is its normalized arc-length measure. -/
theorem unitCircle_identityFlow_noFiniteFullMeasureBasinCover
    (targets : List (Measure UnitAddCircle)) :
    (volume : Measure UnitAddCircle) {x | ¬ ∃ target ∈ targets, identityMeasureBasin target x} ≠ 0 := by
  letI : NoAtoms (volume : Measure UnitAddCircle) :=
    ⟨fun x => by
      rw [← Metric.closedBall_zero, AddCircle.volume_closedBall]
      simp⟩
  exact identityFlow_noFiniteFullMeasureBasinCover volume (by simp) targets

end Palis

#print axioms Palis.identityFlowBasin_measure_zero
#print axioms Palis.identityFlow_noFiniteFullBasinCover
#print axioms Palis.unitCircle_identityFlow_noFiniteFullMeasureBasinCover
