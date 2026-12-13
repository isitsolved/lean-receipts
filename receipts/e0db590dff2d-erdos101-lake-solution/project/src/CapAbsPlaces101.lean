import CapFrontier101
import Mathlib.NumberTheory.Height.NumberField
import CapScaledPlace101

namespace CapAbsPlaces101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapLift101 CapFieldList101 CapLattice101 CapVal101 CapShortGauge101 CapScaleVal101
  NumberField Classical
variable {K : Type} [Field K] [NumberField K]

def order (v : FinitePlace K) : Place K := place (v.maximalIdeal.valuation K)

theorem unit_iff (v : FinitePlace K) {x : K} (hx : x≠0) :
    (order v).ord x=0 ↔ v x=1 := by
  rw [order,ord_zero_iff _ hx,←FinitePlace.norm_embedding_eq,FinitePlace.norm_embedding']
  exact ((NNReal.coe_eq_one).trans
    (WithZeroMulInt.toNNReal_eq_one_iff _ _
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v.maximalIdeal).ne')).symm

theorem active (v : FinitePlace K) : ∃ x : K,x≠0 ∧ 0<(order v).ord x := by
  obtain ⟨x,hx⟩ := v.maximalIdeal.valuation_exists_uniformizer K
  refine ⟨x,?_,?_⟩
  · exact (v.maximalIdeal.valuation K).ne_zero_iff.mp (by rw [hx];simp)
  rw [order,ord_place,hx,WithZero.log_exp]
  decide

theorem countable_places (K : Type) [Field K] [NumberField K] [Countable K] :
    Countable (FinitePlace K) := by
  let S (x : {x : K // x ≠ 0}) := {v : FinitePlace K | v x.val≠1}
  have hf (x) : (S x).Countable := Set.Finite.countable (FinitePlace.hasFiniteMulSupport x.2)
  have hs : (Set.univ : Set (FinitePlace K)) ⊆ ⋃ x,S x := by
    intro v _
    obtain ⟨x,hx,hv⟩ := active v
    exact Set.mem_iUnion.mpr ⟨⟨x,hx⟩,fun h => (ne_of_gt hv) ((unit_iff v hx).mpr h)⟩
  exact Set.countable_univ_iff.mp ((Set.countable_iUnion hf).mono hs)

variable [Countable K]

def serial (v : FinitePlace K) : ℕ :=
  let _ := countable_places K
  (Countable.exists_injective_nat (FinitePlace K)).choose v

theorem serial_inj (K : Type) [Field K] [NumberField K] [Countable K] :
    Function.Injective (@serial K _ _ _) := by
  let _ := countable_places K
  exact (Countable.exists_injective_nat (FinitePlace K)).choose_spec

def system (K : Type) [Field K] [NumberField K] [Countable K] (l : ℕ) (v : Place K) :=
  ∃ w : FinitePlace K,serial w=l ∧ order w=v

theorem system_active (K : Type) [Field K] [NumberField K] [Countable K] :
    ActivePlaces (system K) := by
  rintro l v ⟨w,_,rfl⟩
  exact active w

theorem system_almost (K : Type) [Field K] [NumberField K] [Countable K] :
    AlmostUnit (system K) := by
  intro x hx
  have hf : {v : FinitePlace K | v x≠1}.Finite := FinitePlace.hasFiniteMulSupport hx
  obtain ⟨m,hm⟩ := (hf.image serial).bddAbove
  filter_upwards [eventually_gt_atTop m] with l hl
  rintro v ⟨w,rfl,rfl⟩
  exact (unit_iff w hx).mpr (by_contra fun h => hl.not_ge (hm ⟨w,h,rfl⟩))

def family (k : Fields) : ℕ → Place k.val → Prop :=
  let _ := k.property
  let _ := field_countable k.val
  system k.val

theorem acts (k : Fields) : ActivePlaces (family k) := by
  let _ := k.property
  let _ := field_countable k.val
  exact system_active k.val

theorem units (k : Fields) : AlmostUnit (family k) := by
  let _ := k.property
  let _ := field_countable k.val
  exact system_almost k.val

def early (K : Type) [Field K] [NumberField K] [Countable K] (n : ℕ) :=
  serial (K:=K) ⁻¹' Set.Iio n

theorem finite_early (K : Type) [Field K] [NumberField K] [Countable K] (n : ℕ) :
    (early K n).Finite :=
  (Set.finite_Iio n).preimage (serial_inj K).injOn

def abslog (v : AbsoluteValue K ℝ) (x : K) := Real.log (v x)

omit [NumberField K] [Countable K] in
theorem abslog_add (v : AbsoluteValue K ℝ) : LogAdd (abslog v) := by
  intro x y hx hy
  rw [abslog,map_mul,Real.log_mul (v.pos hx).ne' (v.pos hy).ne']
  rfl

abbrev Out (K : Type) [Field K] [NumberField K] [Countable K] (n : ℕ) :=
  InfinitePlace K ⊕ (early K n)

theorem finite_out (K : Type) [Field K] [NumberField K] [Countable K] (n : ℕ) :
    Finite (Out K n) := by
  have := (finite_early K n).to_subtype
  infer_instance

def absolute (n : ℕ) : Out K n → AbsoluteValue K ℝ
  | .inl w => w.val
  | .inr w => w.val.val

theorem cut_sum (n : ℕ) (x : K) (hx : x≠0)
    (hl : ∀ l≥n,∀ v,system K l v → v.ord x=0) :
    ∑ᶠ v : FinitePlace K,Real.posLog (v x) =
      ∑ v∈(finite_early K n).toFinset, Real.posLog (v x) := by
  apply finsum_eq_sum_of_support_subset
  intro v hv
  apply (finite_early K n).mem_toFinset.mpr
  by_contra h
  have hv' : n≤serial v := Nat.le_of_not_gt h
  have hy := (unit_iff v hx).mp (hl (serial v) hv' _ ⟨v,rfl,rfl⟩)
  exact hv (by simp [hy])

theorem northcott (K : Type) [Field K] [NumberField K] [Countable K] (n : ℕ) :
    CapShortGauge101.Northcott (system K) n (fun v : Out K n => abslog (absolute n v)) := by
  refine ⟨fun _ => abslog_add _,?_⟩
  intro C
  let B := max (0 : ℝ) C
  let A := (finite_early K n).toFinset
  apply (finite_setOfPred_logHeight₁_le K
    ((∑ v : InfinitePlace K,(v.mult : ℝ)*B) + ∑ _v∈A,B)).subset
  rintro x ⟨hx,hl,hb⟩
  have h (v : Out K n) : Real.posLog (absolute n v x)≤B := by
    rw [Real.posLog_def]
    exact max_le_max (le_refl _) ((le_abs_self _).trans (hb v))
  change Height.logHeight₁ x≤_
  rw [NumberField.logHeight₁_eq,cut_sum n x hx hl]
  apply add_le_add
  · exact Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (h (.inl v)) (by positivity))
  exact Finset.sum_le_sum (fun v hv => h (.inr ⟨v,(finite_early K n).mem_toFinset.mp hv⟩))

def Sparse :=
  ∀ (k : Fields),∀ {V I : Type} {F : CapCanvas101.Series V I ℝ}
    {tests : ℕ → Tests I} {ν : Code} {L M : Ref → Prop} {d q b r : ℕ},
    CapChosen101.Sample ν L M d q b → CapSeedField101.Model F tests ν L M →
    ∀ (B : CapCoordinates101.Frame k.val ν L M r) (v : AbsoluteValue k.val ℝ),
      SparseCosts B.X (CapChosen101.quads ν L M d) (abslog v)

theorem special (hs : Sparse) : CapFrontier101.Special family := by
  intro k V I F t ν L M d q b r S T B n
  let _ := k.property
  let _ := field_countable k.val
  exact ⟨Out k.val n,finite_out _ n,_,northcott _ n,fun v => hs k S T B (absolute n v)⟩

theorem from_large {V I : Type} (hn : CapRank101.PositiveRoots ℝ) (ha : CapWide101.Accumulates ℝ)
    (hc : CapOrder101.Complete ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (large : ∀ n : Nat, ∃ o : CapSupply101.Original V I ℝ, n ≤ o.s.length ∧
      δ*(CapWide101.cnt ℝ o.s.length*CapWide101.cnt ℝ o.s.length) ≤ CapWide101.cnt ℝ o.lines.length)
    (curves : CapFieldSupply101.Curves) (aff : CapFieldSupply101.Affine)
    (hj : CapFrontier101.Residue family) (hs : Sparse) : False :=
  CapFrontier101.from_large hn ha hc hδ hδ' large curves aff family acts units hj (special hs)

end
end CapAbsPlaces101

#print axioms CapAbsPlaces101.unit_iff
#print axioms CapAbsPlaces101.active
#print axioms CapAbsPlaces101.countable_places
#print axioms CapAbsPlaces101.acts
#print axioms CapAbsPlaces101.units
#print axioms CapAbsPlaces101.cut_sum
#print axioms CapAbsPlaces101.northcott
#print axioms CapAbsPlaces101.special
#print axioms CapAbsPlaces101.from_large
