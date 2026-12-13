import M0Sheet104
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.Order.Filter.FilterProduct

/-!
# M0: finite real tuple of germs to one ordinary real primitive chart
Private draft. No claim of elaboration; no hypothesis about a global order embedding.
-/

open Filter
open scoped Topology IntermediateField.algebraAdjoinAdjoin

noncomputable section
namespace Erdos104M0.RealLift

variable {A J : Type}

/-- The input ideal records *all* rational polynomial equalities. The same
ideal at a chosen nearby point is what preserves independent pairs. -/
def ZeroAt {F : Type} [Field F] [CharZero F] (a : A → F) (p : Params A) : Prop :=
  MvPolynomial.aeval a p = 0

theorem same_zero {F W : Type} [Field F] [Field W] [CharZero F] [CharZero W]
    (e : F →+* W) (a : A → F) (p : Params A) :
    ZeroAt (e ∘ a) p ↔ ZeroAt a p := by
  have h : e (MvPolynomial.aeval a p) = MvPolynomial.aeval (e ∘ a) p := by
    rw [MvPolynomial.map_aeval,
      show e.comp (algebraMap ℚ F) = algebraMap ℚ W from Subsingleton.elim _ _,
      MvPolynomial.aeval_eq_eval₂Hom]
    rfl
  unfold ZeroAt
  rw [← h]
  exact ⟨fun hz => e.injective (hz.trans (map_zero e).symm), fun hz => by rw [hz, map_zero]⟩

/-- Entirely in terms of polynomial data, not a hidden collection of chart
hypotheses. A rationally generic point need not be the given old point. -/
def Patch (zero : Params A → Prop) (old : A → ℝ) (gate : Set (A → ℝ)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (s : Set (ι → ℝ)) (t₀ t₁ : ι → ℝ)
      (P : Polynomial (Params ι)) (ψ : (ι → ℝ) → ℝ)
      (N : A → Polynomial (Params ι)) (D : A → Params ι) (y : (ι → ℝ) → A → ℝ),
    IsOpen s ∧ (∃ r : ℝ, 0 < r ∧ s = Metric.ball t₀ r) ∧
    t₀ ∈ s ∧ t₁ ∈ s ∧ AlgebraicIndependent ℚ t₁ ∧ y t₀ = old ∧
    (∀ t ∈ s, AnalyticAt ℝ ψ t ∧ run P (t, ψ t) = 0 ∧
      run P.derivative (t, ψ t) ≠ 0 ∧ y t ∈ gate ∧
      (∀ i, value t (D i) ≠ 0 ∧ y t i = run (N i) (t, ψ t) / value t (D i) ∧
        AnalyticAt ℝ (fun x => y x i) t) ∧
      (∀ p, zero p → ZeroAt (y t) p)) ∧
    ∀ p, ZeroAt (y t₁) p ↔ zero p

theorem Sheet.patch_out [Fintype A] {ι K E : Type} [Fintype ι] [Field K] [Field E] [CharZero E]
    [Algebra K E] [Algebra (Params ι) K] [IsFractionRing (Params ι) K]
    {b : PowerBasis K E} {a : A → E} {old : A → ℝ} {gate : Set (A → ℝ)}
    {c : ∀ i, Coordinate (Params ι) b (a i)} (s : Sheet c old gate) :
    Patch (ZeroAt a) old gate := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp s.op s.base s.mem
  obtain ⟨t₁, ⟨_, ht⟩, hi, e, _, _, hy⟩ := s.nearby (Metric.ball_mem_nhds s.base hr)
  refine ⟨ι, inferInstance, Metric.ball s.base r, s.base, t₁, (primitive (Params ι) b).num,
    s.ψ, (fun i => (c i).num), (fun i => (c i).den), chart c s.ψ,
    Metric.isOpen_ball, ⟨r, hr, rfl⟩, Metric.mem_ball_self hr, ht, hi, s.origin, ?_, ?_⟩
  · intro t hball
    have ht' := hsub hball
    obtain ⟨han, hp, hs, hd, hg⟩ := s.regular t ht'
    exact ⟨han, hp, hs, hg, fun i => ⟨hd i, rfl, analytic_chart c han i (hd i)⟩,
      fun p h => s.identity p h ht'⟩
  · intro p
    rw [hy]
    exact same_zero e a p

/-- No presentation is assumed by this consumer. Algebraic and transcendental
parts are built separately using the finite-generation hypothesis. -/
theorem from_finite [Fintype A] {E : Type} [Field E] [CharZero E] [Algebra.EssFiniteType ℚ E]
    {L : Filter J} (φ : E →+* Germ L ℝ) (a : A → E) (f : J → A → ℝ)
    (hf : ∀ i, ((fun j => f j i) : Germ L ℝ) = φ (a i)) :
    ∀ᶠ j in L, ∀ O : Set (A → ℝ), IsOpen O → f j ∈ O → Patch (ZeroAt a) (f j) O := by
  classical
  obtain ⟨s, hs, sep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField ℚ E
  let x : s → E := fun i => i.val
  let K := IntermediateField.adjoin ℚ (Set.range x)
  have : Algebra.IsSeparable K E := by
    change Algebra.IsSeparable (IntermediateField.adjoin ℚ (Set.range ((↑) : s → E))) E
    convert! sep <;> simp
  have : Algebra.EssFiniteType K E := Algebra.EssFiniteType.of_comp ℚ K E
  have : Module.Finite K E := by
    apply Algebra.finite_of_essFiniteType_of_isAlgebraic
  let e : Params s ≃+* Algebra.adjoin ℚ (Set.range x) := hs.1.aevalEquiv.toRingEquiv
  let g : Params s →+* K :=
    (algebraMap (Algebra.adjoin ℚ (Set.range x)) K).comp e.toRingHom
  let : Algebra (Params s) K := g.toAlgebra
  have : IsFractionRing (Params s) K :=
    IsFractionRing.of_ringEquiv_left e (fun _ => rfl)
  let b := Field.powerBasisOfFiniteOfSeparable K E
  let c : ∀ i, Coordinate (Params s) b (a i) := fun i => encode (Params s) b (a i)
  filter_upwards [realize φ f hf c] with j hj
  intro O ho hg
  obtain ⟨sheet⟩ := hj O ho hg
  exact sheet.patch_out

def tuple (U : Ultrafilter J) (f : J → A → ℝ) : A → Germ (U : Filter J) ℝ :=
  fun i => ((fun j => f j i) : Germ (U : Filter J) ℝ)

/-- The field's rational ideal can be read one polynomial at a time from
the given samples. No countable intersection of large sets is asserted. -/
theorem zero_tuple (U : Ultrafilter J) (f : J → A → ℝ) (p : Params A) :
    ZeroAt (tuple U f) p ↔ ∀ᶠ j in (U : Filter J), ZeroAt (f j) p := by
  let L := (U : Filter J)
  let g : Params A →+* (J → ℝ) := RingHom.pi fun j => value (f j)
  have he : (Germ.coeRingHom L).comp g =
      (MvPolynomial.aeval (tuple U f) : Params A →ₐ[ℚ] Germ L ℝ).toRingHom := by
    apply MvPolynomial.ringHom_ext' (Subsingleton.elim _ _)
    intro i
    have he' : g (MvPolynomial.X i) = fun j => f j i := by
      funext j
      exact MvPolynomial.aeval_X (f j) i
    rw [RingHom.comp_apply, he']
    exact (MvPolynomial.aeval_X (tuple U f) i).symm
  change (MvPolynomial.aeval (tuple U f) : Params A →ₐ[ℚ] Germ L ℝ).toRingHom p = 0 ↔ _
  rw [← he]
  change ((g p : J → ℝ) : Germ L ℝ) = ((0 : J → ℝ) : Germ L ℝ) ↔ _
  exact Germ.coe_eq

/-- The two chord polynomials are one example; no independence between
different records is asked for. -/
theorem transfer_shape {B : Type} {F : Type} [Field F] [CharZero F]
    (x : A → F) (y : A → ℝ) (h : ∀ p, ZeroAt y p ↔ ZeroAt x p)
    (shape : B → Params A)
    (hi : AlgebraicIndependent ℚ (fun i => MvPolynomial.aeval x (shape i))) :
    AlgebraicIndependent ℚ (fun i => MvPolynomial.aeval y (shape i)) := by
  rw [algebraicIndependent_iff] at hi ⊢
  intro p hp
  apply hi p
  have hh := h (MvPolynomial.bind₁ shape p)
  unfold ZeroAt at hh
  rw [MvPolynomial.aeval_bind₁, MvPolynomial.aeval_bind₁] at hh
  exact hh.mp hp

/-- Direct interface for the usual "each fixed nonzero polynomial eventually
misses" input. Apply separately to every record, using the *same* y. -/
theorem surviving_shape {B : Type} (U : Ultrafilter J) (f : J → A → ℝ)
    (shape : B → Params A) (y : A → ℝ)
    (hy : ∀ p, ZeroAt y p ↔ ZeroAt (tuple U f) p)
    (miss : ∀ q : Params B, q ≠ 0 → ∀ᶠ j in (U : Filter J),
      MvPolynomial.aeval (fun i => MvPolynomial.aeval (f j) (shape i)) q ≠ 0) :
    AlgebraicIndependent ℚ (fun i => MvPolynomial.aeval y (shape i)) := by
  refine algebraicIndependent_iff.mpr ?_
  intro q hq
  by_contra hn
  have hy' : ZeroAt y (MvPolynomial.bind₁ shape q) := by
    unfold ZeroAt
    rw [MvPolynomial.aeval_bind₁]
    exact hq
  have he := (zero_tuple U f _).mp ((hy _).mp hy')
  obtain ⟨j, hmiss, hh⟩ := ((miss q hn).and he).exists
  unfold ZeroAt at hh
  rw [MvPolynomial.aeval_bind₁] at hh
  exact hmiss hh

/-- Main interface: for an arbitrary ultrafilter, and arbitrary finite tuple
of representatives, a single large set of indices needs no choice of sign
gate in advance. No implication about derivative rank is built into Patch. -/
theorem from_tuple [Fintype A] (U : Ultrafilter J) (f : J → A → ℝ) :
    ∀ᶠ j in (U : Filter J), ∀ O : Set (A → ℝ), IsOpen O → f j ∈ O →
      Patch (ZeroAt (tuple U f)) (f j) O := by
  let a := tuple U f
  let E := IntermediateField.adjoin ℚ (Set.range a)
  have : Algebra.EssFiniteType ℚ E :=
    IntermediateField.essFiniteType_iff.mpr
      (IntermediateField.fg_adjoin_of_finite (Set.finite_range a))
  let v : A → E := fun i => ⟨a i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  let φ : E →+* Germ (U : Filter J) ℝ := E.val.toRingHom
  have hz : ZeroAt (tuple U f) = ZeroAt v := by
    funext p
    exact propext (same_zero φ v p)
  rw [hz]
  exact from_finite φ v f (fun _ => rfl)

end Erdos104M0.RealLift
