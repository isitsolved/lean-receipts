import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Physics.Quantum.Occupation
import Physics.Spinor.Weyl

section
/-! The actual completed Weyl Cauchy space acts in global occupation
coordinates. A countable eigenmode labelling is sufficient: unused
natural-number labels are simply set to zero. -/

namespace FieldTheory.Vacuum.WeylOccupation

open WeylBasis ConcreteWeyl GlobalOccupation
open scoped lp

noncomputable section

/-- One injective enumeration, with no need to assert every natural label
is used or to prove a formula for its degeneracy. -/
def label : Mode ↪ ℕ := ⟨Encodable.encode, Encodable.encode_injective⟩

private theorem extend_map {ι : Type*} (e : ι ↪ ℕ) {α β : Type*} [Zero α] [Zero β]
    (f : ι → α) (g : α → β) (hg : g 0 = 0) :
    (fun i => g (Function.extend e f 0 i)) = Function.extend e (g ∘ f) 0 := by
  funext j
  by_cases h : ∃ k, e k = j
  · obtain ⟨k,rfl⟩ := h
    rw [e.injective.extend_apply, e.injective.extend_apply]
    rfl
  · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]
    exact hg

/-- Zero extension from a countable label set to the global occupation
numbering. -/
def zeroExtend {ι : Type*} (e : ι ↪ ℕ) (f : ℓ²(ι, ℂ)) : ModeSpace :=
  ⟨Function.extend e f 0, by
    apply memℓp_gen
    rw [extend_map e f (fun z : ℂ => ‖z‖ ^ (2 : ENNReal).toReal) (by norm_num)]
    exact (summable_extend_zero e.injective).mpr ((lp.memℓp f).summable (by norm_num))⟩

theorem zeroExtend_norm {ι : Type*} (e : ι ↪ ℕ) (f : ℓ²(ι, ℂ)) :
    ‖zeroExtend e f‖ = ‖f‖ := by
  have hh := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (zeroExtend e f)
  rw [show (fun i => ‖(zeroExtend e f) i‖ ^ (2 : ENNReal).toReal) =
      Function.extend e (fun k => ‖f k‖ ^ (2 : ENNReal).toReal) 0 from
      extend_map e f (fun z : ℂ => ‖z‖ ^ (2 : ENNReal).toReal) (by norm_num),
    tsum_extend_zero e.injective, ← lp.norm_rpow_eq_tsum (p := 2) (by norm_num) f] at hh
  have ht : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
  simp only [ht, Real.rpow_two] at hh
  nlinarith [norm_nonneg (zeroExtend e f), norm_nonneg f]

def zeroExtendLinear {ι : Type*} (e : ι ↪ ℕ) : ℓ²(ι, ℂ) →ₗᵢ[ℂ] ModeSpace where
  toFun := zeroExtend e
  map_add' f g := by
    apply lp.ext
    funext j
    change Function.extend e (⇑(f+g)) 0 j = Function.extend e f 0 j + Function.extend e g 0 j
    by_cases h : ∃ k, e k = j
    · obtain ⟨k,rfl⟩ := h
      simp only [e.injective.extend_apply, lp.coeFn_add, Pi.add_apply]
    · simp only [Function.extend_apply' _ _ _ h, Pi.zero_apply, add_zero]
  map_smul' c f := by
    apply lp.ext
    funext j
    change Function.extend e (⇑(c • f)) 0 j = c • Function.extend e f 0 j
    by_cases h : ∃ k, e k = j
    · obtain ⟨k,rfl⟩ := h
      simp only [e.injective.extend_apply, lp.coeFn_smul, Pi.smul_apply]
    · simp only [Function.extend_apply' _ _ _ h, Pi.zero_apply, smul_zero]
  norm_map' := zeroExtend_norm e

theorem zeroExtend_single {ι : Type*} [DecidableEq ι] (e : ι ↪ ℕ) (k : ι) (c : ℂ) :
    zeroExtendLinear e (lp.single 2 k c) = lp.single 2 (e k) c := by
  apply lp.ext
  funext j
  change Function.extend e (⇑(lp.single 2 k c)) 0 j = _
  by_cases h : ∃ i, e i = j
  · obtain ⟨i,rfl⟩ := h
    rw [e.injective.extend_apply, lp.single_apply, lp.single_apply]
    simp [Pi.single_apply, e.injective.eq_iff]
  · rw [Function.extend_apply' _ _ _ h, lp.single_apply]
    have hn : e k ≠ j := fun he => h ⟨k,he⟩
    simp [Ne.symm hn]

/-- The sign comes from the actual Weyl frequency, not from an independent
choice on the completed Cauchy space. -/
def modePositive (n : ℕ) : Bool := by
  classical
  exact if h : ∃ k, label k = n then decide (0 < omega h.choose) else false

theorem modePositive_label (k : Mode) : modePositive (label k) = decide (0 < omega k) := by
  have h : ∃ i, label i = label k := ⟨k,rfl⟩
  simp only [modePositive, dite_eq_left h]
  rw [label.injective h.choose_spec]

/-- Transport the occupation field to the completed physical Cauchy space
using the basis obtained by diagonalizing the actual Weyl generator. -/
def physicalField : FullSpinor →L[ℂ] Operators :=
  (completedField modePositive).comp
    ((zeroExtendLinear label).toContinuousLinearMap.comp completedBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap)

theorem physicalField_basis (k : Mode) :
    physicalField (completedBasis k) = signedMode modePositive (label k) := by
  classical
  change completedField modePositive (zeroExtendLinear label (completedBasis.repr (completedBasis k))) = _
  rw [completedBasis.repr_self, zeroExtend_single, completedField_single, one_smul]

/-- The completed phase evolution uses precisely these spatial frequencies. -/
def physicalEvolution (t : ℝ) : FullSpinor ≃ₗᵢ[ℂ] FullSpinor :=
  completedBasis.repr.trans ((Evolution.unitary omega t).trans completedBasis.repr.symm)

theorem physicalEvolution_mode (t : ℝ) (k : Mode) :
    physicalEvolution t (completedBasis k) = Evolution.phase (omega k) t • completedBasis k := by
  classical
  apply completedBasis.repr.injective
  have hf : completedBasis.repr (physicalEvolution t (completedBasis k)) =
      Evolution.act omega t (completedBasis.repr (completedBasis k)) :=
    completedBasis.repr.apply_symm_apply _
  rw [hf, map_smul, completedBasis.repr_self]
  apply lp.ext
  funext j
  rw [Evolution.act_apply]
  change Evolution.phase (omega j) t * (lp.single (E := fun _ : Mode => ℂ) 2 k (1 : ℂ)) j =
    Evolution.phase (omega k) t * (lp.single (E := fun _ : Mode => ℂ) 2 k (1 : ℂ)) j
  by_cases hj : j = k
  · subst j; rfl
  · simp [lp.single_apply, Pi.single_eq_of_ne hj]

def modeOperator (k : Mode) : Operators := physicalField (completedBasis k)

/-- The actual Weyl field algebra is the norm closure in the bounded
operators of the star algebra generated by the Cauchy modes. -/
def algebraicModes : StarSubalgebra ℂ Operators :=
  StarAlgebra.adjoin ℂ (Set.range (letter modeOperator))

def fieldAlgebra : StarSubalgebra ℂ Operators := algebraicModes.topologicalClosure

abbrev FieldAlgebra := ↥fieldAlgebra

instance fieldAlgebra_closed : IsClosed (fieldAlgebra : Set Operators) :=
  algebraicModes.isClosed_topologicalClosure

instance : CStarAlgebra FieldAlgebra := StarSubalgebra.cstarAlgebra fieldAlgebra

local instance : IsScalarTower ℝ Operators Operators where
  smul_assoc r a b := by
    apply ContinuousLinearMap.ext
    intro x
    rfl

local instance : SMulCommClass ℝ Operators Operators where
  smul_comm r a b := by
    apply ContinuousLinearMap.ext
    intro x
    change r • a (b x) = a (r • b x)
    exact (a.map_smul_of_tower r (b x)).symm

local instance : NonUnitalContinuousFunctionalCalculus ℂ Operators IsStarNormal :=
  (IsStarNormal.instNonUnitalContinuousFunctionalCalculus (A := Operators)).toNonUnitalContinuousFunctionalCalculus

local instance : NonUnitalContinuousFunctionalCalculus ℝ Operators IsSelfAdjoint :=
  IsSelfAdjoint.instNonUnitalContinuousFunctionalCalculus (A := Operators)

local instance : StarModule ℝ Operators where
  star_smul r A := by
    change star ((r : ℂ) • A) = (r : ℂ) • star A
    rw [star_smul]
    simp

instance : StarOrderedRing FieldAlgebra :=
  Subtype.starOrderedRing (𝕜 := ℂ) fieldAlgebra

def algebraMode (k : Mode) : FieldAlgebra :=
  ⟨modeOperator k, algebraicModes.le_topologicalClosure
    (StarAlgebra.subset_adjoin ℂ _ ⟨(false,k),rfl⟩)⟩

theorem modeOperator_exchange : FermionExchange modeOperator := by
  intro l m
  rcases l with ⟨b,i⟩
  rcases m with ⟨c,j⟩
  let g : Bool × Mode → Bool × ℕ := fun q => (q.1, label q.2)
  have hh := signedMode_exchange modePositive (g (b,i)) (g (c,j))
  have he (b : Bool) (i : Mode) : letter modeOperator (b,i) =
      letter (signedMode modePositive) (g (b,i)) := by
    simp only [letter,modeOperator,g,physicalField_basis]
  rw [he, he]
  simpa only [g,label.injective.eq_iff] using hh

private theorem letter_coe (q : Bool × Mode) :
    ((letter algebraMode q : FieldAlgebra) : Operators) = letter modeOperator q := by
  rcases q with ⟨b,i⟩
  cases b <;> rfl

theorem algebraMode_exchange : FermionExchange algebraMode := by
  intro l m
  apply Subtype.ext
  have hh := modeOperator_exchange l m
  simp only [AddMemClass.coe_add, MulMemClass.coe_mul, letter_coe]
  split_ifs with h
  · exact hh.trans (by simp [h])
  · exact hh.trans (by simp [h])

private theorem prod_of_letters (l : List Operators)
    (hl : ∀ x ∈ l, x ∈ Set.range (letter modeOperator)) :
    l.prod ∈ Set.range (word modeOperator) := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨q,hq⟩ := hl x (by simp)
    obtain ⟨qs,hqs⟩ := ih (fun y hy => hl y (by simp [hy]))
    exact ⟨q::qs, by simp only [word,List.prod_cons,hq,hqs]⟩

private theorem algebraicModes_span :
    algebraicModes.toSubalgebra.toSubmodule ≤ Submodule.span ℂ (Set.range (word modeOperator)) := by
  have hstar : star (Set.range (letter modeOperator)) ⊆ Set.range (letter modeOperator) := by
    intro x hx
    obtain ⟨⟨b,i⟩,he⟩ := Set.mem_star.mp hx
    refine ⟨(!b,i), ?_⟩
    rw [← star_star x, ← he]
    cases b <;> simp [letter]
  rw [algebraicModes, StarAlgebra.adjoin_toSubalgebra, Set.union_eq_left.mpr hstar,
    Algebra.adjoin_eq_span]
  apply Submodule.span_mono
  intro x hx
  obtain ⟨l,hl,rfl⟩ := Submonoid.exists_list_of_mem_closure hx
  exact prod_of_letters l hl

private theorem word_coe (l : List (Bool × Mode)) :
    ((word algebraMode l : FieldAlgebra) : Operators) = word modeOperator l := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [word,word]
    change ((letter algebraMode q : FieldAlgebra) : Operators) * ((word algebraMode l : FieldAlgebra) : Operators) = _
    rw [ih]
    rcases q with ⟨b,i⟩
    cases b <;> rfl

theorem mode_words_dense : Dense (↑(Submodule.span ℂ (Set.range (word algebraMode))) : Set FieldAlgebra) := by
  intro x
  rw [closure_subtype]
  apply closure_mono ?_ x.property
  intro y hy
  have hs := algebraicModes_span hy
  let f := fieldAlgebra.subtype.toAlgHom.toLinearMap
  have hmap : ⇑f '' (Set.range (word algebraMode)) = Set.range (word modeOperator) := by
    ext z
    constructor
    · rintro ⟨_,⟨l,rfl⟩,rfl⟩
      exact ⟨l,(word_coe l).symm⟩
    · rintro ⟨l,rfl⟩
      exact ⟨word algebraMode l,⟨l,rfl⟩,word_coe l⟩
  rw [← hmap, ← Submodule.map_span] at hs
  exact hs

/-- All completed test vectors act in the same norm-closed field
algebra, not merely the individually labelled modes. -/
theorem physicalField_mem (f : FullSpinor) : physicalField f ∈ fieldAlgebra := by
  have hc : IsClosed {v : FullSpinor | physicalField v ∈ fieldAlgebra} :=
    fieldAlgebra_closed.preimage physicalField.continuous
  have hs : (↑(Submodule.span ℂ (Set.range completedBasis)) : Set FullSpinor) ⊆
      {v : FullSpinor | physicalField v ∈ fieldAlgebra} := by
    change Submodule.span ℂ (Set.range completedBasis) ≤
      fieldAlgebra.toSubalgebra.toSubmodule.comap physicalField.toLinearMap
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact (algebraMode k).property
  have hd : Dense (↑(Submodule.span ℂ (Set.range completedBasis)) : Set FullSpinor) := by
    simpa only [HilbertBasis.coe_mk, completedBasis] using fullMode_dense
  have hh := closure_minimal hs hc (hd f)
  exact hh

def completedWeylState : State FieldAlgebra :=
  Universal.pullback fieldAlgebra.subtype vacuumState

theorem completed_weyl_determination :
    ∃! φ : State FieldAlgebra, φ 1 = 1 ∧ ∀ k,
      φ (algebraMode k * star (algebraMode k)) = if 0 < omega k then 1 else 0 := by
  have h := Universal.signed_determination_of_representation
    (fun k => decide (0 < omega k)) algebraMode algebraMode_exchange mode_words_dense
    fieldAlgebra.subtype vacuumState vacuumState_one (by
      intro k
      change vacuumState (physicalField (completedBasis k) * star (physicalField (completedBasis k))) =
        if decide (0 < omega k) then 1 else 0
      rw [physicalField_basis, signed_reading, modePositive_label])
  simpa using h

end
end FieldTheory.Vacuum.WeylOccupation
end

section
/-! The de Sitter mode phases act by conjugating the actual occupation
representation. The same conjugation preserves the norm-closed field algebra. -/

namespace FieldTheory.Vacuum.FieldEvolution

open FieldTheory.Vacuum.WeylOccupation FieldTheory.Vacuum.GlobalOccupation FieldTheory.Vacuum.WeylBasis FieldTheory.Vacuum.ConcreteWeyl
open scoped lp BigOperators

noncomputable section

def slotFrequency (i : ℕ) : ℝ := by
  classical
  exact if h : ∃ k, label k = i then
    if modePositive i then -omega h.choose else omega h.choose
    else 0

private theorem slot_frequency_label (k : Mode) :
    slotFrequency (label k) = if modePositive (label k) then -omega k else omega k := by
  have h : ∃ j, label j = label k := ⟨k,rfl⟩
  simp only [slotFrequency, dite_eq_left h]
  rw [label.injective h.choose_spec]

def occupancyFrequency (s : Finset ℕ) : ℝ :=
  ∑ i ∈ s, slotFrequency i

def occupationUnitary (t : ℝ) : Occupation ≃ₗᵢ[ℂ] Occupation :=
  Evolution.unitary occupancyFrequency t

def ambient (t : ℝ) : Operators ≃⋆ₐ[ℂ] Operators :=
  (occupationUnitary t).conjStarAlgEquiv

private theorem phase_sub (x y t : ℝ) :
    Evolution.phase x t * Evolution.phase y (-t) = Evolution.phase (x-y) t := by
  unfold Evolution.phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem occupancy_diff (i : ℕ) (s : Finset ℕ) :
    occupancyFrequency s - occupancyFrequency (toggle i s) =
      if i ∈ s then slotFrequency i else -slotFrequency i := by
  by_cases h : i ∈ s
  · simp only [toggle, h, ite_true, occupancyFrequency]
    have e := Finset.sum_erase_add s slotFrequency h
    linarith
  · simp [toggle,h,occupancyFrequency,Finset.sum_insert]

private theorem ambient_ladder (t : ℝ) (i : ℕ) (b : Bool) :
    ambient t (ladder i b) =
      Evolution.phase (if b then slotFrequency i else -slotFrequency i) t • ladder i b := by
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext
  funext s
  rw [ambient, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  change Evolution.phase (occupancyFrequency s) t *
      (ladder i b (Evolution.act occupancyFrequency (-t) f)) s =
    Evolution.phase (if b then slotFrequency i else -slotFrequency i) t * (ladder i b f) s
  simp only [ladder_apply, Evolution.act_apply]
  by_cases h : i ∈ s <;> cases b
  all_goals simp only [weight,h,decide_true,decide_false,Bool.false_eq_true,Bool.true_eq_false,
    ite_true,ite_false,zero_mul,mul_zero]
  all_goals
    rw [show ∀ a w q x : ℂ, a * (w * (q * x)) = (a*q)*(w*x) by intro a w q x; ring]
    rw [phase_sub, occupancy_diff]
    simp [h]

/-- Conjugation on the actual bounded mode operator has exactly its
one-particle frequency, including the particle/hole sign. -/
theorem ambient_mode (t : ℝ) (k : Mode) :
    ambient t (modeOperator k) = Evolution.phase (omega k) t • modeOperator k := by
  unfold modeOperator
  rw [physicalField_basis]
  unfold signedMode
  rw [ambient_ladder, slot_frequency_label]
  cases modePositive (label k) <;> simp

private theorem ambient_inverse (t : ℝ) : (ambient t).symm = ambient (-t) := by
  have hw : (occupationUnitary t).symm = occupationUnitary (-t) := by
    apply LinearIsometryEquiv.ext
    intro z
    rfl
  rw [ambient, ambient, LinearIsometryEquiv.symm_conjStarAlgEquiv, hw]

private theorem ambient_continuous (t : ℝ) : Continuous (ambient t) :=
  (occupationUnitary t).toContinuousLinearEquiv.conjContinuousAlgEquiv.continuous

private theorem preserves (t : ℝ) {A : Operators} (hA : A ∈ fieldAlgebra) :
    ambient t A ∈ fieldAlgebra := by
  let T := fieldAlgebra.comap (ambient t).toStarAlgHom
  have hgen : algebraicModes ≤ T := by
    apply StarAlgebra.adjoin_le
    rintro _ ⟨⟨b,k⟩,rfl⟩
    change ambient t (letter modeOperator (b,k)) ∈ fieldAlgebra
    cases b
    · change ambient t (modeOperator k) ∈ fieldAlgebra
      rw [ambient_mode]
      exact fieldAlgebra.smul_mem (algebraMode k).property _
    · change ambient t (star (modeOperator k)) ∈ fieldAlgebra
      rw [map_star, ambient_mode]
      exact star_mem (fieldAlgebra.smul_mem (algebraMode k).property _)
  exact StarSubalgebra.topologicalClosure_minimal hgen
    (fieldAlgebra_closed.preimage (ambient_continuous t)) hA

/-- A genuine star automorphism of the concrete Weyl C*-algebra,
with reverse time as inverse. -/
def fieldEvolution (t : ℝ) : FieldAlgebra ≃⋆ₐ[ℂ] FieldAlgebra :=
  StarAlgEquiv.ofAlgEquiv
    { toFun x := ⟨ambient t x, preserves t x.property⟩
      invFun x := ⟨ambient (-t) x, preserves (-t) x.property⟩
      left_inv x := by apply Subtype.ext; change ambient (-t) (ambient t x) = x
                       rw [← ambient_inverse, StarAlgEquiv.symm_apply_apply]
      right_inv x := by apply Subtype.ext; change ambient t (ambient (-t) x) = x
                        rw [← ambient_inverse, StarAlgEquiv.apply_symm_apply]
      map_mul' x y := Subtype.ext (map_mul (ambient t) (x : Operators) (y : Operators))
      map_add' x y := Subtype.ext (map_add (ambient t) (x : Operators) (y : Operators))
      commutes' c := Subtype.ext ((ambient t).toAlgEquiv.commutes c) }
    (fun x => Subtype.ext (map_star (ambient t) (x : Operators)))

theorem fieldEvolution_mode (t : ℝ) (k : Mode) :
    fieldEvolution t (algebraMode k) = Evolution.phase (omega k) t • algebraMode k :=
  Subtype.ext (ambient_mode t k)

private theorem occupation_time_add (t s : ℝ) :
    occupationUnitary (t+s) = (occupationUnitary s).trans (occupationUnitary t) := by
  apply LinearIsometryEquiv.ext
  intro f
  exact Evolution.act_add occupancyFrequency t s f

theorem fieldEvolution_add (t s : ℝ) (A : FieldAlgebra) :
    fieldEvolution (t+s) A = fieldEvolution t (fieldEvolution s A) := by
  apply Subtype.ext
  change ambient (t+s) (A : Operators) = ambient t (ambient s (A : Operators))
  simp only [ambient, occupation_time_add, LinearIsometryEquiv.conjStarAlgEquiv_trans,
    StarAlgEquiv.trans_apply]

private theorem occupation_fixes_vacuum (t : ℝ) : occupationUnitary t vacuum = vacuum := by
  apply lp.ext
  funext s
  change Evolution.phase (occupancyFrequency s) t * vacuum s = vacuum s
  by_cases h : s = ∅
  · subst s
    simp [occupancyFrequency, Evolution.phase]
  · simp [vacuum, lp.single_apply, Pi.single_eq_of_ne h]

/-- The concrete vacuum state is invariant under the same implemented
time evolution, with no additional state-existence input. -/
theorem fieldEvolution_preserves_vacuum (t : ℝ) (A : FieldAlgebra) :
    completedWeylState (fieldEvolution t A) = completedWeylState A := by
  change vacuumState (ambient t (A : Operators)) = vacuumState (A : Operators)
  have hv : (occupationUnitary t).symm vacuum = vacuum := by
    apply (occupationUnitary t).injective
    rw [LinearIsometryEquiv.apply_symm_apply, occupation_fixes_vacuum]
  rw [vacuumState_apply, vacuumState_apply, ambient,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hv]
  calc
    _ = inner ℂ (occupationUnitary t vacuum) (occupationUnitary t ((A : Operators) vacuum)) := by
      rw [occupation_fixes_vacuum]
    _ = _ := (occupationUnitary t).inner_map_map _ _

/-- The phase automorphism implements the actual Cauchy evolution for
every completed spinor test, not merely for basis modes. -/
theorem implements_physicalEvolution (t : ℝ) (f : FullSpinor) :
    (fieldEvolution t ⟨physicalField f,physicalField_mem f⟩ : Operators) =
      physicalField (physicalEvolution t f) := by
  let C : Operators →L[ℂ] Operators :=
    ⟨(ambient t).toAlgEquiv.toLinearEquiv.toLinearMap,ambient_continuous t⟩
  let U := (physicalEvolution t).toContinuousLinearEquiv.toContinuousLinearMap
  have h : C.comp physicalField = physicalField.comp U := by
    have hd : Dense (↑(Submodule.span ℂ (Set.range completedBasis)) : Set FullSpinor) := by
      simpa only [HilbertBasis.coe_mk, completedBasis] using fullMode_dense
    apply ContinuousLinearMap.ext_on hd
    rintro _ ⟨k,rfl⟩
    change ambient t (modeOperator k) = physicalField (physicalEvolution t (completedBasis k))
    rw [ambient_mode, physicalEvolution_mode, map_smul]
    rfl
  exact DFunLike.congr_fun h f

end
end FieldTheory.Vacuum.FieldEvolution
end

section
/-! The manuscript reads the field on any vector in a single signed mode.
The normalized-mode theorem and linearity already determine these readings. -/
namespace FieldTheory.Vacuum.ModeReadings

open WeylOccupation WeylBasis ConcreteWeyl GlobalOccupation FieldEvolution
open scoped ComplexOrder
noncomputable section

def field (f : FullSpinor) : FieldAlgebra :=
  ⟨physicalField f, physicalField_mem f⟩

theorem field_mode (k : Mode) : field (completedBasis k) = algebraMode k := rfl

theorem field_smul (z : ℂ) (f : FullSpinor) : field (z • f) = z • field f := by
  apply Subtype.ext
  exact map_smul physicalField z f

theorem scaled_reading (φ : State FieldAlgebra) (k : Mode) (z : ℂ) :
    φ (field (z • completedBasis k) * star (field (z • completedBasis k))) =
      (‖z • completedBasis k‖ ^ 2 : ℝ) * φ (algebraMode k * star (algebraMode k)) := by
  have hn : ‖completedBasis k‖ = 1 := by
    rw [completedBasis_apply]
    exact orthonormal_fullMode.norm_eq_one k
  rw [field_smul, field_mode, star_smul, smul_mul_assoc, mul_smul_comm,
    smul_smul, map_smul, norm_smul, hn, mul_one, smul_eq_mul]
  rw [← Complex.normSq_eq_norm_sq]
  exact congrArg (fun x : ℂ => x * φ (algebraMode k * star (algebraMode k)))
    (Complex.mul_conj z)

theorem normalized_iff_scaled (φ : State FieldAlgebra) :
    (∀ k, φ (algebraMode k * star (algebraMode k)) = if 0 < omega k then 1 else 0) ↔
    (∀ k (z : ℂ), φ (field (z • completedBasis k) * star (field (z • completedBasis k))) =
      if 0 < omega k then ((‖z • completedBasis k‖ ^ 2 : ℝ) : ℂ) else 0) := by
  constructor
  · intro h k z
    rw [scaled_reading, h]
    split_ifs <;> simp
  · intro h k
    have hn : ‖completedBasis k‖ = 1 := by
      rw [completedBasis_apply]
      exact orthonormal_fullMode.norm_eq_one k
    simpa [field_mode, hn] using h k (1 : ℂ)

theorem completed_signed_determination :
    ∃! φ : State FieldAlgebra, φ 1 = 1 ∧
      ∀ k (z : ℂ), φ (field (z • completedBasis k) * star (field (z • completedBasis k))) =
        if 0 < omega k then ((‖z • completedBasis k‖ ^ 2 : ℝ) : ℂ) else 0 := by
  simpa only [← normalized_iff_scaled] using completed_weyl_determination

/-- The signed readings select the very state preserved by the physical
Cauchy automorphism. This uses the same completed field algebra throughout. -/
theorem signed_vacuum_fixed :
    ∃! φ : State FieldAlgebra,
      (φ 1 = 1 ∧ ∀ k (z : ℂ),
        φ (field (z • completedBasis k) * star (field (z • completedBasis k))) =
          if 0 < omega k then ((‖z • completedBasis k‖ ^ 2 : ℝ) : ℂ) else 0) ∧
      ∀ t A, φ (fieldEvolution t A) = φ A := by
  have h1 : completedWeylState 1 = 1 := vacuumState_one
  have hr : ∀ k, completedWeylState (algebraMode k * star (algebraMode k)) =
      if 0 < omega k then 1 else 0 := by
    intro k
    change vacuumState (physicalField (completedBasis k) *
      star (physicalField (completedBasis k))) = _
    rw [physicalField_basis, signed_reading, modePositive_label]
    split_ifs <;> simp_all
  have h := And.intro h1 ((normalized_iff_scaled completedWeylState).mp hr)
  obtain ⟨u, _, hu⟩ := completed_signed_determination
  refine ⟨completedWeylState, ⟨h, fieldEvolution_preserves_vacuum⟩, ?_⟩
  intro φ hφ
  exact (hu φ hφ.1).trans (hu _ h).symm

end
end FieldTheory.Vacuum.ModeReadings
end

section
/-! Canonical anticommutation on the actual full Cauchy space; normalized fields give projections. -/
namespace Observables.SmearedCAR
open FieldTheory.Vacuum FieldTheory.Vacuum.GlobalOccupation FieldTheory.Vacuum.WeylOccupation
open FieldTheory.Vacuum.ModeReadings FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.WeylBasis
open scoped ComplexOrder
noncomputable section

private theorem of_basis {P : FullSpinor → Prop} (hclosed : IsClosed {x | P x}) (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x+y)) (hs : ∀ (c : ℂ) x, P x → P (c • x))
    (hm : ∀ k, P (completedBasis k)) (u : FullSpinor) : P u := by
  classical
  apply hclosed.mem_of_tendsto (completedBasis.hasSum_repr u)
  apply Filter.Eventually.of_forall
  intro s
  change P (∑ k ∈ s, (completedBasis.repr u k) • completedBasis k)
  induction s using Finset.induction_on with
  | empty => simpa using hz
  | insert i s hi h => rw [Finset.sum_insert hi]; exact ha _ _ (hs _ _ (hm i)) h

private def bracket (a b : Operators) := a*b+b*a

private theorem left_add (a b c : Operators) :
    bracket (a+b) c = bracket a c + bracket b c := by
  dsimp [bracket]; rw [add_mul, mul_add]; abel

private theorem right_add (a b c : Operators) :
    bracket a (b+c) = bracket a b + bracket a c := by
  dsimp [bracket]; rw [add_mul, mul_add]; abel

private theorem left_smul (z : ℂ) (a b : Operators) :
    bracket (z • a) b = z • bracket a b := by
  dsimp [bracket]; rw [smul_mul_assoc,mul_smul_comm,smul_add]

private theorem right_smul (z : ℂ) (a b : Operators) :
    bracket a (z • b) = z • bracket a b := by
  dsimp [bracket]; rw [smul_mul_assoc,mul_smul_comm,smul_add]

set_option maxHeartbeats 1200000 in
private theorem car (u v : FullSpinor) :
    bracket (physicalField u) (star (physicalField v)) = inner ℂ v u • (1 : Operators) ∧
    bracket (physicalField u) (physicalField v) = 0 := by
  revert u
  apply of_basis (P := fun v => ∀ u,
    bracket (physicalField u) (star (physicalField v)) = inner ℂ v u • (1 : Operators) ∧
    bracket (physicalField u) (physicalField v) = 0) _ _ _ _ _ v
  · rw [show {v : FullSpinor | ∀ u, bracket (physicalField u) (star (physicalField v)) = inner ℂ v u • (1 : Operators) ∧ bracket (physicalField u) (physicalField v) = 0} = ⋂ (u : FullSpinor), {v | bracket (physicalField u) (star (physicalField v)) = inner ℂ v u • (1 : Operators) ∧ bracket (physicalField u) (physicalField v) = 0} by ext x; simp]
    apply isClosed_iInter (f := fun u => {v |
      bracket (physicalField u) (star (physicalField v)) = inner ℂ v u • (1 : Operators) ∧
      bracket (physicalField u) (physicalField v) = 0})
    intro u
    have hf : Continuous (fun v : FullSpinor => physicalField v) := physicalField.continuous
    have hs : Continuous (fun v : FullSpinor => star (physicalField v)) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := Occupation) (F := Occupation)).continuous.comp hf
    apply IsClosed.inter
    · apply isClosed_eq
      · exact (continuous_const.mul hs).add (hs.mul continuous_const)
      · fun_prop
    · apply isClosed_eq
      · exact (continuous_const.mul hf).add (hf.mul continuous_const)
      · exact continuous_const
  · intro u; simp [bracket,star_zero Operators,zero_smul ℂ (1 : Operators)]
  · intro x y hx hy u
    rw [map_add, star_add (physicalField x) (physicalField y), right_add, right_add, (hx u).1,(hy u).1,(hx u).2,(hy u).2,
      inner_add_left,add_smul _ _ (1 : Operators)]
    simp
  · intro c x hx u
    rw [map_smul,star_smul,right_smul,right_smul,(hx u).1,(hx u).2,inner_smul_left,
      smul_smul]
    exact ⟨rfl, show c • (0 : Operators) = 0 by ext f; change c • (0 : ℂ) = 0; exact smul_zero c⟩
  · intro j
    apply of_basis (P := fun u =>
      bracket (physicalField u) (star (physicalField (completedBasis j))) =
        inner ℂ (completedBasis j) u • (1 : Operators) ∧
      bracket (physicalField u) (physicalField (completedBasis j)) = 0)
    · apply IsClosed.inter <;> apply isClosed_eq <;> (try dsimp only [bracket]) <;> fun_prop
    · simp [bracket,zero_smul ℂ (1 : Operators)]
    · intro x y hx hy
      rw [map_add,left_add,left_add,hx.1,hy.1,hx.2,hy.2,inner_add_right,add_smul _ _ (1 : Operators)]; simp
    · intro c x hx
      rw [map_smul,left_smul,left_smul,hx.1,hx.2,inner_smul_right,smul_smul]; exact ⟨rfl, show c • (0 : Operators) = 0 by ext f; change c • (0 : ℂ) = 0; exact smul_zero c⟩
    · intro i
      have hm := modeOperator_exchange (false,i) (true,j)
      have hp := modeOperator_exchange (false,i) (false,j)
      rw [orthonormal_iff_ite.mp completedBasis.orthonormal]
      by_cases he : i = j
      · subst j
        constructor
        · simpa [bracket,letter,modeOperator] using hm
        · simpa [bracket,letter,modeOperator] using hp
      · constructor
        · simpa [bracket,letter,modeOperator,he,Ne.symm he, zero_smul ℂ (1 : Operators)] using hm
        · simpa [bracket,letter,modeOperator] using hp

/-- The mixed CAR for any two actual Cauchy data (not merely individual eigenmodes). -/
theorem mixed (u v : FullSpinor) :
    field u * star (field v) + star (field v) * field u = inner ℂ v u • (1 : FieldAlgebra) := by
  apply Subtype.ext
  exact (car u v).1

/-- The like-field anticommutator vanishes on every two arbitrary Cauchy data. -/
theorem ordinary (u v : FullSpinor) : field u * field v + field v * field u = 0 := by
  apply Subtype.ext
  exact (car u v).2

theorem nilpotent (u : FullSpinor) : field u * field u = 0 := by
  have h := ordinary u u
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

theorem normalized_projection (u : FullSpinor) (hn : ‖u‖ = 1) :
    IsStarProjection (field u * star (field u)) := by
  let a := field u
  have hs : a * star a + star a * a = 1 := by
    simpa [a,inner_self_eq_norm_sq_to_K,hn] using mixed u u
  have hrev : star a * a = 1 - a * star a := by rw [← hs]; abel
  have hnil : a*a = 0 := nilpotent u
  apply isStarProjection_iff'.mpr
  constructor
  · calc
      (a * star a) * (a * star a) = (a * (star a * a)) * star a := by simp only [mul_assoc]
      _ = (a - (a * a) * star a) * star a := by rw [hrev,mul_sub,mul_one,mul_assoc]
      _ = a * star a := by rw [hnil,zero_mul,sub_zero]
  · simp

theorem normalized_probability (u : FullSpinor) (hn : ‖u‖ = 1) :
    0 ≤ completedWeylState (field u * star (field u)) ∧
    completedWeylState (field u * star (field u)) ≤ 1 := by
  have hp := normalized_projection u hn
  exact ⟨completedWeylState.map_nonneg hp.nonneg,
    (completedWeylState.monotone hp.le_one).trans_eq vacuumState_one⟩

end
end Observables.SmearedCAR

namespace Observables.SignedOccupation
open FieldTheory.Vacuum FieldTheory.Vacuum.GlobalOccupation FieldTheory.Vacuum.WeylOccupation
open FieldTheory.Vacuum.ModeReadings FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.WeylBasis
open scoped ComplexOrder
noncomputable section

theorem off_diagonal (p : ℕ → Bool) {i j : ℕ} (hne : i ≠ j) :
    vacuumState (signedMode p i * star (signedMode p j)) = 0 := by
  unfold signedMode
  rw [ladder_adjoint, vacuumState_apply]
  change inner ℂ (lp.single 2 (∅ : Finset ℕ) (1:ℂ))
    (ladder i _ (ladder j _ vacuum)) = 0
  rw [lp.inner_single_left,ladder_apply,ladder_apply]
  have hmem : i ∈ toggle j (toggle i ∅) :=
    (mem_toggle_other hne _).mpr ((mem_toggle_self i _).mpr (Finset.notMem_empty _))
  have hn : toggle j (toggle i ∅) ≠ ∅ := fun e => by simp [e] at hmem
  simp [vacuum, lp.single_apply,Pi.single_eq_of_ne hn]

theorem signed_covariance (k l : Mode) :
    completedWeylState (field (completedBasis k) * star (field (completedBasis l))) =
      if k = l ∧ 0 < omega k then 1 else 0 := by
  change vacuumState (physicalField (completedBasis k) * star (physicalField (completedBasis l))) = _
  rw [physicalField_basis,physicalField_basis]
  by_cases h : k = l
  · subst l
    rw [signed_reading, modePositive_label]
    simp
  · rw [off_diagonal _ (fun e => h (label.injective e))]
    simp [h]

theorem finite_superposition (s : Finset Mode) (z : Mode → ℂ) :
    let u := ∑ k ∈ s, z k • completedBasis k
    completedWeylState (field u * star (field u)) =
      ∑ k ∈ s, if 0 < omega k then ((‖z k‖ ^ 2 : ℝ) : ℂ) else (0 : ℂ) := by
  classical
  dsimp only
  let a (k : Mode) : Operators := physicalField (completedBasis k)
  let b (k : Mode) : Operators := z k • a k
  have hsum : physicalField (∑ i ∈ s, z i • completedBasis i) = ∑ i ∈ s, b i := by
    rw [map_sum]; simp only [b,a,map_smul]
  have hstar : star (∑ i ∈ s, b i) = ∑ i ∈ s, star (b i) := star_sum s b
  have hGram (k j : Mode) : vacuumState (b k * star (b j)) =
      z k * star (z j) * (if k = j ∧ 0 < omega k then 1 else 0) := by
    dsimp only [b]
    rw [star_smul,smul_mul_assoc,mul_smul_comm,smul_smul,map_smul,smul_eq_mul]
    have hh := signed_covariance k j
    change vacuumState (a k * star (a j)) = _ at hh
    rw [hh]
  change vacuumState (physicalField _ * star (physicalField _)) = _
  rw [hsum,hstar]
  simp_rw [Finset.sum_mul,Finset.mul_sum,map_sum,hGram]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_eq_single_of_mem k hk]
  · by_cases hω : 0 < omega k
    · simpa [hω] using Complex.mul_conj' (z k)
    · simp [hω]
  · intro j hj hjk
    simp [Ne.symm hjk]

/-- Occupation is a continuous quadratic reading on the actual completed spinor data. -/
theorem continuous_reading :
    Continuous (fun u : FullSpinor => completedWeylState (field u * star (field u))) := by
  change Continuous (fun u : FullSpinor => inner ℂ vacuum
    ((physicalField u * star (physicalField u)) vacuum))
  fun_prop (disch := exact physicalField.continuous)

/-- Spectral sign probability for an arbitrary Cauchy superposition, not just for eigenmodes. -/
theorem completed_hasSum (u : FullSpinor) :
    HasSum (fun k => if 0 < omega k then ((‖completedBasis.repr u k‖ ^ 2 : ℝ) : ℂ) else 0)
      (completedWeylState (field u * star (field u))) := by
  have h := (continuous_reading.tendsto u).comp (completedBasis.hasSum_repr u)
  change Filter.Tendsto (fun s : Finset Mode => ∑ k ∈ s, _) Filter.atTop _
  change Filter.Tendsto (fun s : Finset Mode =>
    completedWeylState (field (∑ k ∈ s, completedBasis.repr u k • completedBasis k) *
      star (field (∑ k ∈ s, completedBasis.repr u k • completedBasis k)))) Filter.atTop _ at h
  simpa only [finite_superposition] using h

theorem completed_reading (u : FullSpinor) :
    completedWeylState (field u * star (field u)) =
      ∑' k, if 0 < omega k then ((‖completedBasis.repr u k‖ ^ 2 : ℝ) : ℂ) else 0 :=
  (completed_hasSum u).tsum_eq.symm

end
end Observables.SignedOccupation
end
