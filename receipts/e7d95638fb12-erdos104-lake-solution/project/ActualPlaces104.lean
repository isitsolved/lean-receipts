import CapFFScalars101
import ValuationLayers104

/-! Source-only restoration of the actual valuation and class-name API required
by A0, G3, SignedNames and D2Strip. Use as ActualPlaces104, NOT alongside
the historical ActualPlaces104 or the A0-only fallback.
An abstract sum-valued family is not assumed to satisfy a product formula.
The actual family comes from the same Principal extension as in CapFFScalars101.
A label is an honest vertex representing its equivalence class; no finiteness
or order on the ambient vertex type is needed. -/
namespace Erdos104Valuation

open CapScaleVal101 CapVal101 Finset WithZero
open scoped Classical
noncomputable section
variable {K ι α : Type} [Field K]

abbrev functionPlaces (F : Type) [Field F] [Algebra RF F] [FiniteDimensional RF F] :=
  tower (rational ℂ) AC F

theorem functionPrincipal (F : Type) [Field F] [Algebra RF F] [FiniteDimensional RF F] :
    Principal (functionPlaces F) :=
  tower_principal (rational ℂ) AC F (rational_principal ℂ)

def cells (Z : Finset ι) (lo hi : ι → ℤ) : Finset ((_ : ι) × ℤ) :=
  Z.sigma fun p => Ico (lo p) (hi p)

def radius (U : ι → Valuation K ℤᵐ⁰) (V : Finset α) (z w : α→K) (m : ι→ℤ) (p : ι) :=
  ∑ a ∈ V ×ˢ V, (|(place (U p)).ord (z a.1 - z a.2) - m p| +
     |(place (U p)).ord (w a.1 - w a.2) + m p|)

/-- Precisely the ball-compatibility laws needed for a variable label set. -/
structure ValuationFamily (P L : Type) [AddCommGroup L] where
  value : P → L → WithTop ℤ
  zero_top : ∀ p, value p 0 = ⊤
  move : ∀ (p:P) (h:ℤ) (a b c:L), (h:WithTop ℤ) < value p (a-b) →
    ((h:WithTop ℤ) < value p (c-a) ↔ (h:WithTop ℤ) < value p (c-b))

private def ordValue (U : ι → Valuation K ℤᵐ⁰) (p:ι) (x:K) : WithTop ℤ :=
  if x=0 then ⊤ else ((place (U p)).ord x:WithTop ℤ)

private theorem ordValue_iff (U : ι → Valuation K ℤᵐ⁰) (p:ι) (h:ℤ) (x:K) :
    (h:WithTop ℤ) < ordValue U p x ↔ At (place (U p)) x (h+1) := by
  unfold At ordValue
  by_cases e:x=0
  · rw [if_pos e]
    exact ⟨fun _=>Or.inl e,fun _=>WithTop.coe_lt_top _⟩
  rw [if_neg e,WithTop.coe_lt_coe,or_iff_right e]
  omega

def toFamily (U : ι → Valuation K ℤᵐ⁰) : ValuationFamily ι K where
  value := ordValue U
  zero_top := fun _ => if_pos rfl
  move := by
    intro p h a b c g
    rw [ordValue_iff] at g
    rw [ordValue_iff,ordValue_iff]
    constructor
    · intro k
      simpa only [sub_add_sub_cancel] using k.add g
    intro k
    simpa only [sub_sub_sub_cancel_right] using k.sub g

theorem family_at_nonzero (U : ι → Valuation K ℤᵐ⁰) (p:ι) {x : K} (nx:x≠0) :
    (toFamily U).value p x = (((place (U p)).ord x):WithTop ℤ) := by
  change ordValue U p x = _
  exact if_neg nx

section Names

variable {L : Type} [AddCommGroup L]

private def pointIn (B : {s : Set α // s.Nonempty}) : α :=
  Classical.choose B.property

private theorem pointIn_mem (B : {s : Set α // s.Nonempty}) : pointIn B ∈ B.val :=
  Classical.choose_spec B.property

private theorem near_self (v : ValuationFamily ι L) (p:ι) (h:ℤ) (x:L) :
    (h:WithTop ℤ) < v.value p (x-x) := by
  rw [sub_self,v.zero_top]
  exact WithTop.coe_lt_top _

private def fiberAt (v : ValuationFamily ι L) (p:ι) (h:ℤ) (z:α→L) (i:α) :
    {s : Set α // s.Nonempty} :=
  ⟨{j | (h:WithTop ℤ) < v.value p (z j-z i)}, i, near_self v p h (z i)⟩

def valName (v : ValuationFamily ι L) (p:ι) (h:ℤ) (z:α→L) (i:α) : α :=
  pointIn (fiberAt v p h z i)

theorem valName_eq (v : ValuationFamily ι L) (p:ι) (h:ℤ) (z:α→L) (i j:α) :
    valName v p h z i = valName v p h z j ↔ (h:WithTop ℤ)<v.value p (z i-z j) := by
  constructor
  · intro e
    have a : (h:WithTop ℤ)<v.value p (z (valName v p h z i)-z i) :=
      pointIn_mem (fiberAt v p h z i)
    have b : (h:WithTop ℤ)<v.value p (z (valName v p h z j)-z j) :=
      pointIn_mem (fiberAt v p h z j)
    rw [e] at a
    exact (v.move p h _ _ _ b).mp ((v.move p h _ _ _ a).mpr (near_self v p h (z i)))
  intro e
  unfold valName
  apply congrArg pointIn
  apply Subtype.ext
  exact Set.ext fun u => v.move p h (z i) (z j) (z u) e

def placeName (v : ValuationFamily ι L) (z : α→L)
    (h : ((_ : ι) × ℤ) → ℤ) (t : (_ : ι) × ℤ) (i:α) : α :=
  valName v t.1 (h t) z i

end Names

def commonSupport (U : ι → Valuation K ℤᵐ⁰) (pr : Principal U) (V : Finset α)
    (f g : α → K) :=
  (V ×ˢ V).biUnion fun q => pr.domain (f q.1-f q.2) ∪ pr.domain (g q.1-g q.2)

theorem commonSupport_left (U : ι → Valuation K ℤᵐ⁰) (pr : Principal U) (V : Finset α)
    (f g : α → K) {i j : α} {p:ι} (hi:i∈V) (hj:j∈V)
    (hp:p∈pr.domain (f i-f j)) : p∈commonSupport U pr V f g :=
  mem_biUnion.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,mem_union_left _ hp⟩

theorem commonSupport_right (U : ι → Valuation K ℤᵐ⁰) (pr : Principal U) (V : Finset α)
    (f g : α → K) {i j : α} {p:ι} (hi:i∈V) (hj:j∈V)
    (hp:p∈pr.domain (g i-g j)) : p∈commonSupport U pr V f g :=
  mem_biUnion.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,mem_union_right _ hp⟩

theorem radius_bounds (U : ι → Valuation K ℤᵐ⁰) (V : Finset α) (z w : α→K)
    (m : ι→ℤ) (p : ι) {i j:α} (hi:i∈V) (hj:j∈V) :
    let a := (place (U p)).ord (z i-z j) - m p
    let b := (place (U p)).ord (w i-w j) + m p
    let r := radius U V z w m p;
    -r ≤ a ∧ -r ≤ -b ∧ a ≤ r ∧ -b ≤ r := by
  intro a b r
  have raw := Finset.single_le_sum (f:=fun q : α×α => |(place (U p)).ord (z q.1-z q.2) - m p| +
      |(place (U p)).ord (w q.1-w q.2) + m p|)
      (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
      (mem_product.mpr ⟨hi,hj⟩ : (i,j)∈V ×ˢ V)
  have g : |a| + |b| ≤ r := by
    dsimp only [a, b, r, radius]
    exact raw
  have x := abs_le.mp ((le_add_of_nonneg_right (abs_nonneg b)).trans g)
  have y := abs_le.mp ((le_add_of_nonneg_left (abs_nonneg a)).trans g)
  omega

end
end Erdos104Valuation
