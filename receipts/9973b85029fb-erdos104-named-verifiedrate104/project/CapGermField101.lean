import CapGermRank101
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/- Real window backing and change of field for the exact Atlas API.
The field homomorphism need not preserve the real order. -/
namespace CapGermField101
open Filter CapProtect101 CapVal101 CapProjectionIX101 CapGermRank101
open CapLift101 CapRef101 CapBits101 CapCanvas101 CapSquare101
open CapViewAD101 (point)
open CapAD101 (Quad)
open CapWindowIX101 (ConstantResidue)
noncomputable section
variable {I V F K ω : Type} [Field F] [Field K]
   {s : List V} {C : List Nat} {P : Nat} {E : List (Quad V)}
   {v : ω → Place K} {d : Divisors v}


theorem complete_real : CapOrder101.Complete ℝ := by
  intro P ne bd
  let S := {x | P x}
  have sn : S.Nonempty := ne
  have sb : BddAbove S := by
    obtain ⟨y,hy⟩ := bd
    exact ⟨y,fun x hx => hy x hx⟩
  exact ⟨sSup S,fun _ hx => le_csSup sb hx,fun _ h => csSup_le sn h⟩

def rel (φ : F →+* K) : CopyRel F K where
  rel x y := φ x=y
  one := map_one φ
  nz := by
    intro x y h ne
    change φ x=y at h
    intro he
    exact ne (φ.injective (h.trans (he.trans (map_zero φ).symm)))
  sub := by
    intro a b x y h g
    exact (map_sub φ a b).trans (congrArg₂ (· - ·) h g)
  mul := by
    intro a b x y h g
    exact (map_mul φ a b).trans (congrArg₂ (· * ·) h g)

def extend (φ : F →+* K) (X : V → XYZ → F) (a : V) (j : XYZ) := φ (X a j)

theorem frame_map (φ : F →+* K) {X : V → XYZ → F} (h : FrameGraph s E X) :
    FrameGraph s E (extend φ X) :=
  (rel φ).frame (fun _ he => he.symm.trans (map_zero φ)) h (fun _ _ _ => rfl)

theorem keep_map (φ : F →+* K) (X : V → XYZ → F) (P : ℕ) :
    Keeps P s X (extend φ X) :=
  Keeps.copy (rel φ) (fun _ _ _ => rfl) P

theorem walk_map (φ : F →+* K) {X : V → XYZ → F} {a b : V} {z : F} {t}
    (h : Walk X E a b z t) : Walk (extend φ X) E a b (φ z) t := by
  induction h with
  | nil => rw [map_one]; exact .nil _
  | @cons a b c f r t z e s he hac hbc hrel _ ih =>
    rw [map_mul]
    refine .cons (s:=φ t) he hac hbc ?_ ih
    intro j
    unfold extend
    rw [hrel,map_add,map_mul,map_mul]


variable {M L : ℕ}

/-- The chosen sublist and scalar-gain statement refer to the
original field F. Different finite windows may use different
real witnesses Y. -/
theorem backed_map (k : Scalars d ℝ) (res : ConstantResidue d)
    (hM : 0<M) (hL : 0<L)
    (curves : ∀ P, 2≤P → ∃ N, CurveTail ℝ V P N)
    (aff : PhysicalAffine ℝ V) :
    ∃ P n₀ : ℕ, 2≤P ∧ ∀ {F : Type} [Field F] (φ : F →+* K)
      (s : List V) E (X : V → XYZ → F),
      n₀ ≤ s.length → FrameGraph s E X → s.length^2 ≤ M*E.length →
      (∃ Y : V → XYZ → ℝ, FrameGraph s E Y ∧ ThinLines s Y ∧ Keeps P s Y X) →
      ∃ A : List (Quad V), A.Sublist E ∧ L*(E.length-A.length) ≤ E.length ∧
        ∀ {a : V} {z : F} {t}, Walk X A a a z t → IsScalar k (φ z) := by
  obtain ⟨P,n₀,hP,run⟩ := backed k complete_real res hM hL curves aff
  refine ⟨P,n₀,hP,?_⟩
  rintro F inst φ s E X hn hg den ⟨Y,gy,thin,keep⟩
  obtain ⟨A,sub,loss,cycles⟩ := run s E (extend φ X) hn (frame_map φ hg) den
    ⟨Y,gy,thin,keep.trans (keep_map φ X P)⟩
  exact ⟨A,sub,loss,fun h => cycles (walk_map φ h)⟩

theorem atlas_cycles (k : Scalars d ℝ) (res : ConstantResidue d)
    (hM : 0<M) (hL : 0<L)
    (curves : ∀ P, 2≤P → ∃ N, CurveTail ℝ Ref P N)
    (aff : PhysicalAffine ℝ Ref) :
    ∃ n₀ : ℕ, ∀ {A B : Type} {ser : Series A B ℝ} {tests : ℕ → Tests B} {ν : Code}
      (T : Atlas ser tests ν) (K₀ : IntermediateField ℚ G) (φ : K₀ →+* K)
      (s : List Ref) E (X Y : Ref → K₀),
      n₀ ≤ s.length → FrameGraph s E (point X Y) → s.length^2 ≤ M*E.length →
      (∀ a∈s, (X a : G)=T.X a) → (∀ a∈s, (Y a : G)=T.Y a) →
      (∀ᶠ l in (U : Filter Key),
        let W := point (fun a => T.rawX a l) (fun a => T.rawY a l)
        FrameGraph s E W ∧ ThinLines s W) →
      ∃ A : List (Quad Ref), A.Sublist E ∧ L*(E.length-A.length) ≤ E.length ∧
        ∀ {a : Ref} {z : K₀} {t}, Walk (point X Y) A a a z t → IsScalar k (φ z) := by
  obtain ⟨P,n₀,_,run⟩ := backed_map k res hM hL curves aff
  refine ⟨n₀,?_⟩
  intro A B ser tests ν T K₀ φ s E X Y hn graph den hx hy raw
  obtain ⟨l,⟨g,thin⟩,keep⟩ := (raw.and (atlas_keeps T K₀ hx hy P)).exists
  exact run φ s E _ hn graph den ⟨_,g,thin,keep⟩

end
end CapGermField101
#print axioms CapGermField101.complete_real
#print axioms CapGermField101.walk_map
#print axioms CapGermField101.frame_map
#print axioms CapGermField101.backed_map
#print axioms CapGermField101.atlas_cycles
