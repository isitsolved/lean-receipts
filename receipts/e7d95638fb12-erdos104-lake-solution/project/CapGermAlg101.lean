import CapSeedField101
import Mathlib.Algebra.AlgebraicCard

namespace CapGermAlg101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapLift101 Polynomial Classical

abbrev Label := {x : ℝ // IsAlgebraic ℚ x}
instance : Countable Label := Algebraic.countable ℚ ℝ

def embed : ℝ →+* G where
  toFun x := ((fun _ : Key => x) : G)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem rat (r : ℚ) : embed (algebraMap ℚ ℝ r) = algebraMap ℚ G r :=
  map_ratCast embed r

def inc : ℝ →ₐ[ℚ] G := ⟨embed,rat⟩

theorem eval (f : Key → ℝ) (p : ℚ[X]) :
    (aeval (f:G)) p = ((fun l => (aeval (f l)) p) : G) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add,hp,hq]
    rfl
  | monomial n a =>
    simp only [aeval_monomial,←rat]
    rw [←Germ.coe_pow]
    rfl

theorem fixed {s : Set ℝ} (hs : s.Finite) {f : Key → ℝ}
    (hf : ∀ᶠ l in (U:Filter Key), f l∈s) : ∃ a∈s, (f:G)=embed a := by
  induction s,hs using Set.Finite.induction_on with
  | empty => obtain ⟨l,hl⟩ := hf.exists; exact False.elim hl
  | @insert a s _ _ ih =>
    simp only [Set.mem_insert_iff] at hf
    rcases Ultrafilter.eventually_or.mp hf with h|h
    · exact ⟨a,Set.mem_insert _ _,coe_iff.mpr h⟩
    obtain ⟨b,hb,he⟩ := ih h
    exact ⟨b,Set.mem_insert_of_mem _ hb,he⟩

theorem visible (x : G) : IsAlgebraic ℚ x ↔ ∃ a : Label,x=embed a := by
  constructor
  · refine Germ.inductionOn x ?_
    rintro f ⟨p,hp,hf⟩
    rw [eval] at hf
    have h : ∀ᶠ l in (U:Filter Key),f l∈p.rootSet ℝ :=
      (coe_iff.mp (show ((fun l => (aeval (f l)) p) : G)=((fun _ : Key => (0:ℝ)):G) from hf)).mono
        (fun _ hl => mem_rootSet.mpr ⟨hp,hl⟩)
    obtain ⟨a,ha,he⟩ := fixed (p.rootSet_finite ℝ) h
    exact ⟨⟨a,p,mem_rootSet.mp ha⟩,he⟩
  rintro ⟨a,rfl⟩
  exact IsAlgebraic.algHom inc a.2

theorem visible_K {K : IntermediateField ℚ G} (x : K) :
    IsAlgebraic ℚ x ↔ ∃ a : Label,(x:G)=embed a := by
  rw [←visible]
  constructor
  · exact fun h => IsAlgebraic.algHom K.val h
  rintro ⟨p,hp,hx⟩
  refine ⟨p,hp,K.val.injective ?_⟩
  change K.val (aeval x p)=K.val 0
  rw [map_zero]
  exact (aeval_algHom_apply K.val x p).symm.trans hx

theorem constant {f : Key → ℝ} (a : ℝ) :
    (f:G)=embed a ↔ ∀ᶠ l in (U:Filter Key),f l=a := coe_iff

theorem unique {x : G} {a b : Label} (ha : x=embed a) (hb : x=embed b) :
    a=b := Subtype.ext (embed.injective (ha.symm.trans hb))

end
end CapGermAlg101

#print axioms CapGermAlg101.eval
#print axioms CapGermAlg101.fixed
#print axioms CapGermAlg101.visible
#print axioms CapGermAlg101.visible_K
#print axioms CapGermAlg101.constant
#print axioms CapGermAlg101.unique
