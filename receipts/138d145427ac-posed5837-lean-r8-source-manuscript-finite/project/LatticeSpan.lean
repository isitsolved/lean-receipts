import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.LinearAlgebra.FreeModule.PID

noncomputable section
open Polynomial
namespace Trinomial

lemma spans_adjoinRoot {f : ℚ[X]} (hm : f.Monic)
    (L : Subalgebra ℤ (AdjoinRoot f)) (hx : AdjoinRoot.root f ∈ L) :
    Submodule.span ℚ (L : Set (AdjoinRoot f)) = ⊤ := by
  let b := AdjoinRoot.powerBasis' hm
  apply top_unique
  rw [← b.basis.span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  rw [b.basis_eq_pow]
  exact L.pow_mem hx _

theorem integral_lattice {f : ℚ[X]} (hm : f.Monic)
    {p e : ℕ} (T U W : AdjoinRoot f)
    (hx : IsIntegral ℤ (AdjoinRoot.root f)) (ht : IsIntegral ℤ T)
    (hu : IsIntegral ℤ U) (hw : IsIntegral ℤ W)
    (he : T^e = (p : AdjoinRoot f)*U) (hi : U*W = 1) :
    ∃ (L : Subalgebra ℤ (AdjoinRoot f)), Module.Finite ℤ L ∧ Module.Free ℤ L ∧
      Submodule.span ℚ (L : Set (AdjoinRoot f)) = ⊤ ∧
      ∃ x t u w : L, (x : AdjoinRoot f) = AdjoinRoot.root f ∧
        t^e = (p:L)*u ∧ u*w = 1 := by
  let S := ({AdjoinRoot.root f,T,U,W} : Set (AdjoinRoot f))
  let L := Algebra.adjoin ℤ S
  have hfin : S.Finite := by simp [S]
  have hall : ∀ y ∈ S, IsIntegral ℤ y := by
    simp only [S,Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro _ (rfl|rfl|rfl|rfl) <;> assumption
  have hf : Module.Finite ℤ L := Algebra.finite_adjoin_of_finite_of_isIntegral hfin hall
  have htf : Module.IsTorsionFree ℤ (AdjoinRoot f) :=
    Module.IsTorsionFree.trans (R:=ℚ)
  have htfL : Module.IsTorsionFree ℤ L :=
    Function.Injective.moduleIsTorsionFree (fun x : L => (x:AdjoinRoot f))
      Subtype.val_injective (fun _ _ => rfl)
  have hfr : Module.Free ℤ L := by infer_instance
  have mx : AdjoinRoot.root f ∈ L := Algebra.subset_adjoin (by simp [S])
  have mt : T ∈ L := Algebra.subset_adjoin (by simp [S])
  have mu : U ∈ L := Algebra.subset_adjoin (by simp [S])
  have mw : W ∈ L := Algebra.subset_adjoin (by simp [S])
  refine ⟨L,hf,hfr,spans_adjoinRoot hm L mx,⟨_,mx⟩,⟨_,mt⟩,⟨_,mu⟩,⟨_,mw⟩,rfl,?_,?_⟩
  · apply Subtype.ext
    simpa using he
  · apply Subtype.ext
    simpa using hi

#print axioms integral_lattice
end Trinomial
