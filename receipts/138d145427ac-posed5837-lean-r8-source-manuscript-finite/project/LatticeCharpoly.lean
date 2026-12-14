import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Localization.Module
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.PrincipalIdealDomain

open Polynomial Module
noncomputable section
namespace Trinomial

theorem lattice_free {K : Type*} [CommRing K] [Algebra ℚ K] (L : Subalgebra ℤ K)
    [Module.Finite ℤ L] : Module.Free ℤ L := by
  let _ : Module.IsTorsionFree ℤ K := Module.IsTorsionFree.trans ℚ
  infer_instance

attribute [local instance] lattice_free

theorem lattice_charpoly {K : Type*} [CommRing K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (L : Subalgebra ℤ K) [Module.Finite ℤ L] (hspan : Submodule.span ℚ (L : Set K) = ⊤)
    (x : L) :
    (Algebra.lmul ℤ L x).charpoly.map (Int.castRingHom ℚ) = (Algebra.lmul ℚ K (x:K)).charpoly := by
  classical
  let ι := Module.Free.ChooseBasisIndex ℤ L
  let b : Basis ι ℤ L := Module.Free.chooseBasis ℤ L
  let v : ι → K := fun i => b i
  have hli : LinearIndependent ℚ v := by
    apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
    exact b.linearIndependent.map' L.val.toLinearMap
      (LinearMap.ker_eq_bot.mpr (fun _ _ h => Subtype.ext h))
  have hex (y : L) : ∑ i, ((b.repr y i : ℤ) : ℚ) • v i = (y : K) := by
    have h := congrArg L.val.toLinearMap (b.sum_repr y)
    rw [map_sum] at h
    simp only [Int.cast_smul_eq_zsmul,map_smul] at h ⊢
    exact h
  have htop : ⊤ ≤ Submodule.span ℚ (Set.range v) := by
    rw [← hspan,Submodule.span_le]
    intro y hy
    let z : L := ⟨y,hy⟩
    change (z:K) ∈ Submodule.span ℚ (Set.range v)
    rw [← hex z]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))
  let B : Basis ι ℚ K := Basis.mk hli htop
  have hv (j : ι) : B j = v j := Basis.mk_apply hli htop j
  have hrepr (y : L) (i : ι) : B.repr (y : K) i = ((b.repr y i : ℤ) : ℚ) := by
    have he := hex y
    simp_rw [← hv] at he
    rw [← he,map_sum,Finsupp.finsetSum_apply]
    simp [map_smul,Basis.repr_self,Finsupp.single_apply]
  rw [← LinearMap.charpoly_toMatrix _ b,← LinearMap.charpoly_toMatrix _ B,← Matrix.charpoly_map]
  congr 1
  ext i j
  rw [Matrix.map_apply, LinearMap.toMatrix_apply,LinearMap.toMatrix_apply,hv]
  exact (hrepr (x*b j) i).symm

theorem adjoinRoot_charpoly_rat (f : ℚ[X]) (hf : f.Monic) :
    letI : Module.Finite ℚ (AdjoinRoot f) := hf.finite_adjoinRoot
    (Algebra.lmul ℚ (AdjoinRoot f) (AdjoinRoot.root f)).charpoly = f := by
  let _ : Module.Finite ℚ (AdjoinRoot f) := hf.finite_adjoinRoot
  let b := AdjoinRoot.powerBasis hf.ne_zero
  have e := charpoly_leftMulMatrix b
  have hg : b.gen = AdjoinRoot.root f := rfl
  rw [hg,AdjoinRoot.minpoly_root hf.ne_zero,hf.leadingCoeff,inv_one,C_1,mul_one] at e
  rw [← LinearMap.charpoly_toMatrix _ b.basis]
  exact e

theorem adjoinRoot_charpoly (A : ℤ[X]) (hA : A.Monic) :
    let f := A.map (Int.castRingHom ℚ)
    letI : Module.Finite ℚ (AdjoinRoot f) := (hA.map _).finite_adjoinRoot
    (Algebra.lmul ℚ (AdjoinRoot f) (AdjoinRoot.root f)).charpoly = f :=
  adjoinRoot_charpoly_rat _ (hA.map _)

/-- An integral lattice containing the generator computes the original monic
polynomial directly as a characteristic polynomial over the integers. -/
theorem lattice_root_charpoly (A : ℤ[X]) (hA : A.Monic)
    (L : Subalgebra ℤ (AdjoinRoot (A.map (Int.castRingHom ℚ)))) [Module.Finite ℤ L] [Module.Free ℤ L]
    (hspan : Submodule.span ℚ (L : Set (AdjoinRoot (A.map (Int.castRingHom ℚ)))) = ⊤)
    (x : L) (hx : (x : AdjoinRoot (A.map (Int.castRingHom ℚ))) =
      AdjoinRoot.root (A.map (Int.castRingHom ℚ))) :
    (Algebra.lmul ℤ L x).charpoly = A := by
  let _ : Module.Finite ℚ (AdjoinRoot (A.map (Int.castRingHom ℚ))) :=
    (hA.map _).finite_adjoinRoot
  apply Polynomial.map_injective (Int.castRingHom ℚ) (by exact Int.cast_injective)
  have hc := lattice_charpoly L hspan x
  rw [hx] at hc
  exact hc.trans (adjoinRoot_charpoly A hA)

#print axioms lattice_root_charpoly
#print axioms lattice_charpoly
#print axioms adjoinRoot_charpoly
end Trinomial
