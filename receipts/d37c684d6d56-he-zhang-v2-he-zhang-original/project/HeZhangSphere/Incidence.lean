import HeZhangSphere.Cells
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace HeZhang.FacialMap.Sphere
open Matrix
open scoped BigOperators Matrix
variable {V E F K : Type} [Fintype V] [Fintype E] [Fintype F] [Field K]
  [DecidableEq V] [DecidableEq F]

def incidence (src dst : E → V) : Matrix E V K := fun e v =>
  (if src e = v then 1 else 0) - (if dst e = v then 1 else 0)

theorem incidence_apply (src dst : E → V) (p : V → K) (e : E) :
    ((incidence src dst).mulVecLin p) e = p (src e) - p (dst e) := by
  classical
  simp [mulVecLin_apply,mulVec,dotProduct,incidence,sub_mul,Finset.sum_sub_distrib,ite_mul]

theorem kernel_dimension [Nonempty V] (src dst : E → V)
    (connected : ∀ p : V → K, (∀ e, p (src e) = p (dst e)) → ∀ x y, p x = p y) :
    Module.finrank K (LinearMap.ker (incidence (K := K) src dst).mulVecLin) ≤ 1 := by
  classical
  let T := (incidence (K := K) src dst).mulVecLin
  let v := Classical.arbitrary V
  let eval : LinearMap.ker T →ₗ[K] K := (LinearMap.proj v).comp (LinearMap.ker T).subtype
  have inj : Function.Injective eval := by
    apply (LinearMap.ker_eq_bot.mp _)
    apply LinearMap.ker_eq_bot'.mpr
    intro p hp
    have hz := LinearMap.mem_ker.mp p.property
    have he (e) := congrFun hz e
    have same := connected p (fun e => sub_eq_zero.mp (by simpa [T,incidence_apply] using he e))
    apply Subtype.ext
    funext x
    exact (same x v).trans hp
  simpa using LinearMap.finrank_le_finrank_of_injective inj

/-- For a spherical cell count the two connected incidence matrices leave
no homology in the middle, once the boundary of a boundary vanishes. -/
theorem exact_of_euler [Nonempty V] [Nonempty F] (u v : E → V) (f g : E → F)
    (primal : ∀ p : V → K, (∀ e, p (u e) = p (v e)) → ∀ x y, p x = p y)
    (dual : ∀ p : F → K, (∀ e, p (f e) = p (g e)) → ∀ x y, p x = p y)
    (chain : LinearMap.range (incidence (K := K) u v).mulVecLin ≤
      LinearMap.ker (incidence (K := K) f g)ᵀ.mulVecLin)
    (euler : Fintype.card V + Fintype.card F = Fintype.card E + 2) :
    LinearMap.range (incidence (K := K) u v).mulVecLin =
      LinearMap.ker (incidence (K := K) f g)ᵀ.mulVecLin := by
  let A := incidence (K := K) u v
  let B := incidence (K := K) f g
  have a := A.mulVecLin.finrank_range_add_finrank_ker
  have b := B.mulVecLin.finrank_range_add_finrank_ker
  have t := Bᵀ.mulVecLin.finrank_range_add_finrank_ker
  have tr : Module.finrank K (LinearMap.range Bᵀ.mulVecLin) =
      Module.finrank K (LinearMap.range B.mulVecLin) := Matrix.rank_transpose B
  have ak := kernel_dimension u v primal
  have bk := kernel_dimension f g dual
  change Module.finrank K (LinearMap.ker A.mulVecLin) ≤ 1 at ak
  change Module.finrank K (LinearMap.ker B.mulVecLin) ≤ 1 at bk
  simp only [Module.finrank_pi] at a b t
  apply Submodule.eq_of_le_of_finrank_le chain
  change Module.finrank K (LinearMap.ker Bᵀ.mulVecLin) ≤ Module.finrank K (LinearMap.range A.mulVecLin)
  omega

end HeZhang.FacialMap.Sphere
