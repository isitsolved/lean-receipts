import HohnBridge
import HohnGeometry

namespace HohnGraph
open Finset Filter Topology HohnChains

theorem seeds_orthogonal_to_boundary (w : ℕ → Fin 4) (realize : ArbitraryRealizations w)
    (z : Fin 4 → ℝ) (ns : ℕ → ℕ)
    (conv : ∀ i k : Fin 4, Tendsto (fun n => direction (frame w (ns n) i) k) atTop (𝓝 (z k)))
    (threshold : ℕ) :
    ∃ r : Radii, SourceValid r ∧ (∀ i, threshold < r i) ∧
      (∑ k, (curvature r k:ℝ)*z k)=0 := by
  let F (n : ℕ) (i : Fin 4) : FrameSpace := fun j => (frame w n i j:ℚ)
  obtain ⟨N,hit⟩ := finite_hitting_subspace F
  let A (i : Fin N) := F i
  obtain ⟨M,kill⟩ := large_seeds_annihilate A
  obtain ⟨r,large,valid,vals⟩ := realize N (max M threshold)
  have hseed : SourceValid (r 0) := valid 0 (lt_of_lt_of_le (by decide : 0<1) (le_max_left _ _))
  refine ⟨r 0,hseed,fun i => lt_of_le_of_lt (le_max_right _ _) (large i),?_⟩
  have ann := kill (fun i : Fin N => r i) (r 0)
    (fun i => (valid i (lt_of_lt_of_le i.isLt (le_max_right _ _))).primitive)
    (fun i t => vals i i.isLt t) (fun i => lt_of_le_of_lt (le_max_left _ _) (large i))
  apply projective_limit_annihilates F N hit ns
    (fun n i => ((time (frame w (ns n) i):ℝ))⁻¹) z (curvature (r 0)) _ ann
  intro i k
  simpa [direction,F,div_eq_mul_inv,mul_comm] using conv i k

#print axioms seeds_orthogonal_to_boundary
end HohnGraph
