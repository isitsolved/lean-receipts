import HohnGeometry
import HohnSeedLimit
import HohnRigidity

namespace HohnGraph

/-- No simple symbolic reflection word supports primitive realizations
with arbitrarily large starting radii for every finite prefix. -/
theorem word_impossible (w : ℕ → Fin 4)
    (hinj : Function.Injective (frame w)) (realize : ArbitraryRealizations w) : False := by
  obtain ⟨z,ns,hsum,hsq,conv⟩ := common_boundary w hinj
  exact boundary_obstruction z hsum hsq (seeds_orthogonal_to_boundary w realize z ns conv)

#print axioms word_impossible
end HohnGraph
