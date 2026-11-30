import HohnAlign
import HohnCompact
import HohnWord

namespace HohnGraph

/-- Keeping the first m moves of a longer simple shared-triple path. -/
def SharedPath.truncate {m n : ℕ} (P : SharedPath n) (hm : m ≤ n) : SharedPath m where
  vertex := P.vertex
  valid j hj := P.valid j (hj.trans hm)
  distinct a b hab hb := P.distinct a b hab (hb.trans hm)
  adjacent j hj := P.adjacent j (hj.trans_le hm)

/-- Uniform bound on the number of quadruples in any simple path in Hohn's
graph. Three entries may be matched in any order, with multiplicities. -/
theorem bounded_sphere_chains : ∃ B : ℕ, ∀ n : ℕ, SharedPath n → n+1 ≤ B := by
  classical
  have fail : ¬ ∀ n, Nonempty (SharedPath n) := by
    intro hs
    obtain ⟨w,hw,hr⟩ := word_from_encoded_paths (fun n => (hs n).map SharedPath.encode)
    exact word_impossible w hw hr
  push_neg at fail
  obtain ⟨B,hB⟩ := fail
  refine ⟨B,fun n P => ?_⟩
  by_contra! large
  have short := P.truncate (show B≤n by omega)
  exact hB.false short

#print axioms bounded_sphere_chains
end HohnGraph
