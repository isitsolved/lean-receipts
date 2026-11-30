import HohnPaths
import HohnFinite
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Discrete

namespace HohnGraph

open Filter
open scoped Topology

private theorem frame_initial_segment {w v : ℕ → Fin 4} {k : ℕ}
    (h : ∀ i < k, w i = v i) : frame w k = frame v k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [frame,frame,h k (Nat.lt_succ_self _),ih (fun i hi => h i (by omega))]

private theorem word_limit (P : ∀ n, EncodedPath n) :
    ∃ w : ℕ → Fin 4, ∀ N K : ℕ, ∃ q, K ≤ q ∧ N ≤ q ∧
      ∀ j ≤ N, frame (P q).word j = frame w j := by
  obtain ⟨w,φ,hφ,ht⟩ := CompactSpace.tendsto_subseq (fun n => (P n).word)
  refine ⟨w,fun N K => ?_⟩
  have hco (i : Fin N) : ∀ᶠ t in atTop, (P (φ t)).word i = w i := by
    have h := (tendsto_pi_nhds.mp ht) i.val
    exact h.eventually ((isOpen_discrete ({w i} : Set (Fin 4))).mem_nhds (Set.mem_singleton _))
  have hev := eventually_all.mpr hco
  obtain ⟨t,htk,htn,htp⟩ := ((eventually_ge_atTop K).and ((eventually_ge_atTop N).and hev)).exists
  refine ⟨φ t,htk.trans (hφ.id_le t),htn.trans (hφ.id_le t),fun j hj => ?_⟩
  exact frame_initial_segment (fun i hi => htp ⟨i,by omega⟩)

private theorem seed_large {q M : ℕ} (P : EncodedPath q)
    (hq : ((seedBound M)^4+1)^4 < q) : ∀ i, M < P.vertex 0 i := by
  by_contra! small
  have hs := P.valid 0 (Nat.zero_le _)
  have inj : Function.Injective (fun j : Fin q => P.vertex j) := by
    intro i j eq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with lt|eq'|gt
    · exact (P.distinct _ _ lt j.isLt.le eq).elim
    · exact eq'
    · exact (P.distinct _ _ gt i.isLt.le eq.symm).elim
  have hb := seeded_length_bound hs small (fun j : Fin q => P.vertex j) inj
      (fun j => (P.valid j j.isLt.le).pos) (fun j => frame P.word j)
      (fun j => P.eval j j.isLt.le)
  omega

private theorem curvature_injective {a b : Radii} (h : curvature a = curvature b) : a=b := by
  funext i
  have hc := congrFun h i
  simpa [curvature] using hc

/-- Arbitrarily long paths give a single infinite symbolic word with arbitrary
finite realizations of arbitrarily small initial curvature. -/
theorem word_from_encoded_paths (paths : ∀ n, Nonempty (EncodedPath n)) :
    ∃ w, Function.Injective (frame w) ∧ ArbitraryRealizations w := by
  classical
  let P := fun n => (paths n).some
  obtain ⟨w,hw⟩ := word_limit P
  refine ⟨w,?_,?_⟩
  · intro a b eq
    obtain ⟨q,_,hle,hq⟩ := hw (max a b) 0
    have ha := le_max_left a b
    have hb := le_max_right a b
    have ef : frame (P q).word a = frame (P q).word b := (hq a ha).trans (eq.trans (hq b hb).symm)
    have ev : (P q).vertex a = (P q).vertex b := by
      apply curvature_injective
      funext i
      rw [← (P q).eval a (ha.trans hle),← (P q).eval b (hb.trans hle),ef]
    rcases lt_trichotomy a b with lt|rfl|gt
    · exact ((P q).distinct _ _ lt (hb.trans hle) ev).elim
    · rfl
    · exact ((P q).distinct _ _ gt (ha.trans hle) ev.symm).elim
  · intro N M
    obtain ⟨q,hK,hN,hf⟩ := hw (max 1 N) (((seedBound M)^4+1)^4+1)
    refine ⟨(P q).vertex,seed_large _ (by omega),fun j hj => (P q).valid j (by omega),?_⟩
    intro j hj i
    rw [← hf j (by omega)]
    exact (P q).eval j (by omega) i

#print axioms word_from_encoded_paths
end HohnGraph
