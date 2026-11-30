import TriangleCertificate
import TriangleSequence
import TriangleFit

namespace HuberTriangle

private theorem agree (s : ℕ → Triple) (hs : SourceSequence s) (n : ℕ) (hn : n ≤ 94) :
    s n = greedyRow n := by
  induction n with
  | zero => exact hs.1.trans prefix0.symm
  | succ i ih =>
    have h := hs.2 i
    rw [ih (by omega)] at h
    have g := prefix_step i (by omega)
    exact (g.2.2 _ h.1 h.2.1).resolve_right
      (h.2.2 _ g.1 g.2.1)

def semiperimeter (t : Triple) : ℕ := perimeter t / 2

def countertriangle : Triple := ⟨5676,6307,8485⟩

/-- Statement of Huber’s geometric conjecture for the sequence s.
The index i is the zero-based index of the enclosed triangle. -/
def SourceConjecture (s : ℕ → Triple) : Prop :=
  ∀ i t, Primitive t → semiperimeter t < semiperimeter (s (i+1)) →
    ¬ TriangleFit.fits (s i).x (s i).y t.x t.y

/-- The explicit witness refutes the geometric prediction at source index 95,
regardless of how ambiguities in the selection rule are broken. -/
theorem counterexample_at_95 (s : ℕ → Triple) (hs : SourceSequence s) :
    s 93 = ⟨5445,6308,8333⟩ ∧ s 94 = ⟨5568,6545,8593⟩ ∧
    Primitive countertriangle ∧ semiperimeter countertriangle = 10234 ∧
    semiperimeter (s 94) = 10353 ∧
    TriangleFit.fits (s 93).x (s 93).y countertriangle.x countertriangle.y := by
  have ha := (agree s hs 93 (by decide)).trans prefix93
  have hb := (agree s hs 94 (by decide)).trans prefix94
  refine ⟨ha,hb,by decide +kernel,by decide +kernel,?_,?_⟩
  · rw [hb]; decide +kernel
  · rw [ha]; exact TriangleFit.pythagorean_triangle_fits

theorem refutes_geometric_conjecture {s : ℕ → Triple} (hs : SourceSequence s) :
    ¬ SourceConjecture s := by
  obtain ⟨_,_,hc,hp,hq,hfit⟩ := counterexample_at_95 s hs
  intro claim
  exact claim 93 countertriangle hc (show semiperimeter countertriangle < semiperimeter (s 94) by omega) hfit

theorem source_conjecture_false : ¬ SourceConjecture sourceRow :=
  refutes_geometric_conjecture sourceRow_valid

#print axioms source_conjecture_false
end HuberTriangle
