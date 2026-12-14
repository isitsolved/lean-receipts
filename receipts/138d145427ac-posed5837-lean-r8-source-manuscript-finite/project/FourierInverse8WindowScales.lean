import FourierInverse8Exponential
import RationalTail8Window

/-! §§8–12. Derive the determinant barrier on the same family of
windows used for the rational tail, without an extra smallness test. -/
noncomputable section
open Filter
namespace Trinomial.RationalTail

theorem WindowScales.barrier {ι : Type*} {F : Filter ι} {A : ι → TraceWindow}
    (s : WindowScales F A) :
    ∀ᶠ x in F, traceBarrier (A x).H (A x).L (A x).ℓ (A x).B (A x).U (A x).ε (A x).c < 1 :=
  traceBarrier_exponential_family s.tendsto (Eventually.of_forall fun x =>
    ⟨(A x).hU,(A x).hc,(A x).hε,(A x).hl⟩) s.data s.invC s.delta s.tolerance

#print axioms WindowScales.barrier
end Trinomial.RationalTail
