module
public import H1Modes_v001
public import H22Link_v001
@[expose] public section
open MeasureTheory AndersonAC.AgentS78 AndersonAC.S78
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace IV

/-- The finite-volume result, on the actual completion event at one energy at a time.
There is no spectral, history, Fourier, mask or probability assumption. -/
theorem exact_modes (d : ℕ) (hd : 3 ≤ d) (e : ℝ) (he : e ∈ Set.Ioo (0:ℝ) (1/100)) :
    ModeInputs d e := by
  obtain ⟨F,c,ch,C,hc,hch,hC,q,hq,K,hK,h⟩ := exact_finite_inputs d hd e he
  refine ⟨F,c,ch,C,hc,hch,hC,q,hq,K,hK,?_⟩
  intro ε hε
  obtain ⟨δ,hδ,H⟩ := h ε hε
  refine ⟨δ,hδ,?_⟩
  intro l hl hlt E hE m hm
  obtain ⟨hcoupling,hη,hp,hu,hn,hPlan,hR⟩ := H l hl hlt E hE m hm
  refine ⟨hcoupling,hη,hp,hu,hn,hPlan,?_⟩
  intro P hn₀ hPu hf
  obtain ⟨hLaw,ρ,hρ,hmS,hb,hr,hfin,hx,hused,h2,ha,hj,hs⟩ := hR P hn₀ hPu hf
  exact ⟨hLaw,ρ,hρ,hmS,hb,hr,hfin,hx,hused,h2,ha,Trace.modes hl hm hn hn₀ hPu ha,hj,hs⟩

#check exact_modes
#print axioms exact_modes
end IV
