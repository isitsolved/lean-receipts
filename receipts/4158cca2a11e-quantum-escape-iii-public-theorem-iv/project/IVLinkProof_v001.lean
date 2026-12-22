module
public import IVInterpolate_v001
@[expose] public section
noncomputable section
open MeasureTheory Filter OAI.Anderson
open scoped ENNReal Topology Matrix.Norms.L2Operator Matrix ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace IV.Time.Limit
open Pairs
variable {d m : ℕ}
/-- A witness for the filter conditions, by mixing nested energy intervals.
The probability is allowed to depend on the coupling, volume and mode. -/
theorem energy_link {e a r : ℝ} (hr : 0 < r) (hw : seg a (4*r) ⊆ window d e) :
    EnergyLink (packet d (tent a r)) e := by
  refine ⟨2*r/(4*Real.pi),224*r,by positivity,by positivity,?_⟩
  intro ε hε
  have he : 0 < ε/2 := by positivity
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    ((moving d (tent_cont a r) (tent_abs a r) he).and (grid d hε))
  obtain ⟨δ,hδ,h⟩ := high_scale (lt_min hr (by positivity : 0 < ε*r/8))
  refine ⟨min δ (1/4^M),by positivity,?_⟩
  intro l hl hs m hm i v
  obtain ⟨hsmall,hη⟩ := h l hl (lt_min_iff.mp hs).1 m hm
  have hN := (small hl (lt_min_iff.mp hs).2).1
  obtain ⟨h₁,h₂⟩ := hM m (by omega)
  let k := axis i v m
  have h₃ := h₁ l hl hsmall i v
  obtain ⟨ha,hb⟩ := law_pair hl hsmall k (le_min_iff.mp hη).1 a
  have hh : 4*eta l m/r ≤ ε/2 := by
    rw [div_le_iff₀ hr]
    linarith [(le_min_iff.mp hη).2]
  obtain ⟨u,v',hu,hv,hlo,hhi,hclose⟩ :=
    interpolate hr he (ha.trans (add_le_add_right hh _)) hb
  have hpos := lt_of_lt_of_le (by positivity : 0 < 2*r/(4*Real.pi)) hlo
  obtain ⟨ν,hν,hwin,hint,heq⟩ := mix hr hu hv hpos hw
    (energy_int hl k a r).1 (energy_int hl k a (4*r)).1
  refine ⟨k,_,ν,hν,hwin,hint,hlo,hhi,h₂ l hl hsmall hm i v,?_⟩
  rw [heq]
  refine (abs_sub_le _ (average (mean (tent a r) l k) (clock l m)) _).trans ?_
  rw [abs_sub_comm (A _ _ _ _ _)]
  exact (add_le_add h₃.le hclose).trans (by linarith)

/-- Both premises hold for the very same continuous filter. -/
theorem dynamics (d : ℕ) {e : ℝ} (he : 0 < e) : Dynamics d e := by
  obtain ⟨a,r,hr,hw⟩ := room d he
  exact ⟨tent a r,tent_cont a r,tent_abs a r,energy_link hr hw,1,zero_lt_one,
    fun _ hl hs => spectral_limit (tent_cont a r) (tent_pos a r) (tent_abs a r) hl hs.le⟩

theorem via_dynamics (d : ℕ) (hd : 3 ≤ d) : TheoremIV d :=
  of_dynamics hd (show (1:ℝ)/200 ∈ Set.Ioo 0 (1/100) by constructor <;> norm_num)
    (dynamics d (by norm_num))

#print EnergyLink
#print Dynamics
#check energy_link
#check dynamics
#check via_dynamics
#print axioms energy_link
#print axioms dynamics
#print axioms via_dynamics
end IV.Time.Limit
