module
public import Localisation_I_StrongLimit_v001
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
@[expose] public section
noncomputable section
namespace Ballistic
open Filter Set MeasureTheory
open scoped Topology ComplexConjugate RealInnerProductSpace lp

variable {d : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- The operator norm ball of radius two is closed under convergence in the Hilbert norm. -/
theorem representative (B : ℕ → BF d) (hb : ∀ n ω, ‖(B n).val ω‖ ≤ 2)
    (Q : HT μ d) (h : Tendsto (fun n => embed μ d (B n)) atTop (𝓝 Q)) :
    ∃ W : BF d, (∀ ω, ‖W.val ω‖ ≤ 2) ∧ embed μ d W = Q := by
  have z : Tendsto (fun n => (embed μ d (B n)).val) atTop (𝓝 Q.val) :=
    (continuous_subtypeVal.tendsto Q).comp h
  obtain ⟨p,_,hp⟩ := (tendstoInMeasure_of_tendsto_Lp z).exists_seq_tendsto_ae
  let C := fun n => B (p n)
  have y : ∀ᵐ ω ∂law d μ, Tendsto (fun n => (C n).val ω (site 0)) atTop (𝓝 (Q.val ω)) := by
    filter_upwards [hp,ae_all_iff.mpr fun n => column_ae μ (C n)] with ω hw eq
    exact hw.congr eq
  have ev : ∀ᵐ ω ∂law d μ, ω ∈ valid C := by
    apply ae_all_iff.mpr; intro i
    filter_upwards [(stationary μ i).quasiMeasurePreserving.ae y] with ω hω
    have ht := ((tr (-i)).continuous.tendsto _).comp hω
    have e : tr i (site i) = site 0 := by simpa using tr_site i 0
    apply Tendsto.cauchySeq (x := tr (-i) (Q.val (env i ω)))
    apply ht.congr
    intro n
    change tr (-i) ((C n).val (env i ω) (site 0)) = _
    rw [← e,(goodF _).cov,tr_inv]
  obtain ⟨W,b,v⟩ := masked_sequence C (fun n => hb (p n))
  refine ⟨W,b,Subtype.ext (Lp.ext ?_)⟩
  filter_upwards [ev,y,column_ae μ W] with ω good lim col
  exact col.trans (tendsto_nhds_unique (v ω good (site 0)) lim)

theorem mean_embed (c : ℝ) (j : Fin d) (t : ℝ) :
    (modelAction μ c j).mean t = embed μ d (means c j t) := by
  rw [means,map_smul]; rfl

theorem projection_field (c : ℝ) (j : Fin d) :
    ∃ W : BF d, (∀ ω, ‖W.val ω‖ ≤ 2) ∧ embed μ d W = (modelAction μ c j).Q := by
  apply representative μ (fun n => means c j n) (fun n ω => andersonBound c j ω n)
  simpa only [mean_embed] using (modelAction μ c j).mean_limit

#print axioms projection_field
end Ballistic
