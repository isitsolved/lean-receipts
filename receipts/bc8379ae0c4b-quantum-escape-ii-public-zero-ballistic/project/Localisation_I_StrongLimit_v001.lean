module
public import Localisation_I_Pairing_v001
@[expose] public section
noncomputable section
namespace Ballistic
open Filter Set MeasureTheory
open scoped Topology ComplexConjugate ComplexInnerProductSpace lp

/-! A bounded representative of the Hilbert space limit.
Use all columns on one measurable translation-invariant event. -/
variable {d : ℕ}

theorem strong_exists (B : ℕ → Op (Lattice d)) (hb : ∀ n, ‖B n‖ ≤ 2)
    (hs : ∀ i, CauchySeq fun n => B n (site i)) :
    ∃ V : Op (Lattice d), ‖V‖ ≤ 2 ∧ ∀ x, Tendsto (fun n => B n x) atTop (𝓝 (V x)) := by
  let R := fun p : ℕ × ℕ => B p.1 - B p.2
  have hd : ∀ x ∈ Submodule.span ℂ (range (@site (Lattice d) _)),
      Tendsto (fun p => R p x) atTop (𝓝 0) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa only [dist_eq_norm] using! cauchySeq_iff_tendsto_dist_atTop_0.mp (hs i)
    | zero => simp
    | add x y _ _ ha hb => simpa only [map_add,zero_add] using ha.add hb
    | smul a x _ ha => simpa only [map_smul,smul_zero] using ha.const_smul a
  have hh : ∀ x, CauchySeq fun n => B n x := by
    intro x
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    simp only [dist_eq_norm]
    apply tendsto_zero_iff_norm_tendsto_zero.mp
    refine extendZero (g := fun p u => R p u) siteDense (show (0:ℝ) ≤ 2+2 by norm_num) ?_ hd x
    intro p u v
    rw [← map_sub]
    exact (R p).le_of_opNorm_le ((norm_sub_le _ _).trans (add_le_add (hb _) (hb _))) _
  choose V hv using fun x => cauchySeq_tendsto_of_complete (hh x)
  let L : State d →ₗ[ℂ] State d :=
    { toFun := V
      map_add' := fun x y => tendsto_nhds_unique (hv (x+y))
        (by simpa only [map_add] using (hv x).add (hv y))
      map_smul' := fun z x => tendsto_nhds_unique (hv (z • x))
        (by simpa only [map_smul, RingHom.id_apply] using (hv x).const_smul z) }
  have b (x) : ‖L x‖ ≤ 2*‖x‖ := le_of_tendsto (hv x).norm
    (Eventually.of_forall fun n => (B n).le_of_opNorm_le (hb n) x)
  exact ⟨L.mkContinuous 2 b,L.mkContinuous_norm_le (by norm_num) b,hv⟩

def valid (B : ℕ → BF d) : Set (Config d) :=
  {ω | ∀ i, CauchySeq fun n => (B n).val ω (site i)}

theorem valid_meas (B : ℕ → BF d) : MeasurableSet (valid B) := by
  unfold valid
  simp only [cauchySeq_iff_tendsto_dist_atTop_0,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_tendsto _ fun p =>
    ((goodF (B p.1)).meas (site i)).dist ((goodF (B p.2)).meas (site i))

theorem valid_tr (B : ℕ → BF d) (ω : Config d) (a : Lattice d) (h : ω ∈ valid B) :
    env a ω ∈ valid B := by
  intro i
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete (h (i+a))
  have e : (fun n => (B n).val (env a ω) (site i)) =
      fun n => tr a ((B n).val ω (site (i+a))) := by
    funext n
    rw [← (goodF (B n)).cov,tr_site]
  rw [e]; exact (((tr a).continuous.tendsto y).comp hy).cauchySeq

theorem masked_sequence (B : ℕ → BF d) (hb : ∀ n ω, ‖(B n).val ω‖ ≤ 2) :
    ∃ W : BF d, (∀ ω, ‖W.val ω‖ ≤ 2) ∧
      ∀ ω ∈ valid B, ∀ x, Tendsto (fun n => (B n).val ω x) atTop (𝓝 (W.val ω x)) := by
  classical
  let C : ℕ → Field d := fun n ω => if ω ∈ valid B then (B n).val ω else 0
  have b (ω) (n) : ‖C n ω‖ ≤ 2 := by
    dsimp [C]; split
    · exact hb _ _
    · simp
  have h (ω) (i) : CauchySeq fun n => C n ω (site i) := by
    by_cases hω : ω ∈ valid B
    · simpa only [C,ite_eq_left hω] using hω i
    · simp only [C,ite_eq_right hω]; exact tendsto_const_nhds.cauchySeq
  choose V v using fun ω => strong_exists (fun n => C n ω) (b ω) (h ω)
  have k (n) : Cov (C n) := by
    intro a ω x
    have e : env a ω ∈ valid B ↔ ω ∈ valid B :=
      ⟨fun hh => by simpa only [env_add,neg_add_cancel,env_zero] using (valid_tr B (env a ω) (-a) hh),valid_tr B ω a⟩
    by_cases hω : ω ∈ valid B
    · simp only [C,ite_eq_left hω,ite_eq_left (e.mpr hω)]; exact (goodF (B n)).cov _ _ _
    · simp [C,hω,e]
  have reg : Reg V := by
    refine ⟨?_,?_,2,fun ω => (v ω).1⟩
    · intro a ω x
      refine tendsto_nhds_unique ((v (env a ω)).2 (tr a x)) ?_
      apply (((tr a).continuous.tendsto _).comp ((v ω).2 x)).congr
      intro n; exact (k n a ω x).symm
    · intro x
      apply measurable_of_tendsto_metrizable (f := fun n ω => C n ω x)
      · intro n
        have e : (fun ω => C n ω x) = (valid B).indicator (fun ω => (B n).val ω x) := by
          funext ω; by_cases hω : ω ∈ valid B <;> simp [C,hω]
        rw [e]; exact ((goodF (B n)).meas _).indicator (valid_meas B)
      · exact tendsto_pi_nhds.mpr fun ω => (v ω).2 x
  refine ⟨⟨V,reg⟩,fun ω => (v ω).1,fun ω hω x => ?_⟩
  simpa only [C,ite_eq_left hω] using (v ω).2 x

#print axioms masked_sequence
end Ballistic
