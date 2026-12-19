import K0TraceWindow104

/-! Reduce the global argument to LocalBill on each positive closed window
of the four pitches, using one ultrafilter. -/
namespace Erdos104C4.Bridge.Dial.Final
open Erdos104 Erdos104.A1 Erdos104.Anchor Erdos104.Sampling Erdos104.Sandwich
open Erdos104.OrderDet UnitCircleNetwork.Chords Filter Topology Finset
open Link UnitCircleNetwork UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open scoped Classical
noncomputable section

variable {sl : RealSlice ℂ} {γ c : ℝ} {τ : ℕ → ℕ} {a : Schedule sl γ c τ}

open CapVal101 CapScaleVal101
variable {n : ℕ → Trace a} {U : Ultrafilter ℕ}

theorem integers (U : Ultrafilter ℕ) (n : ℕ → Trace a) :
    TrivialInts U (v n) := by
  intro k hk
  refine Eventually.of_forall fun i => ?_
  have e := Erdos104C4.Bridge.constant (n i).x k 0 hk.ne'
  rw [Nat.cast_zero,sub_zero] at e
  rintro (z|lt)
  · exact e.1 z
  change 0 < ((meters (K n i) (n i).x).ord (k:K n i):ℝ) at lt
  rw [e.2,Int.cast_zero] at lt
  exact (lt_irrefl _ lt)

theorem tight (hc : 0<c) (r : Reached n) (free : U.toFilter ≤ atTop) :
    ∀ η : ℝ, 0 < η → ∃ R, ∀ᶠ i in U.toFilter,
      (σ n i).mass (tailZ (v n) (m n) (h n) (Z n) (Z n) R i) ≤ η := by
  let f : ∀ i, T n i → ℝ := fun i e =>
    A0.D4.axisX (Erdos104Valuation.functionPlaces (K n i)) (n i).b.base.m (n i).b.base.p
      (n i).x ((n i).r.q e) ((n i).r.u e)
  let g : ∀ i, T n i → ℝ := fun i e =>
    A0.D4.axisY (Erdos104Valuation.functionPlaces (K n i)) (n i).b.base.m (n i).b.base.p
      (n i).x ((n i).r.q e) ((n i).r.u e)
  have e := A0.D4.tightness (prob n) f g (h n) (n 0).D.pos (reserve_pos (a:=a) hc)
    (Eventually.of_forall fun i => (n i).pos) r.moment
  intro η hη
  obtain ⟨R,_,s⟩ := e η hη
  refine ⟨R,?_⟩
  filter_upwards [s.filter_mono free] with i hi
  rw [σ,joint,pushed_mass]
  exact le_trans ((prob n i).mono (fun _ hp => Or.inl hp)) hi

/-- Local input discharged in K0TraceFinish104. The selected physical
tables, orientations, tests and strict threshold are fixed arguments. -/
def LocalStep (U : Ultrafilter ℕ) (n : ℕ → Trace a) : Prop :=
  U.toFilter ≤ atTop → Four U n → TrivialInts U (v n) →
    ∀ k : Key n, 0 < demand U n k → Nonempty (LocalBill U n k)

theorem nonlinear (hc : 0<c) (r : Reached n) (free : U.toFilter ≤ atTop)
    (step : LocalStep U n) :
    val U (σ n) (diam n) + val U (σ n) (diam n)^2 ≤ val U (σ n) (small n) := by
  let : ∀ i, Nonempty (W n i) := labels n
  let : ∀ i, Nonempty (T n i) := rows n
  have z := four r free
  have trivialInt := integers U n
  have two : ∀ᶠ i in U.toFilter, ¬(v n i).inside 0 2 := by
    simpa only [Nat.cast_ofNat] using trivialInt 2 (by decide)
  have cap0 : 0 < 1/γ^2 := one_div_pos.mpr (pow_pos (n 0).D.pos 2)
  apply K45.nonlinear (val_nn U (σ n) (diam n))
  intro η ηp
  obtain ⟨L,live,cover⟩ := diameter_windows z.reverse.xy z.forward.xy free
    (positive U n) two z.dom cap0 (tight hc r free) ηp
  let B : ∀ i : ↥L, LocalBill U n i.val := fun i =>
    Classical.choice (step free z trivialInt i.val (live i.val i.property))
  let Q := fun i : ↥L => (B i).charged
  let E := fun i : ↥L => (B i).paid
  have dis : ∀ i j : ↥L, i ≠ j → Disjoint (Q i) (Q j) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro q hi hj
    exact ne (Subtype.ext (((B i).fees q hi).unique ((B j).fees q hj) free z))
  have dis' : ∀ i j : ↥L, i ≠ j → Disjoint (E i) (E j) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro e hi hj
    exact Set.disjoint_left.mp (dis i j ne) ((B i).charges e hi) ((B j).charges e hj)
  have inE : pieces E univ ⊆ Sandwich.lift (Sandwich.paired (F n) (G n)) ⁻¹' event U (small n) := by
    rintro e ⟨i,_,hi⟩
    exact ((B i).same e hi).pays
  refine ⟨↥L,univ,(fun i => Sandwich.mass U (μ n) (Q i)),(fun i => Sandwich.mass U (prob n) (E i)),
    (fun i => demand U n i.val),(fun i => (B i).u),fun i _ => (B i).valid,?_,?_,?_⟩
  · rw [← (disjoint_sum (A:=Q) (fun i => (B i).gc) dis univ).2]
    exact Sandwich.cap _ _ _
  · rw [← (disjoint_sum (A:=E) (fun i => (B i).gp) dis' univ).2]
    apply le_trans (Sandwich.mono U (prob n) inE)
    rw [z.paired.mass_eq (good_internal U (σ n) (small n)),Sandwich.internal]
  rw [sum_coe_sort L (demand U n)]
  exact cover

theorem gap_limit (U : Ultrafilter ℕ) (n : ℕ → Trace a) :
    a.ρ*a.b ≤ val U (σ n) (diam n) + val U (σ n) (diam n)^2 - val U (σ n) (small n) := by
  have d := converges U (σ n) (diam n)
  have e := converges U (σ n) (small n)
  refine le_of_tendsto_of_tendsto tendsto_const_nhds ((d.add (d.pow 2)).sub e)
    (Eventually.of_forall fun i => ?_)
  have g := (n i).gap.le
  rw [d_eq n i,e_eq n i] at g
  exact g

theorem impossible (hc : 0<c) (r : Reached n) (free : U.toFilter ≤ atTop)
    (step : LocalStep U n) : False := by
  have g := (mul_pos a.small a.cut).trans_le (gap_limit U n)
  exact (not_lt_of_ge (nonlinear hc r free step)) (sub_pos.mp g)

theorem excludes (hc : 0<c) (r : Reached n)
    (step : ∀ U : Ultrafilter ℕ, LocalStep U n) : False :=
  impossible hc r (Ultrafilter.of_le (atTop : Filter ℕ)) (step _)


end
end Erdos104C4.Bridge.Dial.Final

