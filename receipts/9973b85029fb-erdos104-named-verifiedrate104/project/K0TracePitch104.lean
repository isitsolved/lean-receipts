import K0TraceTests104

/-! The four orientations consume the two projections
and the same incidence identities, never a product law for the real pairs. -/
namespace Erdos104C4.Bridge.Dial.Final
open Erdos104 Erdos104.A1 Erdos104.Anchor Erdos104.Sampling Erdos104.Sandwich
open Erdos104.OrderDet UnitCircleNetwork.Chords Filter Topology Finset
open Link UnitCircleNetwork UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open scoped Classical
noncomputable section

variable {sl : RealSlice ℂ} {γ c : ℝ} {τ : ℕ → ℕ} {a : Schedule sl γ c τ}

variable {n : ℕ → Trace a} {U : Ultrafilter ℕ}

def Through (U : Ultrafilter ℕ) (n : ℕ → Trace a) :=
  ∀ i : Space (T n), ∃ e f : Space (K n),
    Incident U (Sandwich.lift (Z n) (Sandwich.lift (F n) i)) (Sandwich.lift (Y n) (Sandwich.lift (F n) i)) e f ∧
    Incident U (Sandwich.lift (Z n) (Sandwich.lift (G n) i)) (Sandwich.lift (Y n) (Sandwich.lift (G n) i)) e f ∧
    Incident U (Sandwich.lift (Z n) (Sandwich.lift (J n) i)) (Sandwich.lift (Y n) (Sandwich.lift (J n) i)) e f

theorem through (U : Ultrafilter ℕ) (n : ℕ → Trace a) : Through U n := by
  intro i
  refine ⟨fun k => ((n k).b.base.c (i k).val).1, fun k => ((n k).b.base.c (i k).val).2, ?_, ?_, ?_⟩
  · exact Eventually.of_forall fun k =>
      (n k).b.base.phys.hit _ (i k).property _ ((n k).r.all_mem (i k)).2.1
  · exact Eventually.of_forall fun k =>
      (n k).b.base.phys.hit _ (i k).property _ ((n k).r.all_mem (i k)).2.2
  exact Eventually.of_forall fun k =>
    (n k).b.base.phys.hit _ (i k).property _ ((n k).r.all_mem (i k)).1

abbrev pitch (U : Ultrafilter ℕ) (n : ℕ → Trace a)
    (f g : ∀ i, T n i → W n i) (o : ℕ → ℝ) (z w : ∀ i, W n i → K n i) :=
  Pitch U (prob n) (endpoint n f) (endpoint n g) (π n) f g (J n)
    (v n) o (h n) z w z w z w

structure Four (U : Ultrafilter ℕ) (n : ℕ → Trace a) : Prop where
  forward : pitch U n (F n) (G n) (m n) (Z n) (Y n)
  reverse : pitch U n (G n) (F n) (m n) (Z n) (Y n)
  axes : pitch U n (F n) (G n) (-m n) (Y n) (Z n)
  both : pitch U n (G n) (F n) (-m n) (Y n) (Z n)
  dom : Dominates U (σ n) (pairLaw (μ n) (ν n)) (1/γ^2)
  paired : Preserves U (prob n) (σ n) (Sandwich.paired (F n) (G n))

theorem four (g : Reached n) (free : U.toFilter ≤ atTop) : Four U n := by
  have fwd := cost U (F n) (G n) (fun i => (n i).r.roleQ) (fun i => (n i).r.roleR)
    (fun i x y => ((n i).r.apart x y).2.2)
  have rev := cost U (G n) (F n) (fun i => (n i).r.roleR) (fun i => (n i).r.roleQ)
    (fun i x y => ((n i).r.apart y x).2.2.symm)
  have jg := cost U (J n) (G n) (fun i => (n i).r.roleP) (fun i => (n i).r.roleR)
    (fun i x y => ((n i).r.apart x y).2.1)
  have jf := cost U (J n) (F n) (fun i => (n i).r.roleP) (fun i => (n i).r.roleQ)
    (fun i x y => ((n i).r.apart x y).1)
  have z : Axis U n (m n) (Z n) := axes g free false
  have y : Axis U n (-m n) (Y n) := axes g free true
  have q := disks g free (F n) (Or.inl rfl)
  have r := disks g free (G n) (Or.inr rfl)
  have pf := projection U (F n)
  have pg := projection U (G n)
  refine ⟨⟨pf,pg,fwd.2,jg.2,z.qr,z.pr,r,z.p,y.p,z.q,through U n⟩,
    ⟨pg,pf,rev.2,jf.2,z.qr.symm,z.pq,q,z.p.swap,y.p.swap,z.r,?_⟩,
    ⟨pf,pg,fwd.2,jg.2,y.qr,y.pr,?_,y.p,?_,y.q,?_⟩,
    ⟨pg,pf,rev.2,jf.2,y.qr.symm,y.pq,?_,y.p.swap,?_,y.r,?_⟩,
    fwd.1,paired_projection U (F n) (G n)⟩
  · intro i
    obtain ⟨e,f,b,c,d⟩ := through U n i
    exact ⟨e,f,c,b,d⟩
  · rw [neg_neg]
    exact swap_disks r
  · rw [neg_neg]
    exact z.p
  · intro i
    obtain ⟨e,f,b,c,d⟩ := through U n i
    exact ⟨f,e,b.swap,c.swap,d.swap⟩
  · rw [neg_neg]
    exact swap_disks q
  · rw [neg_neg]
    exact z.p.swap
  intro i
  obtain ⟨e,f,b,c,d⟩ := through U n i
  exact ⟨f,e,c.swap,b.swap,d.swap⟩


end
end Erdos104C4.Bridge.Dial.Final

