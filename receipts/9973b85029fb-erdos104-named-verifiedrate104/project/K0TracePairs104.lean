import K0TraceCells104
import K0Board104

/-! Unelaborated. Saturate a finite family of actual window-pair
intersections. Projections are paid by the old Board adapter. -/
namespace Erdos104C4.Bridge.Dial.Final
open Erdos104 Erdos104.A1 Erdos104.Anchor Erdos104.Sampling Erdos104.Sandwich
open Erdos104.OrderDet UnitCircleNetwork.Chords Filter Topology Finset
open Link UnitCircleNetwork UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open scoped Classical
noncomputable section

variable {sl : RealSlice ℂ} {γ c : ℝ} {τ : ℕ → ℕ} {a : Schedule sl γ c τ}

variable {U : Ultrafilter ℕ} {n : ℕ → Trace a} {k : Key n} (l : Names U n k)

def Names.S : Finset (Pair n) :=
  ((l.A ×ˢ l.B) ×ˢ (l.A ×ˢ l.B)).filter fun p => acting U n k p.1 p.2

theorem Names.contains {i : Pair n} (hi : i ∈ l.S) :
    i.1 ∈ l.A ×ˢ l.B ∧ i.2 ∈ l.A ×ˢ l.B :=
  mem_product.mp (mem_filter.mp hi).1

theorem Names.support {i : Pair n} (hi : i ∈ l.S) : acting U n k i.1 i.2 :=
  (mem_filter.mp hi).2

theorem Names.kept (z : Four U n) (free : U.toFilter ≤ atTop)
    {i j : State n} (g : acting U n k i j) : (i,j) ∈ l.S := by
  obtain ⟨⟨q,b,hq⟩,⟨r,d,hr⟩⟩ := eligible z free g
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨?_,?_⟩,mem_product.mpr ⟨?_,?_⟩⟩,g⟩
  · exact (l.left _).mpr ⟨q,b,congrArg Prod.fst hq⟩
  · exact (l.right _).mpr ⟨q,b,congrArg Prod.snd hq⟩
  · exact (l.left _).mpr ⟨r,d,congrArg Prod.fst hr⟩
  exact (l.right _).mpr ⟨r,d,congrArg Prod.snd hr⟩

theorem Names.full (z : Four U n) (free : U.toFilter ≤ atTop)
    (tr : TrivialInts U (v n)) : (∑ i ∈ l.S, price U n k i) = demand U n k := by
  let : ∀ i, Nonempty (W n i) := labels n
  let : ∀ i, Nonempty (T n i) := rows n
  have pos := positive U n
  have gw : Sandwich.Good U (σ n) (win U n k) := Window.good free pos z.dom (cap_pos n) _
  have g : ∀ i, Sandwich.Good U (σ n) (portion U n k i) := by
    intro i
    have a1 : Sandwich.Good U (μ n) (cell U n k i.1) := fine_good free pos _
    have a2 : Sandwich.Good U (ν n) (cell U n k i.2) := fine_good free pos _
    exact gw.inter (z.dom.good (cap_pos n) (good_rect a1 a2))
  have dis : ∀ i j, i ≠ j → Disjoint (portion U n k i) (portion U n k j) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro x u w
    exact ne (Prod.ext (Eq.trans (Eq.symm u.2.1) w.2.1) (Eq.trans (Eq.symm u.2.2) w.2.2))
  let R := pieces (portion U n k) l.S
  have sub : R ⊆ win U n k := by
    rintro x ⟨_,_,b⟩
    exact b.1
  obtain ⟨gr,eq⟩ := disjoint_sum g dis l.S
  have zero : Sandwich.mass U (σ n) (win U n k \ R) = 0 := by
    apply le_antisymm _ (Sandwich.nn _ _ _)
    apply le_of_not_gt
    intro rp
    obtain ⟨i,j,p⟩ := choose_pair (k:=k) z free tr (gw.diff gr) rp Set.sdiff_subset
    have act : acting U n k i j :=
      p.trans_le (Sandwich.mono U (σ n) (fun _ hx => ⟨hx.1.1,hx.2⟩))
    obtain ⟨x,⟨hx,nx⟩,hb⟩ := Sandwich.Good.witness p
    exact nx ⟨(i,j),l.kept z free act,hx,hb⟩
  have e := sub_eq_zero.mp ((gw.subtract gr sub).symm.trans zero)
  exact eq.symm.trans e.symm

theorem Names.pair_rates (z : Four U n) (free : U.toFilter ≤ atTop)
    (tr : TrivialInts U (v n)) :
    K45.Pairs l.S (fun i => (i.1.1,i.2.1)) (fun i => (i.1.2,i.2.2))
      l.A l.B (ax U n k) (qwt U n k) (price U n k) := by
  let : ∀ i, Nonempty (W n i) := labels n
  let : ∀ i, Nonempty (T n i) := rows n
  have pos := positive U n
  have b (i : Pair n) (hi : i ∈ l.S) :
      Nonempty (Board U (prob n) (v n) (m n) (h n) a.t
        (Z n) (Y n) (Z n) (Y n) (x0 n) (y0 n) k i.1 i.2) :=
    Active.board (l.support hi) z.forward z.both.aligns free pos tr a.lower.le a.upper
      z.dom (cap_pos n) z.paired
  constructor
  · intro i hi
    obtain ⟨u,vv⟩ := l.contains hi
    obtain ⟨c⟩ := b i hi
    exact mem_offDiag.mpr ⟨(mem_product.mp u).1,(mem_product.mp vv).1,
      (c.separate pos a.lower.le).1⟩
  · intro i hi
    obtain ⟨u,vv⟩ := l.contains hi
    obtain ⟨c⟩ := b i hi
    exact mem_offDiag.mpr ⟨(mem_product.mp u).2,(mem_product.mp vv).2,
      (c.separate pos a.lower.le).2⟩
  · intro i hi j hj e
    obtain ⟨c⟩ := b i hi
    obtain ⟨d⟩ := b j hj
    obtain ⟨f,g⟩ := Prod.mk.inj e
    obtain ⟨u,w⟩ := c.project d free pos a.lower.le tr f g
    exact Prod.ext (Prod.ext f u) (Prod.ext g w)
  · intro i hi j hj e
    obtain ⟨c⟩ := b i hi
    obtain ⟨d⟩ := b j hj
    obtain ⟨f,g⟩ := Prod.mk.inj e
    obtain ⟨u,w⟩ := c.reverse d free pos a.lower.le tr f g
    exact Prod.ext (Prod.ext u f) (Prod.ext w g)
  · exact fun _ _ => Sandwich.nn _ _ _
  exact fun _ hi => demand_price z free (l.support hi)

theorem one_window (z : Four U n) (free : U.toFilter ≤ atTop)
    (tr : TrivialInts U (v n)) (live : 0 < demand U n k) : Nonempty (LocalBill U n k) := by
  obtain ⟨l⟩ := get_names z free tr live
  obtain ⟨pg,psum⟩ := l.charges free
  obtain ⟨eg,esum⟩ := l.payments z free
  exact bill_of_cells l.charged l.paid pg eg l.fee l.projects l.same
    (l.cell_rates z free) (l.pair_rates z free tr) psum esum (l.full z free tr)

end
end Erdos104C4.Bridge.Dial.Final

