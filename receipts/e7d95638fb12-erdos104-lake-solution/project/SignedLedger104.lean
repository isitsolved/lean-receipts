import SignedTariff104
import D2Axis104

/-! Return to the literal uniform record law. No distribution on labels
is substituted; only the scalar centering is the all-vertex average. -/
namespace Erdos104.Anchor.G2
open Finset A0 A1 Erdos104Valuation G1
open Erdos104C4.Link (Seats)
open Erdos104C4.Bridge (Ready cycleSeats cycle_sep)
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open scoped Classical
noncomputable section

variable {α E X Y Z : Type} {V:Finset α} {A:Finset E} {s:E→Finset α}
  {H:X→Y→Z→Prop} {l:Seats V A s H} {γ ε W:ℝ}
  {P:α→ℂ × ℂ} {C:E→ℂ × ℂ} {k h:ℕ}
  {sl:RealSlice ℂ} {τ:ℕ→ℕ}

def rotate (r:Roster l) : Roster (cycleSeats l) where
  x := r.y
  y := r.z
  z := r.x
  hit := r.hit
  named := r.named
  sep := cycle_sep r.sep

def center {ι:Type} (V:Finset α) (a:ι→α⊕E→Frame.Name V) (t:ι) :=
  level V (fun i=>a t (.inl i))

private theorem cap_bit {ι U:Type} (q:ι→U→Prop) (j:ι) (i:U) :
    (D3.bit (q j i))^2≤1:=by
  unfold D3.bit
  split <;> norm_num

variable [Fintype X] [Fintype Y] [Fintype Z]
    {d:Frame V A s P C k h γ} {L:Finset d.Site} {a:d.Site→α⊕E→Frame.Name V}
    {J:Realization ℂ H}

theorem triangle (r:Roster l) (f:X→Y→Z→ℝ) :
    ∑e:A,f (r.x e) (r.y e) (r.z e)=
      ∑e∈Cluster.entries univ univ univ H,f e.1 e.2.1 e.2.2 := by
  rw [r.total_eq f]
  unfold Cluster.entries Erdos104C4.FourEdge.edges
  simp only [sum_filter,sum_product]

theorem envelope (r:Roster l) (table:Table J sl V.card) (ha:A.Nonempty)
    (pay:Signal d sl L a (ε*A.card))
    (E₀:d.Site→(A→Prop)→Prop)
    (rect:∀t e,E₀ t e→Erdos104C4.Bridge.Dial.firstTest r e) :
    D3.Envelope (flat A ha) L (fun _=>1) (fun t=>(r.useName (a t)).p)
      (center V a) E₀ ε := by
  intro y e gate
  choose h g splitE using (fun t=>rect t _ (gate t))
  let f:=fun t i=>probe V (fun v=>a t (.inl v)) (y t) (l.p i)
  let q:=fun t j=>D3.bit (h t j)
  let z:=fun t j=>D3.bit (g t j)
  have cost:=pay table l.p l.vertP r.sep.p y q z (cap_bit h) (cap_bit g)
  have m:0<(A.card:ℝ):=by exact_mod_cast card_pos.mpr ha
  have val (t:d.Site) :
      D3.test (flat A ha) (r.useName (a t)).p (center V a t) (y t) (e t) =
      |sample univ univ univ H f q z t|/(A.card:ℝ) := by
    rw [D3.test,flat_avg,abs_div,abs_of_pos m,sample,
      ←triangle r (fun x y z₀=>f t x*q t y*z t z₀)]
    congr 2
    apply sum_congr rfl
    intro i _
    change f t (r.x i) * D3.bit (e t i)=_
    rw [splitE t i]
    by_cases x₀:h t (r.y i) <;> by_cases z₀:g t (r.z i) <;>
      simp [q,z,D3.bit,x₀,z₀]
  simp only [one_mul,val,←sum_div]
  exact (div_le_iff₀ m).mpr cost

variable [DecidableEq α] {M:Finset ℕ} {g p:ℕ}

theorem Tariff.axes (u:Tariff sl γ τ W ε)
    (b:Panel sl P C l γ τ M g p) (r:Roster l) (D:Design A s V γ)
    (sh:M1.sharp s A P) (ready:Ready u.task M g p V.card) :
    Erdos104C4.Bridge.Dial.Budget b r D W ε := by
  intro L width right
  let a:=Erdos104C4.Bridge.Dial.axis b right
  have ok:Channel b.base a:=by
    cases right
    · exact (both b.base).1
    exact (both b.base).2
  have pay : Signal b.base sl L a (ε*b.base.S*A.card) := u.read b r D sh ready L width a ok
  refine ⟨center V a,⟨envelope r b.table D.links pay _ (fun _ _ h=>h),?_,?_⟩⟩
  · refine envelope (rotate r) b.table.rot D.links pay
      (fun _=>Erdos104C4.Bridge.Dial.secondTest r) ?_
    rintro _ e ⟨z,h⟩
    refine ⟨z,fun _=>True,?_⟩
    intro i
    exact (h i).trans ⟨fun hz => ⟨hz,trivial⟩, And.left⟩
  refine envelope (rotate (rotate r)) b.table.rot.rot D.links pay
    (fun _=>Erdos104C4.Bridge.Dial.thirdTest r) ?_
  rintro _ e ⟨y,h⟩
  refine ⟨fun _=>True,y,?_⟩
  intro i
  exact (h i).trans ⟨fun hy => ⟨trivial,hy⟩, And.right⟩

end
end Erdos104.Anchor.G2
#print axioms Erdos104.Anchor.G2.Tariff.axes