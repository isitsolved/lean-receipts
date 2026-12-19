import SignedLedger104
import D2Ample104

/-! Scale order: choose a coarse J mask first, then D3 constants for
that fixed span, then the finer tariff needed for its centered tests.
No requirement that either mask agrees with a separate G3 mask. -/
namespace Erdos104.Anchor.G2
open Finset A0 A1 Erdos104Valuation G1
open Erdos104C4.Link (Seats)
open Erdos104C4.Bridge (Ready)
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open scoped Classical
noncomputable section

variable {α E X Y Z I : Type} {V:Finset α} {A:Finset E} {s:E→Finset α}
  {H:X→Y→Z→Prop} {l:Seats V A s H} {γ ε W:ℝ}
  {P:α→ℂ × ℂ} {C:E→ℂ × ℂ} {k h:ℕ}
  {sl:RealSlice ℂ} {τ:ℕ→ℕ}
  {L:Finset I}

private theorem weight_filter {U Y:Type} [Fintype U] {μ:Sampling.Law U}
    (cut:I→Bool) {a:I→U→Y} {c:I→Y→ℝ} {gate:I→(U→Prop)→Prop} {cap:ℝ}
    (e:D3.Envelope μ (L.filter fun i=>cut i=true) (fun _=>1) a c gate cap) :
    D3.Envelope μ L (keep cut) a c gate cap := by
  intro y g h
  have bound:=e y g h
  simp only [one_mul] at bound
  simp only [keep,D3.bit,ite_mul,one_mul,zero_mul,←sum_filter]
  exact bound

variable [Fintype X] [Fintype Y] [Fintype Z]

theorem axesG2 {d:Frame V A s P C k h γ} {J:Realization ℂ H}
    (r:Roster l) (table:Table J sl V.card) (ha:A.Nonempty)
    {T:Finset d.Site} (cut:d.Site→Bool) (a c:d.Site→α⊕E→Frame.Name V)
    (pay:Signal d sl (T.filter fun i=>cut i=true) a (ε*A.card)) :
    D3.G2 (flat A ha) T (keep cut) (fun i=>r.useName (a i)) (fun i=>r.useName (c i))
      (center V a) ε := by
  constructor
  · apply weight_filter
    refine envelope r table ha pay (fun t=>D3.Rect (r.useName (a t)) (r.useName (c t))) ?_
    rintro t e ⟨q,z,u⟩
    exact ⟨fun i=>q (a t (.inl (l.q i))) (c t (.inl (l.q i))),
      fun i=>z (a t (.inl (l.r i))) (c t (.inl (l.r i))),u⟩
  · apply weight_filter
    refine envelope (rotate r) table.rot ha pay D3.Trivial ?_
    intro t e h
    change e=(fun _=>True) at h
    subst e
    exact ⟨fun _=>True,fun _=>True,fun _=>by simp⟩
  apply weight_filter
  refine envelope (rotate (rotate r)) table.rot.rot ha pay
    (fun t=>D3.Qevent (r.useName (a t)) (r.useName (c t))) ?_
  rintro t e ⟨q,h⟩
  exact ⟨fun _=>True,fun i=>q (a t (.inl (l.q i))) (c t (.inl (l.q i))),
    fun i=>(h i).trans ⟨fun hy => ⟨trivial,hy⟩, And.right⟩⟩

structure Receipt (sl:RealSlice ℂ) (γ:ℝ) (τ:ℕ→ℕ) (ε:ℝ) where
  first : Erdos104C4.Bridge.Task
  second : Erdos104C4.Bridge.Task
  read : ∀ {α E X Y Z:Type} [DecidableEq α] [Fintype X] [Fintype Y] [Fintype Z]
    {V:Finset α} {A:Finset E} {s:E→Finset α} {H:X→Y→Z→Prop} {l:Seats V A s H}
    {P:α→ℂ × ℂ} {C:E→ℂ × ℂ} {M:Finset ℕ} {g p:ℕ}
    (b:Panel sl P C l γ τ M g p) (r:Roster l) (D:Design A s V γ),
    M1.sharp s A P → Ready first M g p V.card → Ready second M g p V.card →
    ∀ {T:Finset (Spot b.base.K)} {lo hi:Spot b.base.K→ℤ}
      (w:Frame.Window b.base T lo hi),
      Nonempty (Erdos104C4.Bridge.Strip.Account b r D w ε)

theorem account (S:Grid.Split sl) (big:Large ℂ) (conj:∀z,sl.star z=Star.star z)
    (pg:0<γ) (sg:γ≤1) (τ:ℕ→ℕ) :
    ∃ ε:ℝ,0<ε ∧ Nonempty (Receipt sl γ τ ε) := by
  obtain ⟨f⟩:=G1.input S big conj pg τ (show 0<γ/24 by positivity)
  have C₀ : 1≤1/γ^2:=by
    rw [le_div_iff₀ (by positivity : 0<γ^2),one_mul]
    exact pow_le_one₀ pg.le sg
  obtain ⟨δ,ε,pδ,pε,good,short⟩:=D3.constants C₀ f.positive
  obtain ⟨u⟩:=tariff S big conj pg τ f.positive (show 0<ε/192 by positivity)
  refine ⟨ε,pε,⟨⟨f.task,u.task,?_⟩⟩⟩
  intro α E X Y Z _ _ _ _ V A s H l P C M g p b r D sh r₁ r₂ T lo hi w
  obtain ⟨cut,key,span,price⟩:=f.read b r D sh r₁ w
  let L:=(cells T lo hi).filter (fun i=>cut i=true)
  have width:(L.card:ℝ)≤f.width*b.base.S:=by
    refine le_trans (le_of_eq ?_) span
    calc
      _ = ∑ _i∈L, (1:ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
      _ = _ := by
        unfold L
        rw [sum_filter]
        apply sum_congr rfl
        intro i _
        rcases Bool.eq_false_or_eq_true (cut i) with h|h <;> simp [keep, D3.bit,h]
  have pay:=u.read b r D sh r₂ L width
  refine ⟨⟨keep cut,omitFee cut,fun _ _=>splitFee _ _,fun _ _=>G1.pos _,
    fun _ _=>G1.pos _,δ,pδ.le,good,short _ _ span,key,
    G1.normalized r D b.mass cut key le_rfl price,
    ε/192*b.base.S,le_of_eq (by ring),center V b.base.major,center V b.base.minorLabel,?_,?_⟩⟩
  · exact axesG2 r b.table D.links cut b.base.major b.base.minorLabel
      (pay _ (direct b.base))
  exact axesG2 r b.table D.links cut b.base.minorLabel b.base.major
    (pay _ (reverse b.base))

end
end Erdos104.Anchor.G2
#print axioms Erdos104.Anchor.G2.account