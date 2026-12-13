import D2Hinge104

/-! One tariff, one jet order and a single signed-layer threshold
for all three oriented pairs. No assumption of a clearance record on P. -/
namespace Erdos104C4.Bridge
open Erdos104.OrderDet Erdos104.A1 Erdos104.Anchor CapScaleVal101
open Link Finset UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4
open UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical

variable {α E X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {H : X → Y → Z → Prop} {V : Finset α} {A : Finset E} {s : E → Finset α}
    {U : α → ℂ × ℂ} {O : E → ℂ × ℂ} {γ c : ℝ} {l : Seats V A s H}
    {sl : RealSlice ℂ} {τ : ℕ → ℕ} {M : Finset ℕ} {g p : ℕ}


def cycleSeats (l : Seats V A s H) : Seats V A s (rotH H) where
  p := l.q
  q := l.r
  r := l.p
  c y z x := l.c x y z
  vertP := l.vertQ
  vertQ := l.vertR
  vertR := l.vertP
  edge y z x t := l.edge x y z t
  labels y z x t i := by rw [l.labels x y z t i];tauto

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem cycle_sep (u : Separate l) : Separate (cycleSeats l) :=
  ⟨u.q,u.r,u.p,u.qr,fun z x => (u.pr x z).symm,fun y x => (u.pq x y).symm⟩

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem cycle_ground {K : Type} [Field K] {d : α → K × K} {f : E → K × K}
    {v : K →+* ℂ} {J : Realization ℂ H} (g : Ground l d f v J) :
    Ground (cycleSeats l) d f v (rotateR J) :=
  ⟨g.q,g.r,g.p,fun y z x t => g.c x y z t⟩

def threeBills (b : Panel sl U O l γ τ M g p)
    (L : Finset b.base.Site) (ε : ℝ) :=
  (∑ i∈L, hits H (fun _ y z => b.base.active i (l.q y) (l.r z))) ≤
    ε*(V.card:ℝ)^2*b.base.S ∧
  (∑ i∈L, hits H (fun x _ z => b.base.active i (l.r z) (l.p x))) ≤
    ε*(V.card:ℝ)^2*b.base.S ∧
  (∑ i∈L, hits H (fun x y _ => b.base.active i (l.p x) (l.q y))) ≤
    ε*(V.card:ℝ)^2*b.base.S

structure Triple (sl : RealSlice ℂ) (γ : ℝ) (τ : ℕ → ℕ) (ε : ℝ) where
  task : Task
  den : ℕ
  pos : 0<den
  read : ∀ {α E X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq α]
    {H : X → Y → Z → Prop} {V : Finset α} {A : Finset E} {s : E → Finset α}
    {U : α → ℂ × ℂ} {O : E → ℂ × ℂ} {l : Seats V A s H}
    {M : Finset ℕ} {g p : ℕ} (b : Panel sl U O l γ τ M g p),
    Separate l → Erdos104.A0.Design A s V γ → Erdos104.M1.sharp s A U →
    Ready task M g p V.card → ∀ L : Finset b.base.Site, thin b.base den L → threeBills b L ε

set_option maxHeartbeats 2600000 in
theorem signed (D : Grid.Split sl) (big : Large ℂ)
    (conj : ∀ z, sl.star z = Star.star z) (γ : ℝ) (τ : ℕ → ℕ)
    {ε : ℝ} (hε : 0<ε) : Nonempty (Triple sl γ τ ε) := by
  obtain ⟨k,hk,f⟩ := Bridge.choose D big conj γ (show 0<ε/8 by positivity)
  obtain ⟨d,p,t,N,hd,_,cut⟩ := f k le_rfl (τ k)
  refine ⟨⟨⟨k,t,p,N,hk⟩,d,hd,?_⟩⟩
  intro α E X Y Z _ _ _ _ H V A s U O l M g r b sep design sharp ready L few
  have inM : k∈M := ready.1
  have hn : N ≤ V.card := ready.2.2.2
  let i := b.run k inM
  have al := b.aligned k inM
  obtain ⟨off₂,off₃⟩ := b.rotate sep sharp
  have c₁ := cut hn b.table b.off i l al (signedMesh L)
  have c₂ := cut hn b.table.rot off₂ i (cycleSeats l) (cycle_ground al) (signedMesh L)
  have c₃ := cut hn b.table.rot.rot off₃ i (cycleSeats (cycleSeats l))
    (cycle_ground (cycle_ground al)) (signedMesh L)
  refine ⟨pay_hit i l L sep design few c₁,?_,?_⟩
  · refine le_trans ?_ (pay_hit i (cycleSeats l) L (cycle_sep sep) design few c₂)
    apply le_of_eq
    unfold hitsSum
    exact sum_congr rfl fun _ _ => hits_rotate _
  refine le_trans ?_ (pay_hit i (cycleSeats (cycleSeats l)) L (cycle_sep (cycle_sep sep))
    design few c₃)
  apply le_of_eq
  unfold hitsSum
  exact sum_congr rfl fun _ _ => (hits_rotate _).trans (hits_rotate _)

end
end Erdos104C4.Bridge
#print axioms Erdos104C4.Bridge.signed
