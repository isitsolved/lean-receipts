import D2Records104

/-! D6 layers: both observables live on the same interior sampling
windows. All arbitrary tests and costs commute with this refinement. -/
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


open Erdos104.Sampling.Sweep Erdos104.D6

variable (b : Panel sl U O l γ τ M g p)

structure Sheet (b : Panel sl U O l γ τ M g p) (t : ℝ)
    (S : Finset (Spot b.base.K)) where
  L : Spot b.base.K → Finset Tile
  left : Ledger (actual H) (fun r => discAt b r - 4) 1 S (meters b.base.K) L
  right : Ledger (actual H) (discAt b) t S (meters b.base.K) L

def sheet (t : ℝ) (S : Finset (Spot b.base.K)) : Sheet b t S :=
  let w := partition (actual H) (discAt b) t S (meters b.base.K)
  ⟨Classical.choose w, (Classical.choose_spec w).1,(Classical.choose_spec w).2⟩

namespace Sheet
variable {b} {t : ℝ} {S : Finset (Spot b.base.K)} (f : Sheet b t S)

theorem grid (x : Spot b.base.K) (hx : x∈S) : Grid (f.L x) := by
  obtain ⟨_,w⟩ := f.left.frame x hx
  exact w.grid

theorem lower (x : Spot b.base.K) (hx : x∈S) :
    ∀ i∈f.L x, 0 ≤ i.1 := by
  obtain ⟨_,w⟩ := f.left.frame x hx
  exact w.left

def measure := midpointMesh S f.L f.grid f.lower

def adjust (z : Stage (Spot b.base.K)) : Stage (Spot b.base.K) where
  S := S
  L := f.L
  grid := f.grid
  E := z.E
  D2 := z.D2
  C4 := z.C4
  bD := z.bD
  bC := z.bC
  tests := z.tests
  tails := z.tails
  cost := z.cost
  fees := z.fees

def stage (sep : Separate l) (ht : 0<t) (z : Stage (Spot b.base.K)) :
    Layers (Spot b.base.K) where
  raw := f.adjust z
  d := density b
  e := shifted b t
  positive j hj i hi _ q := (f.lower j hj i hi).trans_lt q.1
  stable j hj i hi u q _ := by
    rw [density_eq,density_eq]
    exact ⟨f.left.same zero_lt_one (fun _ hr => (four_off b sep hr).2) hj hi q,
      f.right.same ht (fun _ hr => (four_off b sep hr).1) hj hi q⟩

variable (sep : Separate l) (ht : 0<t) (z : Stage (Spot b.base.K))

theorem fullD (inc : book b ⊆ S) :
    Erdos104.D6.total (f.stage sep ht z).all Layers.wt (f.stage sep ht z).dx =
      principalMass b S := by
  have a := (ledger_identity f.left f.right ht (Link.complete b.base.K S) (book_values sep inc)).1
  change Erdos104.D6.total (S.sigma f.L) (fun i => len i.2)
    (fun i => density b i.1 (mid i.2)) = _
  simp only [density_eq]
  exact a

theorem fullE (inc : book b ⊆ S) :
    Erdos104.D6.total (f.stage sep ht z).all Layers.wt (f.stage sep ht z).ex * t =
      principalMass b S :=
  (ledger_identity f.left f.right ht (Link.complete b.base.K S) (book_values sep inc)).2

theorem weight :
    (fun i => 2 * f.measure.w i) =
      (Layers.wt : (Σ _ : Spot b.base.K,Tile) → ℝ) := by
  funext i
  change 2*(len i.2/2) = len i.2
  ring

theorem tails (d : Duplex sl γ c τ) (full : Complete l)
    (ok₁ : Ready d.first M g p V.card) (ok₂ : Ready d.second M g p V.card) :
    small (f.stage sep ht z).all Layers.wt (f.stage sep ht z).dx d.a ≤ c*b.base.S/2 ∧
    small (f.stage sep ht z).all Layers.wt (f.stage sep ht z).dx d.b ≤ c*d.a*b.base.S/8 := by
  have h := DuoPaid b d sep full ok₁ ok₂ f.measure
  rw [f.weight] at h
  exact h

theorem valid (d : Duplex sl γ c τ) (full : Complete l)
    (ok₁ : Ready d.first M g p V.card) (ok₂ : Ready d.second M g p V.card)
    (inc : book b ⊆ S) (fat : c*b.base.S ≤ room b S)
    (delta : (1-t)*principalMass b S ≤ t*(c*d.a*b.base.S/8)) :
    Inputs (f.stage sep ht z).all Layers.wt (f.stage sep ht z).dx (f.stage sep ht z).ex
      d.a d.b c b.base.S := by
  have idD := f.fullD sep ht z inc
  have idE := f.fullE sep ht z inc
  obtain ⟨u,v⟩ := f.tails sep ht z d full ok₁ ok₂
  refine ⟨?_,?_,?_,?_,d.pos,d.cut,d.order,?_,u,v,?_⟩
  · rintro ⟨p,i⟩ hi
    obtain ⟨a,k⟩ := mem_sigma.mp hi
    exact sub_nonneg.mpr ((f.grid p a).pos i k).le
  · intro i _
    change 0 ≤ density b i.1 (mid i.2)
    rw [density_eq]
    exact (rate_mem ..).1
  · intro i _
    change density b i.1 (mid i.2) ≤ 1
    rw [density_eq]
    exact (rate_mem ..).2
  · intro i _
    exact (rate_mem (actual H) (meters b.base.K) (discAt b) t i.1 (mid i.2)).1
  · rw [idD,←room_eq b sep full]
    exact fat
  rw [idD]
  exact close_to_one ht idE delta

end Sheet

end
end Erdos104C4.Bridge
#print axioms Erdos104C4.Bridge.Sheet.valid
