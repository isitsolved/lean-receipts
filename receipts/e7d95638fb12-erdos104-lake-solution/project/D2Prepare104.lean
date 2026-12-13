import D2Trace104
import SignedAccount104

/-! Charging an arbitrary finite list of slopes costs only a finite
union of panel tasks (codes, degrees, margins and size thresholds).
All G2 and G3 constants are fixed without referencing the sample. -/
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


open Erdos104 Erdos104.Sampling Erdos104.Sampling.Sweep Erdos104Valuation
open Erdos104.Anchor.Roster


namespace Dial

variable [DecidableEq α] (b : Panel sl U O l γ τ M g p) (r : Roster l)
    (D : A0.Design A s V γ) {S : Finset (Spot b.base.K)}
    {lo hi : Spot b.base.K→ℤ}
    {δ ε η B : ℝ}


structure Invoice (sl:RealSlice ℂ) (γ:ℝ) (τ:ℕ→ℕ) (β δ:ℝ) (t:Ticket) where
  left : G2.Tariff sl γ τ (guardWidth γ β t.a) (chargeAxis δ t.η t.a)
  right : G2.Tariff sl γ τ (guardWidth γ β t.u) (chargeAxis δ t.η t.u)
  both : Strip.Pass sl γ τ t.η (threshold t δ)

theorem invoice (D₀:UnitCircleNetwork.T4.QE.Grid.Split sl) (big:Large ℂ) (conj:∀z,sl.star z=Star.star z)
    (hg:0<γ) (τ:ℕ→ℕ) {β:ℝ} (hp:0<β) (hd:0<δ) (t:Ticket) :
    Nonempty (Invoice sl γ τ β δ t) := by
  have a:=t.left
  have u:=t.right
  have e:=t.pos
  exact ⟨⟨Classical.choice (G2.tariff D₀ big conj hg τ (guard_pos hp t.a)
      (show 0<chargeAxis δ t.η t.a by unfold chargeAxis;positivity)),
    Classical.choice (G2.tariff D₀ big conj hg τ (guard_pos hp t.u)
      (show 0<chargeAxis δ t.η t.u by unfold chargeAxis;positivity)),
    Classical.choice (Strip.test D₀ big conj hg τ t.pos (threshold_pos t hd))⟩⟩

def Invoice.tasks {β:ℝ} {t:Ticket} (i:Invoice sl γ τ β δ t) : Finset Task :=
  {i.left.task,i.right.task,i.both.task}

theorem approve {β:ℝ} {t:Ticket} (i:Invoice sl γ τ β δ t)
    (sh:M1.sharp s A U)
    (ok:∀j∈i.tasks,Ready j M g p V.card)
    (w:Erdos104.Anchor.Frame.Window b.base S lo hi) :
    Order b r D S β δ t :=
  ⟨i.left.axes b r D sh (ok _ (by simp [Invoice.tasks])),
   i.right.axes b r D sh (ok _ (by simp [Invoice.tasks])),
   i.both.read b r D sh (ok _ (by simp [Invoice.tasks])) w⟩

structure Contract (sl:RealSlice ℂ) (γ:ℝ) (τ:ℕ→ℕ) (ε:ℝ) where
  pos : 0<ε
  account : G2.Receipt sl γ τ ε
  price : Strip.Pass sl γ τ ε (1/64)
  a : Schedule sl γ (ε/32) τ

theorem contract (D₀:UnitCircleNetwork.T4.QE.Grid.Split sl) (big:Large ℂ) (conj:∀z,sl.star z=Star.star z)
    (hg:0<γ) (small:γ≤1) (τ:ℕ→ℕ) : ∃ε, Nonempty (Contract sl γ τ ε) := by
  obtain ⟨e,h,⟨v⟩⟩:=G2.account D₀ big conj hg small τ
  exact ⟨e,⟨⟨h,v,Classical.choice (Strip.test D₀ big conj hg τ h (by norm_num)),
    Classical.choice (schedule D₀ big τ hg (by positivity))⟩⟩⟩

def Contract.tasks (f:Contract sl γ τ ε) : Finset Task :=
  {f.a.first,f.a.second,f.account.first,f.account.second,f.price.task}

include r D in
theorem room_paid (f:Contract sl γ τ ε) (sh:M1.sharp s A U)
    (ready:∀i∈f.tasks,Ready i M g p V.card)
    (w:Erdos104.Anchor.Frame.Window b.base S lo hi) : ε/32*b.base.S≤room b S := by
  obtain ⟨c⟩:=f.account.read b r D sh (ready _ (by simp [Contract.tasks]))
    (ready _ (by simp [Contract.tasks])) w
  exact Strip.realJoint b r D w f.pos c
    (f.price.read b r D sh (ready _ (by simp [Contract.tasks])) w)

structure Plan (f:Contract sl γ τ ε) (request:ℕ→Ticket) (k:ℕ) where
  pos : 0<k
  i : ∀ j, Invoice sl γ τ f.a.b (headPrice f.a k) (request j)

variable {f:Contract sl γ τ ε} {request:ℕ→Ticket} {k:ℕ}

theorem plan (D₀:UnitCircleNetwork.T4.QE.Grid.Split sl) (big:Large ℂ) (conj:∀z,sl.star z=Star.star z)
    (hg:0<γ) (f:Contract sl γ τ ε) (request:ℕ→Ticket) (pk:0<k) :
    Nonempty (Plan f request k) := by
  have hc:0<ε/32:=div_pos f.pos (by norm_num)
  exact ⟨⟨pk,fun j=>Classical.choice (invoice D₀ big conj hg τ f.a.cut
    (headPrice_pos (a:=f.a) (k:=k) hc) (request j))⟩⟩

def Plan.tasks (t:Plan f request k) : Finset Task :=
  f.tasks ∪ (range k).biUnion (fun j=>(t.i j).tasks)

set_option maxHeartbeats 1400000 in
theorem receive (t:Plan f request k) (full:Complete l) (sh:M1.sharp s A U)
    (ready:∀i∈t.tasks,Ready i M g p V.card) :
    Nonempty (Layer b r D f.a request k (book b)) := by
  have z:∀i∈f.tasks,Ready i M g p V.card :=
    fun i hi=>ready i (mem_union_left _ hi)
  have w:=b.base.symmetric (book_pos b)
  have h:=room_paid b r D f sh z w
  exact seat b r D f.a (div_pos f.pos (by norm_num)) full
    (z _ (by simp [Contract.tasks])) (z _ (by simp [Contract.tasks]))
    (Subset.refl _) w h request t.pos
    (fun j hj=>approve b r D (t.i j) sh
      (fun i hi=>ready i (mem_union_right _ (mem_biUnion.mpr ⟨j,mem_range.mpr hj,hi⟩))) w)

end Dial
end
end Erdos104C4.Bridge

#print axioms Erdos104C4.Bridge.Dial.receive
