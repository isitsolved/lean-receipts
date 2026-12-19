import D2Guard104
import D2Rows104
import D2Test104

/-! A single nonzero pair of slopes and one tolerance. The two scalar
tests use different signs on the signed axis. Each is costed uniformly
over all three role labels; the joint tests use only the Q and R laws. -/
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

theorem raise {P:Type} {S:Finset P} {f:P→ℝ→Prop} {a z:ℝ}
    (h:Budgeted S f a) (e:a≤z) : Budgeted S f z := by
  obtain ⟨m,t,w⟩:=h
  exact ⟨m,t,w.trans e⟩

def chargeAxis (δ η q:ℝ) := δ*η*|q|/12

theorem scalar (inc:book b⊆S) {β:ℝ} (pos:0<β) (hp:0<η) (right:Bool)
    {q:ℝ} (nq:q≠0)
    (cost:Budget b r D (guardWidth γ β q) (chargeAxis δ η q)) :
    ∃ f:Spot b.base.K→ℝ→Prop, Budgeted S f (δ*b.base.S/4) ∧
      ∀ x∈S,∀h:ℝ, 0<h → β≤density b x h → ¬ f x h → Good b r D right x (q*h) η := by
  obtain ⟨L,size,all⟩:=guard b r.sep inc pos q right
  obtain ⟨center,e⟩:=cost L size right
  obtain ⟨R,count,yes⟩:=rows b r D e hp
  refine ⟨blocked b R right q,raise (charge_blocked b S R right q) ?_,?_⟩
  · apply (mul_le_mul_of_nonneg_right count (by positivity : 0≤1/|q|)).trans_eq
    have n : 0 < |q| := abs_pos.mpr nq
    unfold chargeAxis
    field_simp
    ring
  intro x hx h p d free
  exact good_of_paid b r D hp.le (yes _ (all x hx h p d) (unblocked b nq free))

structure Ticket where
  a : ℝ
  u : ℝ
  η : ℝ
  left : a≠0
  right : u≠0
  pos : 0<η

def expense (t:Ticket) := 1/|t.a|+1/|t.u|

theorem expense_pos (t:Ticket) : 0<expense t := by
  have l := t.left
  have r := t.right
  unfold expense
  positivity

def threshold (t:Ticket) (δ:ℝ) := δ/(4*expense t)

theorem threshold_pos (t:Ticket) (h:0<δ) : 0<threshold t δ := by
  have := expense_pos t
  unfold threshold
  positivity

def crossing (t:Ticket) (i:A→α) (x:Spot b.base.K) (h:ℝ) :=
  atypical (flat A D.links) (meters b.base.K x)
    (fun e=>(b.base.p (i e)).1) (fun e=>(b.base.p (i e)).2)
    (t.a*h + (b.base.m x:ℝ)) (t.u*h + -(b.base.m x:ℝ)) t.η

structure Answer (t:Ticket) (x:Spot b.base.K) (h:ℝ) : Prop where
  first : Good b r D false x (t.a*h) t.η
  second : Good b r D true x (t.u*h) t.η
  q : ¬crossing b D t r.q x h
  u : ¬crossing b D t r.u x h

structure Order (S:Finset (Spot b.base.K)) (β δ:ℝ) (t:Ticket) : Prop where
  left : Budget b r D (guardWidth γ β t.a) (chargeAxis δ t.η t.a)
  right : Budget b r D (guardWidth γ β t.u) (chargeAxis δ t.η t.u)
  both : Strip.Both b r S (flat A D.links) t.η (threshold t δ)

omit [Fintype X] in
theorem pair_price {t:Ticket} {i:A→α}
    (e:Strip.Affords (flat A D.links) (meters b.base.K) S
      (fun a=>(b.base.p (i a)).1) (fun a=>(b.base.p (i a)).2) t.η
      (threshold t δ*b.base.S)) :
    Budgeted S (crossing b D t i) (δ*b.base.S/4) := by
  have h:=e (fun _=>t.a) (fun x=>(b.base.m x:ℝ))
    (fun _=>t.u) (fun x=>-(b.base.m x:ℝ)) (expense t)
    (expense_pos t).le (fun _ _=>⟨t.left,t.right,le_rfl⟩)
  have eq : expense t*(threshold t δ*b.base.S)=δ*b.base.S/4 := by
    have := expense_pos t
    unfold threshold
    field_simp
  rw [eq] at h
  exact h

set_option maxHeartbeats 1200000 in
theorem collect (inc:book b⊆S) {β:ℝ} (pos:0<β) {t:Ticket} (e:Order b r D S β δ t) :
    ∃ f:Spot b.base.K→ℝ→Prop, Budgeted S f (δ*b.base.S) ∧
      ∀ x∈S,∀h:ℝ, 0<h → β≤density b x h → ¬ f x h → Answer b r D t x h := by
  obtain ⟨f,pf,gf⟩:=scalar b r D inc pos t.pos false t.left e.left
  obtain ⟨g,pg,gg⟩:=scalar b r D inc pos t.pos true t.right e.right
  have a:=pair_price b D (i:=r.q) e.both.1
  have z:=pair_price b D (i:=r.u) e.both.2
  refine ⟨_,raise ((pf.add pg).add (a.add z)) (le_of_eq (by ring)),?_⟩
  intro x hx h ph d k
  exact ⟨gf x hx h ph d (fun y=>k (.inl (.inl y))),
    gg x hx h ph d (fun y=>k (.inl (.inr y))),
    fun y=>k (.inr (.inl y)),fun y=>k (.inr (.inr y))⟩

end Dial
end
end Erdos104C4.Bridge

#print axioms Erdos104C4.Bridge.Dial.collect
