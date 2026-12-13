import D2Seat104

/-! Protocol exported to K0: one position, one height and one law
survive the entire finite family of tests. Slopes are not randomized. -/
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
open Filter

structure Trace {sl:RealSlice ℂ} {γ c:ℝ} {τ:ℕ→ℕ} (a:Schedule sl γ c τ) where
  α : Type
  E : Type
  X : Type
  Y : Type
  Z : Type
  [eq : DecidableEq α]
  [fx : Fintype X]
  [fy : Fintype Y]
  [fz : Fintype Z]
  V : Finset α
  A : Finset E
  s : E→Finset α
  H : X→Y→Z→Prop
  l : Seats V A s H
  U : α→ℂ × ℂ
  O : E→ℂ × ℂ
  M : Finset ℕ
  g : ℕ
  p : ℕ
  b : Panel sl U O l γ τ M g p
  r : Roster l
  D : A0.Design A s V γ
  full : Complete l
  x : Spot b.base.K
  h : ℝ
  pos : 0<h
  sharp : D6.window a.b a.ρ (density b x h) (shifted b a.t x h)

attribute [instance] Trace.eq Trace.fx Trace.fy Trace.fz

def query (q u:ℚ) (nq:q≠0) (nu:u≠0) (k:ℕ) : Ticket where
  a := (q:ℝ)
  u := (u:ℝ)
  η := 1/((k:ℝ)+1)
  left := by exact_mod_cast nq
  right := by exact_mod_cast nu
  pos := by positivity

namespace Trace
variable {a:Schedule sl γ c τ} (m:Trace a)

def check (q u:ℚ) (nq:q≠0) (nu:u≠0) (k:ℕ) :=
  Answer m.b m.r m.D (query q u nq nu k) m.x m.h

def moment (j:ℕ) := ¬loss m.b m.r m.D (reserve a) j m.x m.h

abbrev μ := flat m.A m.D.links
abbrev v := meters m.b.base.K m.x
abbrev offset : ℝ := m.b.base.m m.x
abbrev d := density m.b m.x m.h
abbrev e := shifted m.b a.t m.x m.h
abbrev P := m.b.base.p ∘ m.l.p
abbrev Q := m.b.base.p ∘ m.l.q
abbrev R := m.b.base.p ∘ m.l.r

theorem high : a.b ≤ m.d := m.sharp.1
theorem gap : a.ρ*a.b < m.d+m.d^2-m.e := m.sharp.2

end Trace

structure Reached {sl:RealSlice ℂ} {γ c:ℝ} {τ:ℕ→ℕ} {a:Schedule sl γ c τ}
    (n:ℕ→Trace a) : Prop where
  check : ∀ (q u:ℚ) (nq:q≠0) (nu:u≠0) (k:ℕ), ∀ᶠ m in atTop, (n m).check q u nq nu k
  moment : ∀ j:ℕ, ∀ᶠ m in atTop, (n m).moment j
  size : ∀ N:ℕ, ∀ᶠ m in atTop, N ≤ (n m).V.card

end Dial
end
end Erdos104C4.Bridge

#check Erdos104C4.Bridge.Dial.Reached
