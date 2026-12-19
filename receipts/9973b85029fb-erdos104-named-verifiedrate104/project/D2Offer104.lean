import D2Prepare104
import M2Menu104
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Countable.Basic

/-! Simultaneous realization. The entire menu of a stage is submitted
once. The design scale, tariff, two sparse cutoffs, shrink, gap, and
D4 roots have already been chosen and do not depend on the menu size. -/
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

def sampled {a:Schedule sl γ c τ} (request:ℕ→Ticket) (k:ℕ) (n:Trace a) :=
    k≤n.V.card ∧ (∀ j<k, Answer n.b n.r n.D (request j) n.x n.h) ∧
      ∀ j<k, n.moment j

open Filter

theorem requests : ∃ f:ℕ→Ticket, ∀ (q u:ℚ) (nq:q≠0) (nu:u≠0) (k:ℕ),
    ∃j, f j=query q u nq nu k := by
  let R := {q:ℚ // q≠0}
  let : Nonempty R := ⟨⟨1,one_ne_zero⟩⟩
  obtain ⟨z,h⟩:=exists_surjective_nat (R × R × ℕ)
  refine ⟨fun j=>query (z j).1.val (z j).2.1.val (z j).1.property (z j).2.1.property
     (z j).2.2,?_⟩
  intro q u nq nu k
  obtain ⟨j,a⟩:=h (⟨q,nq⟩,⟨u,nu⟩,k)
  exact ⟨j,by simp only [a]⟩

theorem build {a:Schedule sl γ c τ}
    (take : ∀ (request:ℕ→Ticket) (k:ℕ), 0<k → ∃ n:Trace a, sampled request k n) :
    ∃ n:ℕ→Trace a, Reached n := by
  obtain ⟨q,all⟩:=requests
  choose n ok using fun j:ℕ=>take q (j+1) (Nat.succ_pos _)
  refine ⟨n,⟨?_,?_,?_⟩⟩
  · intro u v nu nv k
    obtain ⟨j,e⟩:=all u v nu nv k
    filter_upwards [eventually_ge_atTop j] with i hi
    have a₀:=(ok i).2.1 j (Nat.lt_succ_of_le hi)
    rw [e] at a₀
    exact a₀
  · intro j
    filter_upwards [eventually_ge_atTop j] with i hi
    exact (ok i).2.2 j (Nat.lt_succ_of_le hi)
  intro N
  filter_upwards [eventually_ge_atTop N] with i hi
  exact hi.trans ((Nat.le_succ i).trans (ok i).1)


set_option maxHeartbeats 1800000 in
theorem realize {ε:ℝ}
    (all:∀L:List Task,∀N:ℕ,M2.ObtainPanel γ τ L N)
    {f:Contract Concrete.slice γ τ ε} {request:ℕ→Ticket} {k:ℕ} (t:Plan f request k) :
    ∃ n:Trace f.a, sampled request k n := by
  obtain ⟨X₁,Y₁,Z₁,xI,yI,zI,H₁,V₁,A₁,U₁,O₁,l₁,⟨b⟩,sep,full,D,sh,large,ready⟩:=
    all t.tasks.toList k
  let : Fintype X₁ := xI
  let : Fintype Y₁ := yI
  let : Fintype Z₁ := zI
  obtain ⟨v⟩:=roster sep full
  obtain ⟨layer⟩:=receive b v D t full sh (fun i hi=>ready i (Finset.mem_toList.mpr hi))
  let n : Trace f.a :=
    {α:=ℕ, E:=_, X:=X₁, Y:=Y₁, Z:=Z₁,
     V:=V₁,A:=A₁,s:=_,H:=H₁,l:=l₁,U:=U₁,O:=O₁,
     M:=M2.jets t.tasks.toList,g:=M2.degrees t.tasks.toList,p:=M2.margins t.tasks.toList,
     b:=b,r:=v,D:=D,full:=full,x:=layer.x,h:=layer.h,pos:=layer.pos,sharp:=layer.sharp}
  exact ⟨n,large,layer.check,layer.moment⟩

theorem sequence (hg:0<γ) (small:γ≤1)
    (all:∀L:List Task,∀N:ℕ,M2.ObtainPanel γ τ L N) :
    ∃ c:ℝ, 0<c ∧ ∃ (a:Schedule Concrete.slice γ c τ) (n:ℕ→Trace a), Reached n := by
  have D₀ : UnitCircleNetwork.T4.QE.Grid.Split Concrete.slice :=
    ⟨Concrete.closed,Concrete.nonreal⟩
  obtain ⟨e,⟨f⟩⟩:=contract D₀ Concrete.large (fun _=>rfl) hg small τ
  refine ⟨e/32,div_pos f.pos (by norm_num),f.a,build ?_⟩
  intro req k pk
  obtain ⟨t⟩:=plan D₀ Concrete.large (fun _=>rfl) hg f req pk
  exact realize all t


end Dial
end
end Erdos104C4.Bridge


namespace Erdos104.M2
open UnitCircleNetwork.T4.QE
open Erdos104C4.Bridge Erdos104C4.Bridge.Dial

theorem sequential (bad:¬Extract.target) (sb:SingleBound) :
    ∃ γ:ℝ, 0<γ ∧ γ≤1 ∧ ∃ τ:ℕ→ℕ, (∀i,0<τ i) ∧
      ∃ c:ℝ, 0<c ∧ ∃ (a:Schedule Concrete.slice γ c τ) (n:ℕ→Dial.Trace a), Reached n := by
  obtain ⟨γ,hg,sm,τ,hτ,L⟩:=menu bad sb
  exact ⟨γ,hg,sm,τ,hτ,Dial.sequence hg sm L⟩

end Erdos104.M2
#print axioms Erdos104C4.Bridge.Dial.build
#print axioms Erdos104C4.Bridge.Dial.sequence
#print axioms Erdos104.M2.sequential
