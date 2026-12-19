import D2Tail104
import Panel104

/-! Two sparse tails from one physical panel. All finite fees are selected
up front. Both tests retain the same record weights, spots and positions. -/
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


theorem count_eq (sep : Separate l) (cover : Complete l) :
    records univ univ univ H = (A.card:ℝ) := by
  have e := sep.bill_eq (Up:=univ) (Vq:=univ) (Wr:=univ) cover
    (fun _ _ _ _ => ⟨mem_univ _,mem_univ _,mem_univ _⟩) (fun _ => (1:ℝ))
  simpa only [sum_const,nsmul_eq_mul,mul_one,records] using e

structure Task where
  k : ℕ
  d : ℕ
  r : ℕ
  n : ℕ
  ok : 2<k

def Ready (t : Task) (M : Finset ℕ) (g p n : ℕ) :=
  t.k∈M ∧ t.d ≤ g ∧ t.r ≤ p ∧ t.n ≤ n

def rareAt (sl : RealSlice ℂ) (γ : ℝ) (τ : ℕ → ℕ)
    (t : Task) (a ε : ℝ) :=
  ∀ {α E X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {H : X → Y → Z → Prop} {V : Finset α} {A : Finset E} {s : E → Finset α}
    {U : α → ℂ × ℂ} {O : E → ℂ × ℂ} {l : Seats V A s H}
    {M : Finset ℕ} {g p : ℕ} (b : Panel sl U O l γ τ M g p),
  Separate l → Complete l → Ready t M g p V.card →
  ∀ (mesh : Mesh I (Spot b.base.K)) (x : ℝ), x ≤ a →
    Erdos104.D6.small mesh.L (fun i => 2*mesh.w i)
      (fun i => proportion b.base l univ univ univ (mesh.π i) (mesh.h i)) x ≤ ε*b.base.S

theorem rareOne (D : Grid.Split sl) (big : Large ℂ) (τ : ℕ → ℕ)
    (hγ : 0<γ) {ε : ℝ} (he : 0<ε) :
    ∃ t : Task, ∃ a : ℝ, 0<a ∧ rareAt sl γ τ t a ε := by
  obtain ⟨k,hk,f⟩ := tail D big he hγ
  obtain ⟨p,t,N,β,_,hb,y⟩ := f k le_rfl (τ k)
  refine ⟨⟨k,t,p,N,hk⟩,β,hb,?_⟩
  intro α E X Y Z I _ _ _ H V A s U O l M g r b sep full ok mesh x hx
  obtain ⟨inM,sg,sr,sN⟩ := ok
  obtain ⟨q,w⟩ := b.requested sg sr
  have size : γ*(V.card:ℝ)^2 ≤ 3*records univ univ univ H := by
    rw [count_eq sep full]
    exact b.mass
  exact y sN b.table b.off (b.run k inM) l (b.aligned k inM) mesh
    univ univ univ (q _) (w _) b.minimum size x hx

structure Duplex (sl : RealSlice ℂ) (γ c : ℝ) (τ : ℕ → ℕ) where
  first : Task
  second : Task
  a : ℝ
  b : ℝ
  pos : 0<a
  cut : 0<b
  order : b≤a
  cap : a≤1
  t1 : rareAt sl γ τ first a (c/2)
  t2 : rareAt sl γ τ second b (c*a/8)

theorem two (D : Grid.Split sl) (big : Large ℂ) (τ : ℕ → ℕ)
    (hγ : 0<γ) (hc : 0<c) : Nonempty (Duplex sl γ c τ) := by
  obtain ⟨t,a,ha,h₁⟩ := rareOne D big τ hγ (show 0<c/2 by positivity)
  let x := min a 1
  have hx : 0<x := lt_min ha zero_lt_one
  obtain ⟨j,b,hb,h₂⟩ := rareOne D big τ hγ (show 0<c*x/8 by positivity)
  refine ⟨⟨t,j,x,min x b,hx,lt_min hx hb,min_le_left ..,min_le_right ..,?_,?_⟩⟩
  · intro α E X Y Z I _ _ _ H V A s U O l M g p Q a d z m r u
    exact h₁ Q a d z m r (u.trans (min_le_left ..))
  intro α E X Y Z I _ _ _ H V A s U O l M g p Q a d z m r u
  exact h₂ Q a d z m r (u.trans (min_le_right ..))

variable (b : Panel sl U O l γ τ M g p)
def density (x : Spot b.base.K) (t : ℝ) :=
  proportion b.base l univ univ univ x t

theorem DuoPaid (t : Duplex sl γ c τ)
    (sep : Separate l) (full : Complete l)
    (ok₁ : Ready t.first M g p V.card) (ok₂ : Ready t.second M g p V.card)
    (mesh : Mesh I (Spot b.base.K)) :
    Erdos104.D6.small mesh.L (fun i => 2*mesh.w i)
      (fun i => density b (mesh.π i) (mesh.h i)) t.a ≤ c*b.base.S/2 ∧
    Erdos104.D6.small mesh.L (fun i => 2*mesh.w i)
      (fun i => density b (mesh.π i) (mesh.h i)) t.b ≤ c*t.a*b.base.S/8 := by
  exact ⟨(t.t1 b sep full ok₁ mesh t.a le_rfl).trans_eq (by ring),
    (t.t2 b sep full ok₂ mesh t.b le_rfl).trans_eq (by ring)⟩

end
end Erdos104C4.Bridge
#print axioms Erdos104C4.Bridge.two
#print axioms Erdos104C4.Bridge.DuoPaid
