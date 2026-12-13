import D2Spread104

/-! An arbitrary fixed affine projection of each endpoint law. Neither
conditioned nor unweighted labels are substituted for the record law. -/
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


namespace Strip

variable {K P : Type} [Field K]
    {δ ε η B : ℝ}

def Affords (μ : Law X) (v : P → LocalOrder K) (S : Finset P)
    (x y : X → K) (δ ε : ℝ) : Prop :=
  ∀ (a b u z : P→ℝ) (C : ℝ), 0≤C →
    (∀ i∈S, a i ≠ 0 ∧ u i ≠ 0 ∧ 1/|a i|+1/|u i| ≤ C) →
      Budgeted S (fun i t=>atypical μ (v i) x y (a i*t+b i) (u i*t+z i) δ) (C*ε)

theorem afford_law {μ : Law X} {v : P → LocalOrder K} {S : Finset P}
    {x y : X → K} (hd : 0<δ)
    (h : (∀ i∈S,BddAbove (lengths μ (δ/2) (v i) x y)) ∧
      (∑ i∈S,width μ (δ/2) (v i) x y) ≤ ε*δ^2/5) :
    Affords μ v S x y δ ε := by
  intro a b u z C nn slope
  have e := Budgeted.affine μ v x y a b u z hd nn slope h.1 h.2
  rwa [show 5*C*(ε*δ^2/5)/δ^2=C*ε by field_simp] at e

theorem Affords.pull {μ : Law X} {j : X→Y} {v : P → LocalOrder K} {S : Finset P}
    {x y : Y → K} (aff : Affords (pushed μ j) v S x y δ ε) :
    Affords μ v S (fun i=>x (j i)) (fun i=>y (j i)) δ ε := by
  intro a b u z C nn slope
  exact pushed_bound μ j v x y (fun i t=>a i*t+b i)
    (fun i t=>u i*t+z i) (aff a b u z C nn slope)

variable (b : Panel sl U O l γ τ M g p) (r : Roster l)
    {S : Finset (Spot b.base.K)} {lo hi : Spot b.base.K→ℤ}

def Both (S : Finset (Spot b.base.K)) (μ : Law A) (δ ε : ℝ) : Prop :=
  Affords μ (meters b.base.K) S (fun e=>(b.base.p (r.q e)).1)
    (fun e=>(b.base.p (r.q e)).2) δ (ε*b.base.S) ∧
  Affords μ (meters b.base.K) S (fun e=>(b.base.p (r.u e)).1)
    (fun e=>(b.base.p (r.u e)).2) δ (ε*b.base.S)

def Fits (f : Limits γ δ ε η B) (g p n : ℕ) :=
  Erdos104.Sampling.degree (Fin f.d) ≤ g ∧ f.r ≤ p ∧ f.n ≤ n

omit [Fintype X] in
theorem disk_price {μ : Law A} (aff : Both b r S μ δ (1/64)) :
    Budgeted S (diskTest r b.base μ δ) (b.base.S/32) := by
  have h := aff.1 (fun _=>1) (fun i=>(b.base.m i:ℝ)) (fun _=>-1)
    (fun i=>-(b.base.m i:ℝ)) 2 (by norm_num) (by intro i _;norm_num)
  have eq (i) (t : ℝ) : t + (b.base.m i:ℝ) = b.base.m i + t := add_comm _ _
  have eq' (i) (t : ℝ) : -1*t + -(b.base.m i:ℝ) = -((b.base.m i:ℝ)+t) := by ring
  simpa only [one_mul,eq',eq,show (2:ℝ)*(1/64*b.base.S)=b.base.S/32 by ring] using! h

variable [DecidableEq α] (D : A0.Design A s V γ)

set_option maxHeartbeats 1500000 in
omit [Fintype X] in
theorem twoRoles (hd : 0<δ) (f : Limits γ δ ε η B) (ok : Fits f g p V.card)
    (w : Erdos104.Anchor.Frame.Window b.base S lo hi)
    {cut : b.base.Site → Bool} {key : b.base.Site → Erdos104.Anchor.Frame.Name V}
    (W : span w cut ≤ B*b.base.S)
    (J : debt w cut key ≤ η*(V.card:ℝ)^2*b.base.S) :
    Both b r S (flat A D.links) δ ε := by
  obtain ⟨q',r'⟩ := b.requested ok.1 ok.2.1
  have q := q' univ
  have z := r' univ
  rw [← funext b.ground.q] at q
  rw [← funext b.ground.r] at z
  have aq := widths w cut key f hd ok.2.2 W J l.q r.sep.q l.vertQ
    (pushed (flat A D.links) r.y) (marginal_Q r D D.pos) q
  have az := widths w cut key f hd ok.2.2 W J l.r r.sep.r l.vertR
    (pushed (flat A D.links) r.z) (marginal_R r D D.pos) z
  exact ⟨(afford_law hd aq).pull, (afford_law hd az).pull⟩

end Strip
end
end Erdos104C4.Bridge
#print axioms Erdos104C4.Bridge.Strip.twoRoles
#print axioms Erdos104C4.Bridge.Strip.disk_price
