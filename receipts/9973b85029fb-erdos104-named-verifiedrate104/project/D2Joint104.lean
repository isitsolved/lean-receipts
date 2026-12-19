import D2Marginal104

/-! A bad joint label at an integer cell spoils the entire open unit
interval. An endpoint or a midpoint atom is never charged by itself. -/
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


def unitTile (t : ℤ) : Tile := ((t:ℝ),(t:ℝ)+1)

theorem integerGrid (U : Finset ℤ) : Erdos104.Sampling.Sweep.Grid (U.image unitTile) := by
  constructor
  · intro i hi
    obtain ⟨z,_,rfl⟩ := mem_image.mp hi
    change (z:ℝ)<z+1
    linarith
  intro i hi j hj ne
  obtain ⟨x,_,rfl⟩ := mem_image.mp hi
  obtain ⟨y,_,rfl⟩ := mem_image.mp hj
  have h : x ≠ y := fun e => ne (congrArg unitTile e)
  rcases lt_or_gt_of_ne h with e|e
  · exact .inl (show (x:ℝ)+1≤y by exact_mod_cast (show x+1≤y by omega))
  exact .inr (show (y:ℝ)+1≤x by exact_mod_cast (show y+1≤x by omega))

theorem interval_toll {δ : ℝ} {R : ℝ → Prop}
    (price : Calibrated R δ) (L : Finset ℤ) (P : ℤ → Prop)
    (force : ∀ t∈L,P t → ∀ u,(t:ℝ)<u → u<t+1 → R u)
    (w : ℤ → ℝ) (small : ∀ t∈L,w t≤1) :
    (∑ t∈L, w t*D3.bit (P t)) ≤ δ := by
  let M := L.filter P
  have b := price.budget (M.image unitTile) (integerGrid M) (by
    intro i hi u hu
    obtain ⟨t,h,rfl⟩ := mem_image.mp hi
    exact force t (mem_filter.mp h).1 (mem_filter.mp h).2 _ hu.1 hu.2)
  have inj : Function.Injective unitTile := by
    intro i j eq
    exact Int.cast_injective (α:=ℝ) (congrArg Prod.fst eq)
  rw [sum_image inj.injOn] at b
  simp only [D3.bit,mul_ite,mul_one,mul_zero,←sum_filter]
  refine le_trans (sum_le_sum ?_) b
  intro i hi
  simpa only [unitTile,len,add_sub_cancel_left] using small i (mem_filter.mp hi).1

theorem cells_toll {P : Type} {T : Finset P} {lo hi : P→ℤ} {δ : ℝ}
    {R : P→ℝ→Prop} (price : Budgeted T R δ)
    (bad : Site P → Prop) (w : Site P → ℝ)
    (small : ∀ i∈cells T lo hi,w i≤1)
    (force : ∀ i∈cells T lo hi,bad i →
      ∀ u,(i.2:ℝ)<u → u < i.2+1 → R i.1 u) :
    (∑ i∈cells T lo hi, w i*D3.bit (bad i)) ≤ δ := by
  obtain ⟨a,b,e⟩ := price
  rw [cells,sum_sigma]
  refine (sum_le_sum ?_).trans e
  intro p hp
  exact interval_toll (b p hp) (Ico (lo p) (hi p)) (fun t => bad ⟨p,t⟩)
    (fun t ht => force _ (mem_sigma.mpr ⟨hp,ht⟩))
    (fun t => w ⟨p,t⟩) (fun t ht => small _ (mem_sigma.mpr ⟨hp,ht⟩))

variable {k h : ℕ} (r : Roster l) (d : Erdos104.Anchor.Frame V A s U O k h γ)
    (μ : Law A) (δ : ℝ)

def jointFail (t : d.Site) :=
  ¬ D3.Joint μ (r.primary d t) (r.secondary d t) δ

def diskTest (p : Spot d.K) (u : ℝ) :=
  atypical μ (meters d.K p) (fun e => (d.p (r.q e)).1) (fun e => (d.p (r.q e)).2)
    ((d.m p:ℝ)+u) (-((d.m p:ℝ)+u)) δ

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem jointBill {T : Finset (Spot d.K)} {lo hi : Spot d.K→ℤ}
    (pos : 0<δ) (w : d.Site→ℝ) (small : ∀ i∈cells T lo hi,w i≤1)
    (toll : Budgeted T (diskTest r d μ δ) (d.S/32)) :
    (∑ i∈cells T lo hi, w i * D3.bit (jointFail r d μ δ i)) ≤ d.S/32 := by
  refine cells_toll toll _ _ small ?_
  intro t _ failed u low high
  by_contra works
  exact failed (r.joint d μ t pos.le low high works)

end
end Erdos104C4.Bridge
#print axioms Erdos104C4.Bridge.jointBill
