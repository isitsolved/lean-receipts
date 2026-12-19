import D2Axis104

/-! Conversion of named finite strips to scalar disks. Right-coordinate
indices use -floor(qh)-1, so *all* real h are represented, including
integer qh. The representative is shared by all three roles. -/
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


def idx (right:Bool) (n:ℤ) := if right then -n-1 else n

theorem idx_inv (right:Bool) (n:ℤ) : idx right (idx right n)=n := by
  cases right <;> simp [idx]

def site (right:Bool) (x:Spot b.base.K) (u:ℝ) : b.base.Site := ⟨x,idx right ⌊u⌋⟩

def point (right:Bool) (i:α) :=
  if right then (b.base.p i).2 else (b.base.p i).1

def shift (right:Bool) (x:Spot b.base.K) : ℝ :=
  if right then -(b.base.m x:ℝ) else (b.base.m x:ℝ)

def near (right:Bool) (x:Spot b.base.K) (u:ℝ) (a:b.base.K) (i:α) :=
  (meters b.base.K x).inside (shift b right x+u) (point b right i-a)

omit [Fintype X] [DecidableEq α] in
theorem same (right:Bool) (x:Spot b.base.K) (u:ℝ) {i:α} (iv:i∈V) (j:α) :
    axis b right (site b right x u) (.inl i)=axis b right (site b right x u) (.inl j)
      ↔ near b right x u (point b right j) i := by
  cases right
  · refine ((b.base.pair_raw (site b false x u) iv j).1).trans ?_
    refine or_congr Iff.rfl ?_
    change ⌊u⌋ < (ordAt x).ord (b.base.dx i j) - b.base.m x ↔
      (b.base.m x : ℝ)+u < ((ordAt x).ord (b.base.dx i j) : ℝ)
    rw [Int.floor_lt,Int.cast_sub]
    constructor <;> intro h <;> linarith only [h]
  refine ((b.base.pair_raw (site b true x u) iv j).2).trans ?_
  refine or_congr Iff.rfl ?_
  change -((ordAt x).ord (b.base.dy i j) + b.base.m x) ≤ -⌊u⌋-1 ↔
    -(b.base.m x:ℝ)+u < ((ordAt x).ord (b.base.dy i j) : ℝ)
  rw [show ∀ t:ℤ, -t ≤ -⌊u⌋-1 ↔ ⌊u⌋ < t from fun _=>by omega,Int.floor_lt,Int.cast_add]
  constructor <;> intro h <;> linarith only [h]

section
variable [Fintype I]

def classCost (μ:Law I) (R:(I→Prop)→Prop) (P:I→Prop) (c η:ℝ) :=
  ∀ e, R e → |μ.mass (fun i=>e i ∧ P i) - c*μ.mass e| ≤ η

theorem classCost.zero (μ:Law I) (R:(I→Prop)→Prop) (P:I→Prop) (n:∀i,¬P i)
    (hn:0≤η) : classCost μ R P 0 η := by
  intro e _
  have eq : (fun i=>e i ∧ P i)=(fun _=>False) := by ext i;simp [n]
  rw [eq,zero_mul,sub_zero]
  simpa [Law.mass] using hn

theorem classCost.full {μ:Law I} {R:(I→Prop)→Prop} {P:I→Prop} {a:ℝ}
    (h:classCost μ R P a η) (hR:R (fun _=>True)) :
    |μ.mass P-a|≤η := by
  simpa only [true_and,μ.full,mul_one] using h _ hR

theorem classCost.center {μ:Law I} {R:(I→Prop)→Prop} {P:I→Prop} {a:ℝ}
    (h:classCost μ R P a η) (hR:R (fun _=>True)) :
    classCost μ R P (μ.mass P) (2*η) := by
  intro e m
  have q := abs_sub_le (μ.mass (fun i=>e i ∧ P i)) (a*μ.mass e) (μ.mass P*μ.mass e)
  rw [←sub_mul,abs_mul,abs_of_nonneg (μ.mass_nonneg e),abs_sub_comm a] at q
  rw [two_mul]
  exact q.trans (add_le_add (h e m)
    ((mul_le_of_le_one_right (abs_nonneg _) (μ.mass_le_one _)).trans (h.full hR)))

end

def Good (right:Bool) (x:Spot b.base.K) (u η:ℝ) : Prop :=
  ∀ a:b.base.K, ∃ c:ℝ,
    classCost (flat A D.links) (firstTest r) (near b right x u a ∘ r.p) c η ∧
    classCost (flat A D.links) (secondTest r) (near b right x u a ∘ r.q) c η ∧
    classCost (flat A D.links) (thirdTest r) (near b right x u a ∘ r.u) c η

def PaidAt (right:Bool) (center:b.base.Site→Erdos104.Anchor.Frame.Name V→ℝ)
    (i:b.base.Site) (η:ℝ) : Prop :=
  let U := r.useName (axis b right i)
  (∀ a e, firstTest r e → D3.test (flat A D.links) U.p (center i) a e ≤ η) ∧
  (∀ a e, secondTest r e → D3.test (flat A D.links) U.q (center i) a e ≤ η) ∧
  (∀ a e, thirdTest r e → D3.test (flat A D.links) U.r (center i) a e ≤ η)

omit [Fintype X] in
theorem good_of_paid {right:Bool} {center:b.base.Site→Erdos104.Anchor.Frame.Name V→ℝ}
    {x:Spot b.base.K} {u:ℝ} (hn:0≤η)
    (h:PaidAt b r D right center (site b right x u) η) : Good b r D right x u η := by
  intro a
  by_cases k:∃ j∈V,near b right x u a j
  · obtain ⟨j,_,hj⟩ := k
    let t := site b right x u
    let z := axis b right t (.inl j)
    have eq (i:α) (iv:i∈V) : near b right x u a i ↔ axis b right t (.inl i)=z :=
      (recenter (meters b.base.K x) (point b right) (shift b right x+u) a j hj i).trans
        (same b right x u iv j).symm
    refine ⟨center t z,?_,?_,?_⟩
    · intro e m
      have v := h.1 z e m
      rw [D3.test_eq,D3.hit] at v
      simpa only [Function.comp_apply,fun i=>eq (r.p i) (r.live i).1] using! v
    · intro e m
      have v := h.2.1 z e m
      rw [D3.test_eq,D3.hit] at v
      simpa only [Function.comp_apply,fun i=>eq (r.q i) (r.live i).2.1] using! v
    intro e m
    have v := h.2.2 z e m
    rw [D3.test_eq,D3.hit] at v
    simpa only [Function.comp_apply,fun i=>eq (r.u i) (r.live i).2.2] using! v
  push Not at k
  exact ⟨0,classCost.zero _ _ _ (fun i=>k _ (r.live i).1) hn,
    classCost.zero _ _ _ (fun i=>k _ (r.live i).2.1) hn,
    classCost.zero _ _ _ (fun i=>k _ (r.live i).2.2) hn⟩

end Dial
end
end Erdos104C4.Bridge
#print axioms Erdos104C4.Bridge.Dial.good_of_paid
