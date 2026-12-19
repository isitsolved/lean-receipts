import D2Column104

/-! The bad set is chosen *after* maximizing over every permitted label and
rectangle; its bound is not multiplied by the number of measured classes. -/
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


omit [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq α] in
theorem all₁ : firstTest r (fun _=>True) :=
  ⟨fun _=>True,fun _=>True,by simp⟩

omit [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq α] in
theorem all₂ : secondTest r (fun _=>True) :=
  ⟨fun _=>True,fun _=>Iff.rfl⟩

omit [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq α] in
theorem all₃ : thirdTest r (fun _=>True) :=
  ⟨fun _=>True,fun _=>Iff.rfl⟩

omit [Fintype X] in
theorem rows {L : Finset b.base.Site} {right:Bool}
    {center:b.base.Site→Erdos104.Anchor.Frame.Name V→ℝ}
    (e:Envelope b r D L right center B) (hp:0<η) :
    ∃ R:Finset b.base.Site, (R.card:ℝ) ≤ 3*B/η ∧
      ∀ i∈L, i∉R → PaidAt b r D right center i η := by
  obtain ⟨x,nx,hx,fx⟩ := e.first.worst (fun _=>all₁ r) η
  obtain ⟨y,ny,hy,fy⟩ := e.second.worst (fun _=>all₂ r) η
  obtain ⟨z,nz,hz,fz⟩ := e.third.worst (fun _=>all₃ r) η
  let R := L.filter (fun i=>η<x i+y i+z i)
  simp only [one_mul] at hx hy hz
  refine ⟨R,?_,?_⟩
  · rw [le_div_iff₀ hp]
    calc
      _ = ∑ _∈R,η := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ i∈R,(x i+y i+z i) := sum_le_sum fun i hi=>(mem_filter.mp hi).2.le
      _ ≤ ∑ i∈L,(x i+y i+z i) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun i _ _ => add_nonneg (add_nonneg (nx i) (ny i)) (nz i)
      _ ≤ 3*B := by rw [sum_add_distrib,sum_add_distrib];linarith only [hx,hy,hz]
  intro i hi no
  have cost : x i+y i+z i≤η := le_of_not_gt fun h=>no (mem_filter.mpr ⟨hi,h⟩)
  exact ⟨fx i (by linarith only [cost,ny i,nz i]),
    fy i (by linarith only [cost,nx i,nz i]),fz i (by linarith only [cost,nx i,ny i])⟩

omit [DecidableEq α] in
theorem interval (a b₀:ℝ) (ab:a≤b₀) :
    Calibrated (fun t=>a≤t ∧ t≤b₀) (b₀-a) := by
  constructor
  · refine ⟨{a,b₀},?_⟩
    intro i G s t hs ht g
    have l := G a (by simp)
    have u := G b₀ (by simp)
    exact ⟨(l.resolve_right (not_le.mpr (g.1.trans_lt hs.2))).trans ht.1.le,
      ht.2.le.trans (u.resolve_left (not_le.mpr (hs.1.trans_le g.2)))⟩
  intro L G all
  apply Sweep.pack G a b₀ ab
  intro i hi
  have po:=G.pos i hi
  constructor
  · by_contra! h
    obtain ⟨s,l,u⟩:=exists_between (lt_min h po)
    exact (lt_min_iff.mp u).1.not_ge (all i hi s ⟨l,(lt_min_iff.mp u).2⟩).1
  by_contra! h
  obtain ⟨s,l,u⟩:=exists_between (max_lt h po)
  exact (max_lt_iff.mp l).1.not_ge (all i hi s ⟨(max_lt_iff.mp l).2,u⟩).2

def blocked (R:Finset b.base.Site) (right:Bool) (q:ℝ) (x:Spot b.base.K) (h:ℝ) :=
  ∃ t∈R.filter (fun i=>i.1=x),
    Sweep.lo q 0 (idx right t.2) 1 ≤ h ∧ h ≤ Sweep.hi q 0 (idx right t.2) 1

omit [Fintype X] [DecidableEq α] in
theorem charge_blocked (S:Finset (Spot b.base.K)) (R:Finset b.base.Site)
    (right:Bool) (q:ℝ) :
    Budgeted S (blocked b R right q) ((R.card:ℝ)*(1/|q|)) := by
  refine ⟨fun x=>∑ _∈R.filter (fun i=>i.1=x),1/|q|,?_,?_⟩
  · intro x _
    apply Calibrated.combine (R.filter (fun i=>i.1=x)) (fun t h=>Sweep.lo q 0 (idx right t.2) 1 ≤ h ∧
      h ≤ Sweep.hi q 0 (idx right t.2) 1) (fun _=>1/|q|)
    intro t _
    rw [←Sweep.span (a:=q) (b:=0) (q:=(idx right t.2:ℝ)) zero_le_one]
    exact interval _ _ (le_trans (min_le_left _ _) (le_max_left _ _))
  simp only [sum_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _∈R,1/|q| := by
      apply sum_le_sum
      intro i _
      by_cases k : i.1∈S
      · simp [k]
      simp [k]
    _ = _ := by rw [sum_const,nsmul_eq_mul]

omit [Fintype X] [DecidableEq α] in
theorem unblocked {R:Finset b.base.Site} {right:Bool} {q:ℝ}
    {x:Spot b.base.K} {h:ℝ} (n:q≠0) (f:¬blocked b R right q x h) :
    site b right x (q*h) ∉ R := by
  intro m
  apply f
  refine ⟨_,mem_filter.mpr ⟨m,rfl⟩,?_⟩
  simp only [site,idx_inv]
  apply enclose n
  rw [add_zero]
  exact ⟨Int.floor_le _,Int.lt_floor_add_one _⟩

end Dial
end
end Erdos104C4.Bridge

#print axioms Erdos104C4.Bridge.Dial.charge_blocked
#print axioms Erdos104C4.Bridge.Dial.rows
