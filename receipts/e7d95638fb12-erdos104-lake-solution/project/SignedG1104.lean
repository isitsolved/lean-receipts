import SignedWidth104
import SignedPay104

/-! One task suffices for the same retained mask across the three orientations.
The mask width is chosen before any later sample or spectrum tolerance. -/
namespace Erdos104.Anchor.G1
open A0 A1 Finset Erdos104Valuation
open Erdos104C4.Link (Seats)
open Erdos104C4.Bridge (thin threeBills Ready)
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open scoped Classical
noncomputable section

variable {α E X Y Z : Type} {V:Finset α} {A:Finset E} {s:E→Finset α}
  {H:X→Y→Z→Prop} {l:Seats V A s H} {γ ε ξ:ℝ}
  {P:α→ℂ × ℂ} {C:E→ℂ × ℂ} {k h:ℕ}
  {d:Frame V A s P C k h γ}
  {T:Finset (Spot d.K)} {lo hi:Spot d.K→ℤ}

def keep {ι:Type} (c:ι→Bool) (t:ι) := D3.bit (c t=true)
def omitFee {ι:Type} (c:ι→Bool) (t:ι) := D3.bit (c t=false)

theorem splitFee {ι:Type} (c:ι→Bool) (t:ι) : keep c t+omitFee c t=1 := by
  unfold keep omitFee D3.bit
  cases c t <;> norm_num

variable [DecidableEq α]
theorem square_loss (D:Design A s V γ) (w:Frame.Window d T lo hi)
    (key:d.Site→Frame.Name V) (aff:∀t,((d.loss t (key t)).card:ℝ)≤
      Frame.fine γ*V.card*d.share t) {ρ:ℝ} (pr:0<ρ)
    {L:Finset d.Site} (sub:L⊆cells T lo hi) (sm:∀t∈L,d.share t≤ρ) :
    ∑ t∈L, ((d.loss t (key t)).card:ℝ)^2 ≤ (Frame.fine γ*V.card)^2 * ρ*d.S := by
  have large : ∑t∈L,d.share t ≤ d.S :=
    (sum_le_sum_of_subset_of_nonneg sub (fun t _ _=>(d.med.range D t).1)).trans_eq (w.volume D).1
  calc
    _ ≤ ∑t∈L,(Frame.fine γ*V.card)^2 * ρ*d.share t := by
      apply sum_le_sum
      intro t ht
      calc
        _ ≤ (Frame.fine γ*V.card*d.share t)^2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (aff t) _
        _ = ((Frame.fine γ*V.card)^2 * d.share t)*d.share t := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (sm t ht) (sq_nonneg _)) (d.med.range D t).1
    _ ≤ _ := by rw [←mul_sum];exact mul_le_mul_of_nonneg_left large (by positivity)

variable [Fintype X] [Fintype Y] [Fintype Z]
  {sl:RealSlice ℂ} {τ:ℕ→ℕ} {M:Finset ℕ} {g p:ℕ}

theorem aggregate (b:Panel sl P C l γ τ M g p) (r:Roster l) (D:Design A s V γ)
    {T:Finset (Spot b.base.K)} {lo hi:Spot b.base.K→ℤ}
    (w:Frame.Window b.base T lo hi) (key:b.base.Site→Frame.Name V)
    (aff:∀t,((b.base.loss t (key t)).card:ℝ)≤Frame.fine γ*V.card*b.base.share t)
    {L:Finset b.base.Site} (sub:L⊆cells T lo hi) {ρ:ℝ} (pr:0<ρ)
    (sm:∀t∈L,b.base.share t≤ρ) (q:threeBills b L ε) :
    ∑ t∈L,r.billJ b.base key t ≤ 9*(ε+(Frame.fine γ)^2*ρ)*(V.card:ℝ)^2*b.base.S := by
  obtain ⟨u,v,x⟩:=q
  have j:=sum_le_sum (s:=L) (fun t _=>r.one_cell b.base D key t)
  simp only [sum_add_distrib,←mul_sum] at j
  have z:=square_loss D w key aff pr sub sm
  linarith only [u,v,x,z,j]

structure Input (sl:RealSlice ℂ) (γ:ℝ) (τ:ℕ→ℕ) (ξ:ℝ) where
  task : Erdos104C4.Bridge.Task
  width : ℝ
  positive : 0<width
  read : ∀ {α E X Y Z:Type} [DecidableEq α] [Fintype X] [Fintype Y] [Fintype Z]
    {V:Finset α} {A:Finset E} {s:E→Finset α} {H:X→Y→Z→Prop} {l:Seats V A s H}
    {P:α→ℂ × ℂ} {C:E→ℂ × ℂ} {M:Finset ℕ} {g p:ℕ}
    (b:Panel sl P C l γ τ M g p) (r:Roster l),
    Design A s V γ → M1.sharp s A P → Ready task M g p V.card →
    ∀ {T:Finset (Spot b.base.K)} {lo hi:Spot b.base.K→ℤ}, Frame.Window b.base T lo hi →
    ∃ (cut:b.base.Site→Bool) (key:b.base.Site→Frame.Name V),
      (∑ t∈cells T lo hi,keep cut t) ≤ width*b.base.S ∧
      (∑ t∈cells T lo hi,omitFee cut t*r.billJ b.base key t) ≤ ξ*(V.card:ℝ)^2*b.base.S

theorem input (S:Grid.Split sl) (big:Large ℂ) (conj:∀z,sl.star z=Star.star z)
    (pg:0<γ) (τ:ℕ→ℕ) (px:0<ξ) :
    Nonempty (Input sl γ τ ξ) := by
  let ε:=ξ/18
  have pe:0<ε:=by unfold ε;positivity
  obtain ⟨t⟩:=Erdos104C4.Bridge.signed S big conj γ τ pe
  let ρ:=ε/(Frame.fine γ)^2
  have f:=Frame.fine_pos pg
  have pr:0<ρ:=by unfold ρ;positivity
  let task: Erdos104C4.Bridge.Task := {t.task with n:=max t.task.n (t.den^2)}
  refine ⟨⟨task,Frame.widthFee γ ρ t.den,?_,?_⟩⟩
  · unfold Frame.widthFee A0.factor
    positivity
  intro α E X Y Z _ _ _ _ V A s H l P C M g p b r D sh ready T lo hi w
  have u : Ready t.task M g p V.card :=
    ⟨ready.1,ready.2.1,ready.2.2.1,(le_max_left _ _).trans ready.2.2.2⟩
  have n:t.den^2≤V.card:=(le_max_right _ _).trans ready.2.2.2
  obtain ⟨key,aff⟩:=b.base.affordable D (r.count_upper D)
  let cut:=b.base.retain t.den ρ
  let L:=(cells T lo hi).filter (fun i=>cut i=false)
  have sel (i:b.base.Site) (hi:i∈L) :
      b.base.share i≤ρ ∧ b.base.smallAt t.den i :=
    b.base.absent.mp (mem_filter.mp hi).2
  have thinL : thin b.base t.den L := fun i hi=>(sel i hi).2
  have rate:=aggregate b r D w key aff (L:=L) (filter_subset _ _) pr
    (fun i hi=>(sel i hi).1) (t.read b r.sep D sh u L thinL)
  refine ⟨cut,key,w.width D n pr,?_⟩
  have id:9*(ε+Frame.fine γ^2*ρ)=ξ:=by
    unfold ρ ε
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 f.ne')]
    ring
  rw [id] at rate
  unfold omitFee D3.bit
  simp only [ite_mul,one_mul,zero_mul,←sum_filter]
  exact rate

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem normalized (r:Roster l) (D:Design A s V γ) (mass:γ*(V.card:ℝ)^2≤3*(A.card:ℝ))
    {L:Finset d.Site} (c:d.Site→Bool) (a:d.Site→Frame.Name V)
    (small:ξ≤γ/24) (h:(∑t∈L,omitFee c t*r.billJ d a t)≤ξ*(V.card:ℝ)^2*d.S) :
    (∑t∈L,omitFee c t*(flat A D.links).avg
      (D3.J (r.primary d t) (r.secondary d t) (a t)))≤d.S/8 := by
  have p:0<(A.card:ℝ):=by exact_mod_cast card_pos.mpr D.links
  simp only [flat_avg,←mul_div_assoc,←sum_div]
  rw [div_le_iff₀ p]
  refine h.trans ?_
  have n:=mul_le_mul_of_nonneg_right small (sq_nonneg (V.card:ℝ))
  linarith only [mul_le_mul_of_nonneg_right n d.pos.le,
    mul_le_mul_of_nonneg_right mass d.pos.le]

end
end Erdos104.Anchor.G1
#print axioms Erdos104.Anchor.G1.input
#print axioms Erdos104.Anchor.G1.normalized