import SignedBank104
import SignedPad104

/-! Explicit parameter order for the centered tests. The payoff b and
tolerance t are selected without seeing the future retained width. -/
namespace Erdos104.Anchor.G2
open Finset A0 A1 Erdos104Valuation G1
open Erdos104C4.Link (Seats)
open Erdos104C4.Bridge (Ready)
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open scoped Classical
noncomputable section

private theorem multiplier {γ W ε:ℝ} (g:0<γ) (w:0<W) (e:0<ε) :
    ∃ b:ℝ,1<b ∧ 9*W≤b*(ε*γ) := by
  refine ⟨2+9*W/(ε*γ),?_,?_⟩
  · linarith only [show 0<9*W/(ε*γ) by positivity]
  exact (div_le_iff₀ (by positivity : 0<ε*γ)).mp (by linarith)

private theorem payout {b W ε γ n m S x:ℝ} (hb:1<b) (w:0<W) (e:0<ε) (p:0<S)
    (huge:9*W≤b*(ε*γ)) (mass:γ*n^2≤3*m)
    (test:(W*S)⁻¹*x ≤ 3*n^2/b) : x≤ε*S*m := by
  have b₀:=zero_lt_one.trans hb
  have l:= (inv_mul_le_iff₀ (mul_pos w p)).mp test
  refine l.trans ?_
  rw [←mul_div_assoc]
  apply (div_le_iff₀ b₀).mpr
  have i:=mul_le_mul_of_nonneg_right huge (mul_nonneg p.le (sq_nonneg n))
  have j:=mul_le_mul_of_nonneg_left mass (show 0≤b*ε*S by positivity)
  linarith only [i,j]

private theorem guard {t b W:ℝ} (ht:0<t) (hb:1<b) (hw:0<W) (R:ℝ) :
    ∃ N:ℕ, ∀ n:ℕ,N≤n → ∀ S d:ℝ,0<S →
      d≤(t*W/(6*b))*(n:ℝ)^2*S →
      3*((W*S)⁻¹*d)+n*R≤t*(n:ℝ)^2/b := by
  have b₀:=zero_lt_one.trans hb
  obtain ⟨N,hN⟩:=exists_nat_gt (2*b*R/t)
  refine ⟨N,?_⟩
  intro n hn S d p h
  have g : 2*b*R≤(n:ℝ)*t:=(div_le_iff₀ ht).mp (hN.le.trans (Nat.cast_le.mpr hn))
  have one:(W*S)⁻¹*d ≤ t*(n:ℝ)^2/(6*b):=by
    rw [inv_mul_le_iff₀ (mul_pos hw p)]
    exact h.trans_eq (by ring)
  have two:(n:ℝ)*R≤t*(n:ℝ)^2/(2*b):=by
    rw [le_div_iff₀ (by positivity : 0<2*b)]
    linarith only [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) n)]
  calc
    _ ≤ 3*(t*(n:ℝ)^2/(6*b))+t*(n:ℝ)^2/(2*b) := by gcongr
    _ = _ := by ring

variable {α E X Y Z : Type} {V:Finset α} {A:Finset E} {s:E→Finset α}
  {γ ε W:ℝ}
  {P:α→ℂ × ℂ} {C:E→ℂ × ℂ} {k h:ℕ}
  {sl:RealSlice ℂ} {τ:ℕ→ℕ}

def Signal (d:Frame V A s P C k h γ) (sl:RealSlice ℂ)
    (L:Finset d.Site) (a:d.Site→α⊕E→Frame.Name V) (fee:ℝ) :=
  ∀ {X Y Z:Type} [Fintype X] [Fintype Y] [Fintype Z]
    {H:X→Y→Z→Prop} {J:Realization ℂ H}, Table J sl V.card →
    ∀ (x:X→α), (∀i,x i∈V) → Function.Injective x →
    ∀(y:d.Site→Frame.Name V) (g:d.Site→Y→ℝ) (h:d.Site→Z→ℝ),
    (∀t i,(g t i)^2≤1) → (∀t i,(h t i)^2≤1) →
    (∑t∈L, |sample univ univ univ H
      (fun u i=>probe V (fun v=>a u (.inl v)) (y u) (x i)) g h t|) ≤ fee

structure Tariff (sl:RealSlice ℂ) (γ:ℝ) (τ:ℕ→ℕ) (W ε:ℝ) where
  task : Erdos104C4.Bridge.Task
  read : ∀ {α E X Y Z:Type} [DecidableEq α] [Fintype X] [Fintype Y] [Fintype Z]
    {V:Finset α} {A:Finset E} {s:E→Finset α} {H:X→Y→Z→Prop} {l:Seats V A s H}
    {P:α→ℂ × ℂ} {C:E→ℂ × ℂ} {M:Finset ℕ} {g p:ℕ}
    (b:Panel sl P C l γ τ M g p) (_ : Roster l),
    Design A s V γ → M1.sharp s A P → Ready task M g p V.card →
    ∀ L:Finset b.base.Site,(L.card:ℝ)≤W*b.base.S →
    ∀ a,Channel b.base a → Signal b.base sl L a (ε*b.base.S*A.card)

set_option maxHeartbeats 1800000 in
theorem tariff (S:Grid.Split sl) (big:Large ℂ) (conj:∀z,sl.star z=Star.star z)
    (pg:0<γ) (τ:ℕ→ℕ) (hw:0<W) (pe:0<ε) :
    Nonempty (Tariff sl γ τ W ε) := by
  obtain ⟨b,hb,mul⟩:=multiplier pg hw pe
  have pb:=zero_lt_one.trans hb
  obtain ⟨t,ht,gap⟩:=Cluster.tolerance (show (0:ℝ)≤1 by norm_num) hb
  obtain ⟨f⟩:=mask S big conj pg τ (show 0<t*W/(6*b) by positivity)
  let R:=2*((f.width+W)/W)
  have pf:=f.positive
  have hR:0≤R:=by unfold R;positivity
  obtain ⟨N,note⟩:=guard ht hb hw R
  obtain ⟨K,pay⟩:=samples S.closed big S.nonreal hR hb ht gap
  let task:Erdos104C4.Bridge.Task:={f.task with n:=max f.task.n (max N K)}
  refine ⟨⟨task,?_⟩⟩
  intro α E X Y Z _ _ _ _ V A s H l P C M g p B r D sh ready L span a ok
  have u:Ready f.task M g p V.card:=
    ⟨ready.1,ready.2.1,ready.2.2.1,(le_max_left _ _).trans ready.2.2.2⟩
  have n:max N K≤V.card:=(le_max_right _ _).trans ready.2.2.2
  have nN: N≤V.card:=(le_max_left _ _).trans n
  have nK: K≤V.card:=(le_max_right _ _).trans n
  obtain ⟨T,lo,hi,w,inc⟩:=enlarge B.base L
  obtain ⟨c,key,wd,db⟩:=f.read B r D sh u w
  let cut:=merge L c
  let I:=cells T lo hi
  have s₀:=B.base.pos
  let q:=(W*B.base.S)⁻¹
  have pq:0≤q:=by unfold q;positivity
  have rad : 2*(q*∑t∈I,keep cut t)≤R:=by
    have h:∑t∈I,keep cut t≤(f.width+W)*B.base.S:=by
      refine (add_width c inc).trans ?_
      rw [add_mul]
      exact add_le_add wd span
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h pq)
      (by norm_num : (0:ℝ)≤2)).trans_eq ?_
    unfold q R
    field_simp
  have cost:=note V.card nN B.base.S _ s₀ ((shrink B.base L I c key).trans db)
  have large:1<(V.card:ℝ):=D.large.trans_le (by
    simpa using mul_le_mul_of_nonneg_right B.small (Nat.cast_nonneg (α:=ℝ) V.card))
  have many:2≤V.card:=by
    have h:1<V.card:=by exact_mod_cast large
    omega
  obtain ⟨y,m,uv,nv,fee⟩:=bank w many cut key a ok pq rad cost
  let idx:L→I:=fun j=>⟨j,inc j.property⟩
  have inject:Function.Injective idx:=fun _ _ e=>Subtype.ext (congrArg (fun k : ↥I => k.val) e)
  have ticks (j:L) : q*keep cut (idx j).val=q := by
    change q*keep (merge L c) j.val=q
    rw [marked c j.val j.property,mul_one]
  have amount:(Fintype.card L:ℝ)*q≤1:=by
    rw [Fintype.card_coe,show q=(W*B.base.S)⁻¹ from rfl,mul_comm,inv_mul_le_one₀ (mul_pos hw s₀)]
    exact span
  intro X' Y' Z' _ _ _ H' J table x mem inj label g' h hg hh
  let : DecidableEq α := fun a b => Classical.propDecidable (a = b)
  have out:=pay V table nK univ univ univ x (fun i _=>mem i) inj.injOn
    (fun t:I=>q*keep cut t) (fun (t:I) i=>a t (.inl i)) y m uv nv fee
    q pq amount idx inject ticks (fun t:L=>label t) (fun t:L=>g' t) (fun t:L=>h t)
    (fun _ _=>hg _ _) (fun _ _=>hh _ _)
  apply payout hb hw pe s₀ mul B.mass
  rw [mul_sum,←sum_coe_sort L]
  exact out

end
end Erdos104.Anchor.G2
#print axioms Erdos104.Anchor.G2.tariff