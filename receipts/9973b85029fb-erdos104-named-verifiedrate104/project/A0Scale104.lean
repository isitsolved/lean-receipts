import G2Poincare104
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Erdos104.A0
open Finset Erdos104Expander Erdos104.Poincare

variable {α β : Type} [DecidableEq α] [DecidableEq β]
  {K : Finset β} {support : β → Finset α} {W : Finset α} {γ : ℝ}


/-- The star uses exactly the retained record identifiers. -/
def star (K : Finset β) (support : β → Finset α) (x : α) :=
  K.filter fun e => x ∈ support e

structure Design (K : Finset β) (support : β → Finset α) (W : Finset α) (γ : ℝ) : Prop where
  pos : 0 < γ
  large : 1 < γ * W.card
  ground : ∀ e ∈ K, support e ⊆ W
  three : ∀ e ∈ K, (support e).card = 3
  unique : ∀ e ∈ K, ∀ f ∈ K, ∀ x y : α, x ≠ y →
    x ∈ support e → y ∈ support e → x ∈ support f → y ∈ support f → e = f
  dense : ∀ x ∈ W, γ * W.card ≤ (star K support x).card
  cut : Cut W (directed K support) γ

theorem ofM3 (h : 0<γ) (large : 2<γ*W.card) (n : 2 ≤ W.card)
    (ground : ∀ e ∈ K, support e ⊆ W)
    (three : ∀ e ∈ K, (support e).card = 3)
    (unique : ∀ e ∈ K, ∀ f ∈ K, ∀ x y : α, x ≠ y →
      x ∈ support e → y ∈ support e → x ∈ support f → y ∈ support f → e = f)
    (mind : ∀ x ∈ W, γ * ((W.erase x).card : ℝ) ≤ degree K support W x)
    (part : ∀ U Z : Finset α, Disjoint U Z → U ∪ Z = W → U.card ≤ Z.card →
      γ * W.card * U.card ≤ (graphCut K support U Z).card) :
    Design K support W (γ/2) := by
  classical
  refine ⟨by positivity,by linarith,ground,three,unique,?_,?_⟩
  · intro x hx
    have s : degree K support W x = (star K support x).card := by
      unfold degree star internal
      rw [filter_true_of_mem (fun e he => ground e he)]
    rw [←s]
    apply le_trans _ (mind x hx)
    have a : (W.card : ℝ) ≤ 2 * (W.erase x).card := by
      exact_mod_cast (show W.card ≤ 2 * (W.erase x).card by
        have := card_erase_add_one hx; omega)
    linarith only [mul_le_mul_of_nonneg_left a h.le]
  · intro A sub le
    apply le_trans _ (m3_cut part A sub le)
    gcongr
    exact half_le_self h.le

namespace Design
omit [DecidableEq β]

variable (D : Design K support W γ)
include D

theorem size : 0 < (W.card : ℝ) :=
  pos_of_mul_pos_right (show 0 < γ * W.card by linarith [D.large]) D.pos.le

theorem neighbors {x : α} {g : α → ℝ} (n : ∀ v ∈ W, 0 ≤ g v) :
    ∑ e ∈ star K support x, ∑ v ∈ (support e).erase x, g v ≤ ∑ v ∈ W, g v := by
  have a : ((star K support x : Finset β) : Set β).PairwiseDisjoint
      (fun e => (support e).erase x) := by
    intro e he f hf ne
    apply disjoint_left.mpr
    intro v ve vf
    have i := mem_filter.mp (show e ∈ star K support x from he)
    have j := mem_filter.mp (show f ∈ star K support x from hf)
    exact ne (D.unique e i.1 f j.1 x v (mem_erase.mp ve).1.symm
      i.2 (mem_erase.mp ve).2 j.2 (mem_erase.mp vf).2)
  rw [←sum_biUnion a]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun v hv _ => n v hv)
  intro v h
  obtain ⟨e,he,m⟩ := mem_biUnion.mp h
  exact D.ground e (mem_filter.mp he).1 (mem_erase.mp m).2

theorem cheap (c : β → ℝ) :
    ∃ x ∈ W, (W.card : ℝ) * (∑ e ∈ star K support x, c e) ≤ 3 * ∑ e ∈ K, c e := by
  have a : (∑ x ∈ W, ∑ e ∈ star K support x, c e) = 3 * ∑ e ∈ K, c e := by
    unfold star
    simp_rw [sum_filter]
    rw [sum_comm,mul_sum]
    refine sum_congr rfl (fun e he => ?_)
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (D.ground e he)]
    simp [D.three _ he]
  apply exists_le_of_sum_le (f:=fun x => (W.card : ℝ) * (∑ e ∈ star K support x, c e))
    (g:=fun _ => 3 * ∑ e ∈ K, c e) (card_pos.mp (by exact_mod_cast D.size))
  rw [←mul_sum,a,sum_const,nsmul_eq_mul]

theorem crosses (g : α → ℝ) {c : β → ℝ}
    
    (localBound : ∀ e ∈ K, ∀ x ∈ support e, ∀ y ∈ support e, |g x-g y| ≤ c e) :
    ∑ p ∈ directed K support, |g p.1 - g p.2| ≤ 6 * ∑ e ∈ K, c e := by
  rw [sum_directed D.unique, mul_sum]
  refine sum_le_sum fun e he => ?_
  have ho : onRecord support e = (support e).offDiag := by
    ext p
    simp [onRecord,and_assoc]
  calc
    _ ≤ ∑ _ ∈ onRecord support e, c e := by
      apply sum_le_sum
      intro p hp
      obtain ⟨x,y⟩ := mem_product.mp (mem_filter.mp hp).1
      exact localBound e he _ x _ y
    _ = _ := by rw [ho,sum_const,nsmul_eq_mul,offDiag_card,D.three _ he];norm_num

theorem spread (f : α → ℝ) {c : β → ℝ} 
    (b : ∀ e ∈ K, ∀ x ∈ support e, ∀ y ∈ support e, |f x-f y| ≤ c e) :
    ∃ m : ℝ, γ * W.card * (∑ v ∈ W, |f v - m|) ≤ 12 * ∑ e ∈ K, c e := by
  obtain ⟨m,h,k⟩ := median W f
  have a := layers (directed_sub D.ground) D.cut (fun v => max (f v-m) 0)
    (fun _ _ => le_max_right _ _) (by simpa [sub_pos] using h)
  have d := layers (directed_sub D.ground) D.cut (fun v => max (-(f v-m)) 0)
    (fun _ _ => le_max_right _ _) (by simpa [sub_neg] using k)
  have r := D.crosses (fun v => max (f v-m) 0) (c:=c) (by
    intro e he x hx y hy
    exact (abs_max_sub_max_le_abs _ _ _).trans (by simpa only [sub_sub_sub_cancel_right] using b e he x hx y hy))
  have s := D.crosses (fun v => max (-(f v-m)) 0) (c:=c) (by
    intro e he x hx y hy
    apply (abs_max_sub_max_le_abs _ _ _).trans
    rw [neg_sub_neg,sub_sub_sub_cancel_right]
    exact b e he y hy x hx)
  refine ⟨m,?_⟩
  simp_rw [← max_zero_add_max_neg_zero_eq_abs_self]
  rw [sum_add_distrib]
  linarith only [a.trans r,d.trans s]

end Design

end Erdos104.A0
namespace Erdos104.A0
open Finset Erdos104Expander Erdos104.Poincare

variable {α β : Type} [DecidableEq α]
  {K : Finset β} {support : β → Finset α} {W : Finset α} {γ : ℝ}


namespace Design
variable (D : Design K support W γ)
include D

theorem smallMean {x : α} (hx : x ∈ W) (f : α → ℝ)
    {c : β → ℝ} (nc : ∀ e ∈ K, 0 ≤ c e)
    (cheap : (W.card : ℝ) * (∑ e ∈ star K support x, c e) ≤ 3 * ∑ e ∈ K, c e)
    (anchored : f x=0)
    (b : ∀ e ∈ K, ∀ x ∈ support e, ∀ y ∈ support e, |f x-f y| ≤ c e) :
    γ^2 * W.card * (∑ v ∈ W, f v) ≤ (15*γ+12) * ∑ e ∈ K, c e := by
  obtain ⟨m,dev⟩ := D.spread f b
  let d := fun v => |f v-m|
  let G := fun e => ∑ v ∈ (support e).erase x, d v
  have entry : ∀ e ∈ star K support x, m ≤ c e + G e := by
    intro e he
    obtain ⟨r,t⟩ := mem_filter.mp he
    have q := D.three e r
    have j : ((support e).erase x).Nonempty :=
      card_pos.mp (by have := card_erase_add_one t; omega)
    obtain ⟨v,hv⟩ := j
    have vv : d v ≤ G e := single_le_sum (fun _ _ => abs_nonneg _) hv
    have fx := (le_abs_self _).trans (b e r v (mem_erase.mp hv).2 x t)
    rw [anchored,sub_zero] at fx
    have fm : -(f v-m) ≤ d v := neg_le_abs _
    linarith only [fx,vv,fm]
  have ms : γ * W.card * m ≤ (∑ e ∈ star K support x, c e) + ∑ v ∈ W, d v := by
    rcases le_total m 0 with hm | hm
    · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg D.pos.le D.size.le) hm).trans
        (add_nonneg (sum_nonneg fun e he => nc e (mem_filter.mp he).1)
          (sum_nonneg fun _ _ => abs_nonneg _))
    · have r := sum_le_sum entry
      rw [sum_const,nsmul_eq_mul,sum_add_distrib] at r
      exact (mul_le_mul_of_nonneg_right (D.dense x hx) hm).trans (r.trans
        (add_le_add le_rfl (D.neighbors (g:=d) (fun _ _ => abs_nonneg _))))
  have total : (∑ v ∈ W, f v) ≤ W.card * m + ∑ v ∈ W, d v := by
    have t : (∑ v ∈ W, f v) ≤ ∑ v ∈ W, (m + d v) :=
      sum_le_sum (fun i _ => by unfold d;linarith only [le_abs_self (f i-m)])
    rwa [sum_add_distrib,sum_const,nsmul_eq_mul] at t
  change γ * W.card * (∑ v ∈ W, d v) ≤ _ at dev
  linarith only [mul_le_mul_of_nonneg_left total
    (mul_nonneg (sq_nonneg γ) D.size.le), mul_le_mul_of_nonneg_left ms
    (mul_nonneg D.pos.le D.size.le),mul_le_mul_of_nonneg_left cheap D.pos.le,dev,
     mul_le_mul_of_nonneg_left dev D.pos.le]

theorem fromTwo {f : α → ℝ} (nn : ∀ v ∈ W, 0 ≤ f v) {x : α} (hx : x ∈ W)
    (restore : ∀ e ∈ star K support x, ∀ j ∈ star K support x, e ≠ j →
      f x ≤ 10000 * ((∑ y ∈ (support e).erase x, f y) + ∑ y ∈ (support j).erase x, f y)) :
    γ * W.card * f x ≤ 40000 * ∑ v ∈ W, f v := by
  classical
  let S := star K support x
  let u := fun e => ∑ y ∈ (support e).erase x, f y
  have two : 1 < (S.card : ℝ) := D.large.trans_le (D.dense x hx)
  have ne : S.Nonempty := card_pos.mp (by exact_mod_cast (show (0:ℝ)<S.card by linarith))
  obtain ⟨e,he,m⟩ := exists_min_image S u ne
  have ok : ∀ j ∈ S.erase e, f x ≤ 20000 * u j := by
    intro j hj
    obtain ⟨w,k⟩ := mem_erase.mp hj
    have b : f x ≤ 10000*(u e+u j) := restore e he j k w.symm
    linarith only [b,m j k]
  have lim : (∑ j ∈ S.erase e, u j) ≤ ∑ v ∈ W, f v := by
    apply le_trans _ (D.neighbors (x:=x) nn)
    apply sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
    intro i hi _
    exact sum_nonneg fun y hy => nn y (D.ground i (mem_filter.mp hi).1 (mem_erase.mp hy).2)
  have ds : γ * W.card ≤ 2 * ((S.erase e).card:ℝ) := by
    apply le_trans (D.dense x hx)
    have a : 1 < S.card := by exact_mod_cast two
    exact_mod_cast (show S.card ≤ 2 * (S.erase e).card by
      have := card_erase_add_one he;omega)
  have s := sum_le_sum ok
  rw [sum_const,nsmul_eq_mul,←mul_sum] at s
  linarith only [mul_le_mul_of_nonneg_right ds (nn x hx),s,lim]

theorem gauge (f : α → α → ℝ) (c : β → ℝ)
    (nn : ∀ v ∈ W, ∀ x ∈ W, 0 ≤ f v x) (nc : ∀ e ∈ K, 0 ≤ c e)
    (diag : ∀ v ∈ W, f v v = 0)
    (b : ∀ v ∈ W, ∀ e ∈ K, ∀ x ∈ support e, ∀ y ∈ support e, |f v x-f v y| ≤ c e)
    (restore : ∀ v ∈ W, ∀ x ∈ W, ∀ e ∈ star K support x, ∀ j ∈ star K support x, e ≠ j →
      f v x ≤ 10000 * ((∑ y ∈ (support e).erase x, f v y) + ∑ y ∈ (support j).erase x, f v y)) :
    ∃ v ∈ W, ∀ x ∈ W, γ^3 * (W.card : ℝ)^2 * f v x ≤
      40000 * (15*γ+12) * ∑ e ∈ K, c e := by
  obtain ⟨v,hv,a⟩ := D.cheap c
  have s := D.smallMean hv (f v) nc a (diag v hv) (b v hv)
  refine ⟨v,hv,?_⟩
  intro x hx
  have q := D.fromTwo (nn v hv) hx (restore v hv x hx)
  linarith only [mul_le_mul_of_nonneg_left q (mul_nonneg (sq_nonneg γ) D.size.le),s]

end Design

end Erdos104.A0
