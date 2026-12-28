import StairChildren
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Stair
open Finset
set_option maxHeartbeats 4200000
variable {n : ℕ}

def adjacent4 (x y : Four n) := difference x.val y.val = 2

noncomputable def count4 (n : ℕ) := countD (@adjacent4 n) / 2

abbrev Fork (n : ℕ) := Σ x : Four n, ↥(children x.val).offDiag

theorem children_props (x : Fork n) :
    let y := x.2.val.1
    let z := x.2.val.2
    (Young y ∧ y.card=n+1) ∧ (Young z ∧ z.card=n+1) ∧
    y∩z=x.1.val ∧ difference y z=2 := by
  obtain ⟨v,⟨⟨y,z⟩,he⟩⟩ := x
  dsimp only
  obtain ⟨hy,hz,hn⟩ := mem_offDiag.mp he
  dsimp only at hy hz hn
  obtain ⟨hy,hy',hcy⟩ := (children_iff v.property.1).mp hy
  obtain ⟨hz,hz',hcz⟩ := (children_iff v.property.1).mp hz
  have hc := card_union_add_card_inter y z
  have hs := subset_inter hy' hz'
  have hu := card_le_card hs
  have hlt : n+1 < (y ∪ z).card := by
    by_contra! h
    exact hn ((eq_of_subset_of_card_le subset_union_left
      (by rw [hcy,v.property.2];exact h)).trans
        (eq_of_subset_of_card_le subset_union_right (by rw [hcz,v.property.2];exact h)).symm)
  have hv := v.property.2
  exact ⟨⟨hy,by omega⟩,⟨hz,by omega⟩,(eq_of_subset_of_card_le hs (by omega)).symm,
    (difference_two y z (by omega)).mpr (by omega)⟩

def pairOfFork (x : Fork n) : Directed (@adjacent4 (n+1)) :=
  ⟨(⟨x.2.val.1,(children_props x).1⟩,⟨x.2.val.2,(children_props x).2.1⟩),
    (children_props x).2.2.2⟩

theorem fork_bijective (n : ℕ) : Function.Bijective (@pairOfFork n) := by
  constructor
  · rintro ⟨x,p⟩ ⟨y,q⟩ he
    have h₁ : p.val.1=q.val.1 := congrArg (fun t => t.val.1.val) he
    have h₂ : p.val.2=q.val.2 := congrArg (fun t => t.val.2.val) he
    have h₃ : p.val.1 ∩ p.val.2=x.val := (children_props ⟨x,p⟩).2.2.1
    have h₄ : q.val.1 ∩ q.val.2=y.val := (children_props ⟨y,q⟩).2.2.1
    rw [h₁,h₂,h₄] at h₃
    have e : y=x := Subtype.ext h₃
    subst y
    have hh : p=q := Subtype.ext (Prod.ext h₁ h₂)
    rw [hh]
  · rintro ⟨⟨x,y⟩,he⟩
    have hx := x.property.2
    have hy := y.property.2
    have hh := (difference_two x.val y.val (hx.trans hy.symm)).mp he
    have hi : Young (x.val ∩ y.val) := by
      intro c b i j k l h hk hl
      obtain ⟨h₁,h₂⟩ := mem_inter.mp h
      exact mem_inter.mpr ⟨x.property.1 _ _ _ _ _ _ h₁ hk hl,y.property.1 _ _ _ _ _ _ h₂ hk hl⟩
    have hc := card_union_add_card_inter x.val y.val
    have hn : (x.val ∩ y.val).card=n := by omega
    let v : Four n := ⟨x.val ∩ y.val,hi,hn⟩
    have hxy : x.val ≠ y.val := by
      intro h
      rw [h,union_idempotent] at hh
      omega
    have hmem : (x.val,y.val) ∈ (children v.val).offDiag := by
      apply mem_offDiag.mpr
      have eqx : x.val.card=(x.val ∩ y.val).card+1 := by omega
      have eqy : y.val.card=(x.val ∩ y.val).card+1 := by omega
      exact ⟨(children_iff hi).mpr ⟨x.property.1,inter_subset_left,eqx⟩,
        (children_iff hi).mpr ⟨y.property.1,inter_subset_right,eqy⟩,hxy⟩
    exact ⟨⟨v,⟨(x.val,y.val),hmem⟩⟩,rfl⟩

def pairsWeight (m : ℕ) := (m+4).choose 2

theorem double_pairs (m : ℕ) :
    (m+4)*(m+4)-(m+4) = 2*pairsWeight m := by
  unfold pairsWeight
  have hf : ∀ k : ℕ, 2*(k.choose 2) = k*(k-1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.succ_sub_one]
      by_cases h₀ : k=0
      · subst k;simp
      have hh : k-1+1=k := by omega
      nlinarith
  have hp := hf (m+4)
  rw [show m+4-1=m+3 by omega] at hp
  have he' : (m+4)*(m+4)=(m+4)*(m+3)+(m+4) := by ring
  omega

theorem predecessor_count (n : ℕ) :
    count4 (n+1) = ∑ x : Four n, pairsWeight (support x.val).card := by
  have h : countD (@adjacent4 (n+1)) = 2 * ∑ x : Four n, pairsWeight (support x.val).card := by
    unfold countD
    rw [Nat.card_congr (Equiv.ofBijective _ (fork_bijective n)).symm,
      Nat.card_eq_fintype_card,Fintype.card_sigma,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Fintype.card_coe,offDiag_card,children_size x.property.1,double_pairs]
  rw [count4,h]
  omega

theorem no_empty_edge : count4 0 = 0 := by
  haveI : IsEmpty (Directed (@adjacent4 0)) := by
    constructor
    rintro ⟨⟨x,y⟩,he⟩
    change difference x.val y.val = 2 at he
    rw [card_eq_zero.mp x.property.2,card_eq_zero.mp y.property.2] at he
    simp [difference] at he
  simp [count4,countD]

#print axioms predecessor_count
end Stair

