import StairRows
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Data.Fintype.BigOperators

namespace Stair
open Finset PowerSeries
noncomputable section
set_option maxHeartbeats 4200000
variable {u : Key} {S : Finset Key} {n : ℕ}

def slice (S : Finset Key) (n : ℕ) :=
  (univ : Finset (Four n)).filter (fun x => support x.val ⊆ S)

def weight (S : Finset Key) (w : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ x ∈ slice S n, w (support x.val).card

def gen (S : Finset Key) (w : ℕ → ℤ) : ℤ⟦X⟧ := PowerSeries.mk (weight S w)
def deltaW (w : ℕ → ℤ) (i : ℕ) := w (i+1) - w i

theorem mem_slice (S : Finset Key) (x : Four n) : x ∈ slice S n ↔ support x.val ⊆ S := by
  simp [slice]

theorem split_weight (hu : u ∉ S) (n : ℕ) (w : ℕ → ℤ) :
    weight (insert u S) w n - weight S w n =
    ∑ x ∈ (slice (insert u S) n).filter (fun x => u ∈ support x.val), w (support x.val).card := by
  have he : (slice (insert u S) n).filter (fun x => u ∉ support x.val) = slice S n := by
    ext x
    simp only [mem_filter,mem_slice]
    constructor
    · rintro ⟨h₁,h₂⟩ v hv
      exact (mem_insert.mp (h₁ hv)).resolve_left (fun e => h₂ (e ▸ hv))
    · intro h
      exact ⟨h.trans (subset_insert _ _),fun hu' => hu (h hu')⟩
  rw [sub_eq_iff_eq_add,weight,weight,←he]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

def liftRow (u : Key) (x : Four n) : Four (n+(u.2+1)) :=
  ⟨adjoin x.val u,adjoin_young x.property.1 _,by rw [adjoin_size,x.property.2]⟩

theorem lift_bij (u : Key) (n : ℕ) (S : Finset Key) (w : ℕ → ℤ) :
    (∑ x ∈ slice (insert u S) n, w (support (liftRow u x).val).card) =
    ∑ y ∈ (slice (insert u S) (n+(u.2+1))).filter (fun y => u ∈ support y.val),
      w (support y.val).card := by
  apply sum_bij (fun x _ => liftRow u x)
  · intro x hx
    rw [mem_filter,mem_slice]
    change support (adjoin x.val u) ⊆ _ ∧ u ∈ support (adjoin x.val u)
    rw [support_adjoin x.property.1]
    exact ⟨insert_subset (mem_insert_self _ _) ((mem_slice _ _).mp hx),mem_insert_self _ _⟩
  · intro x _ y _ he
    have h : adjoin x.val u=adjoin y.val u := congrArg Subtype.val he
    have hh := congrArg (fun X => strip X u) h
    dsimp only at hh
    rw [strip_adjoin x.property.1,strip_adjoin y.property.1] at hh
    exact Subtype.ext hh
  · intro y hy
    rw [mem_filter,mem_slice] at hy
    have hs := strip_young y.property.1 hy.2
    have he := adjoin_strip y.property.1 hy.2
    have he' := congrArg Finset.card he
    rw [adjoin_size,y.property.2] at he'
    refine ⟨⟨strip y.val u,hs,by omega⟩,?_,Subtype.ext he⟩
    rw [mem_slice]
    have hs' := support_adjoin hs u
    rw [he] at hs'
    exact (subset_insert _ _).trans (hs' ▸ hy.1)
  · intro _ _;rfl

theorem weight_rec (hu : u ∉ S) (w : ℕ → ℤ) (n : ℕ) :
    weight (insert u S) w (n+(u.2+1)) - weight S w (n+(u.2+1)) =
      weight (insert u S) w n + weight S (deltaW w) n := by
  rw [split_weight hu,←lift_bij,weight,weight]
  have he : slice S n = (slice (insert u S) n).filter (fun x => u ∉ support x.val) := by
    ext x
    simp only [mem_filter,mem_slice]
    constructor
    · intro h
      exact ⟨h.trans (subset_insert _ _),fun hu' => hu (h hu')⟩
    · rintro ⟨h₁,h₂⟩ v hv
      exact (mem_insert.mp (h₁ hv)).resolve_left (fun e => h₂ (e ▸ hv))
  rw [he,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  change w (support (adjoin x.val u)).card = _
  rw [support_adjoin x.property.1]
  by_cases h : u∈support x.val
  · simp [h]
  · rw [card_insert_of_notMem h]
    simp [h,deltaW]

theorem weight_small (hu : u ∉ S) (w : ℕ → ℤ) (hn : n<u.2+1) :
    weight (insert u S) w n = weight S w n := by
  rw [← sub_eq_zero,split_weight hu]
  apply sum_eq_zero
  intro x hx
  have h := (mem_filter.mp hx).2
  have hh := (mem_product.mp (mem_filter.mp h).1).2
  rw [mem_range,x.property.2] at hh
  omega

theorem series_rec (hu : u ∉ S) (w : ℕ → ℤ) :
    (1-X^(u.2+1))*gen (insert u S) w = gen S w + X^(u.2+1)*gen S (deltaW w) := by
  apply PowerSeries.ext
  intro n
  rw [sub_mul,one_mul,map_sub,map_add,coeff_X_pow_mul',coeff_X_pow_mul']
  simp only [gen,coeff_mk]
  split
  · next h =>
    obtain ⟨k,he⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm] at he
    rw [he,Nat.add_sub_cancel]
    linarith only [weight_rec hu w k]
  · rw [sub_zero,add_zero]
    exact weight_small hu w (by omega)

#print axioms series_rec
end
end Stair

