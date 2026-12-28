import AdjFree
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace Blockwise
namespace AdjProb
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
variable {m n k i j : ℕ} {T S : Finset ℕ}

def choices (m k : ℕ) := (range m).powersetCard k

def contain (m k : ℕ) (T : Finset ℕ) := (choices m k).filter (T ⊆ ·)

theorem choices_card (m k : ℕ) : (choices m k).card = m.choose k := by
  rw [choices,card_powersetCard,card_range]

theorem contain_count (ht : T ⊆ range m) (hk : T.card ≤ k) :
    (contain m k T).card=(m-T.card).choose (k-T.card) := by
  let U := range m \ T
  have hU : U.card=m-T.card := by rw [show U=range m \ T from rfl,card_sdiff_of_subset ht,card_range]
  rw [←hU,←card_powersetCard]
  refine card_bij (fun S _ => S \ T) ?_ ?_ ?_
  · intro S hS
    simp only [contain,choices,mem_filter,mem_powersetCard] at hS
    exact mem_powersetCard.mpr
      ⟨sdiff_subset_sdiff hS.1.1 Subset.rfl,by rw [card_sdiff_of_subset hS.2,hS.1.2]⟩
  · intro S hS R hR he
    have h₁ := (mem_filter.mp hS).2
    have h₂ := (mem_filter.mp hR).2
    exact (sdiff_union_of_subset h₁).symm.trans
      ((congrArg (fun s => s ∪ T) he).trans (sdiff_union_of_subset h₂))
  · intro S hS
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
    have h₁ : S ⊆ range m := fun _ hx => (mem_sdiff.mp (hs hx)).1
    have h₂ : Disjoint S T := disjoint_left.mpr (fun _ hx => (mem_sdiff.mp (hs hx)).2)
    refine ⟨S ∪ T,mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨union_subset h₁ ht,by rw [card_union_of_disjoint h₂,hc];omega⟩,subset_union_right⟩,?_⟩
    ext x
    simp only [mem_sdiff,mem_union]
    have : x ∈ S → x ∉ T := fun hx => disjoint_left.mp h₂ hx
    tauto

theorem contain_exact (ht : T ⊆ range m) (k : ℕ) :
    (contain m k T).card * m.descFactorial T.card =
      m.choose k * k.descFactorial T.card := by
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose]
  by_cases hk : T.card ≤ k
  · rw [contain_count ht hk]
    have he := Nat.choose_mul (n:=m) hk
    exact (show (m-T.card).choose (k-T.card) * (T.card.factorial * m.choose T.card) =
      T.card.factorial * (m.choose T.card * (m-T.card).choose (k-T.card)) by ring).trans
        (by rw [←he];ring)
  · have he : contain m k T = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro S hS
      have h₁ := card_le_card (mem_filter.mp hS).2
      have h₂ := (mem_powersetCard.mp (mem_filter.mp hS).1).2
      omega
    rw [he,card_empty,Nat.choose_eq_zero_of_lt (by omega : k<T.card)]
    simp

theorem desc_lower (hn : 8 ≤ n) {d : ℕ} (hd : d ≤ 4) :
    n^d ≤ 2^d * (n-1).descFactorial d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,pow_succ,Nat.descFactorial_succ]
    have h₁ := Nat.mul_le_mul (ih (by omega)) (show n ≤ 2*(n-1-d) by omega)
    apply h₁.trans_eq
    ring

theorem contain_bound (hn : 8 ≤ n) (ht : T ⊆ range (n-1)) (k : ℕ) :
    (contain (n-1) k T).card * n^T.card ≤
      (n-1).choose k * (2*k)^T.card ∨ 4<T.card := by
  by_cases hd : T.card≤4
  · left
    calc
      _ ≤ (contain (n-1) k T).card * (2^T.card * (n-1).descFactorial T.card) :=
        Nat.mul_le_mul_left _ (desc_lower hn hd)
      _ = 2^T.card * ((contain (n-1) k T).card * (n-1).descFactorial T.card) := by ring
      _ = 2^T.card * ((n-1).choose k * k.descFactorial T.card) := by rw [contain_exact ht]
      _ ≤ 2^T.card * ((n-1).choose k * k^T.card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _))
      _ = _ := by rw [mul_pow];ring
  · right;omega

#print axioms contain_exact
#print axioms contain_bound
end
end AdjProb
end Blockwise

