import AdjDensity

namespace Blockwise
namespace AdjProb
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
variable {m n k i j : ℕ} {T S : Finset ℕ}

def duo (i : ℕ) : Finset ℕ := {i,i+1}

theorem duo_subset (hi : i<m-1) : duo i ⊆ range m := by
  intro x hx
  simp [duo] at hx
  rw [mem_range]
  omega

theorem duo_card (i : ℕ) : (duo i).card = 2 := by simp [duo]

theorem duo_runs (hs : S ⊆ range m) :
    runsPairs S = ((range (m-1)).filter fun i => duo i ⊆ S).card := by
  unfold runsPairs
  congr 1
  ext i
  simp only [mem_filter,mem_range,duo,insert_subset_iff,singleton_subset_iff]
  exact ⟨fun h => ⟨by have := mem_range.mp (hs h.2);omega,h⟩,fun h => h.2⟩

theorem first_moment (hm : 2≤m) (k : ℕ) :
    (∑ S ∈ choices m k, runsPairs S) * m = m.choose k * (k*(k-1)) := by
  have h₁ : (∑ S ∈ choices m k, runsPairs S) =
      ∑ i ∈ range (m-1), (contain m k (duo i)).card := by
    calc
      _ = ∑ S ∈ choices m k, ∑ i ∈ range (m-1), if duo i ⊆ S then 1 else 0 := by
        apply sum_congr rfl
        intro S hS
        rw [duo_runs (mem_powersetCard.mp hS).1,←sum_filter]
        simp
      _ = _ := by
        rw [sum_comm]
        simp [contain]
  rw [h₁]
  apply Nat.eq_of_mul_eq_mul_right (show 0<m-1 by omega)
  rw [sum_mul,sum_mul]
  have he (i : ℕ) (hi : i∈range (m-1)) :
      (contain m k (duo i)).card*m*(m-1) = m.choose k * (k*(k-1)) := by
    have h := contain_exact (duo_subset (mem_range.mp hi)) k
    rw [duo_card] at h
    simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,mul_one] at h
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
  rw [sum_congr rfl he,sum_const,card_range,smul_eq_mul,Nat.mul_comm]

theorem double_runs (hs : S ⊆ range m) :
    runsPairs S * (runsPairs S - 1) =
      ∑ i ∈ range (m-1), ∑ j ∈ range (m-1),
        if i≠j ∧ duo i ∪ duo j ⊆ S then 1 else 0 := by
  let L := (range (m-1)).filter (fun i => duo i ⊆ S)
  have he : L.offDiag = (range (m-1) ×ˢ range (m-1)).filter
      (fun t => t.1≠t.2 ∧ duo t.1 ∪ duo t.2 ⊆ S) := by
    ext t
    simp only [L,mem_filter,mem_product,mem_offDiag,union_subset_iff]
    tauto
  rw [duo_runs hs,Nat.mul_sub,mul_one,←offDiag_card]
  rw [show ((range (m-1)).filter fun i => duo i ⊆ S) = L by rfl,he]
  rw [←sum_product',←sum_filter]
  simp

def joint (m k i j : ℕ) :=
  if i≠j then (contain m k (duo i ∪ duo j)).card else 0

theorem second_moment (m k : ℕ) :
    (∑ S ∈ choices m k, runsPairs S * (runsPairs S - 1)) =
      ∑ i ∈ range (m-1), ∑ j ∈ range (m-1), joint m k i j := by
  calc
    _ = ∑ S ∈ choices m k, ∑ i ∈ range (m-1), ∑ j ∈ range (m-1),
        if i≠j ∧ duo i ∪ duo j ⊆ S then 1 else 0 := by
      exact sum_congr rfl (fun _ h => double_runs (mem_powersetCard.mp h).1)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      by_cases e : i=j <;> simp [joint,e,contain]

theorem consecutive_card (i : ℕ) : (duo i ∪ duo (i+1)).card = 3 := by
  have he : duo i ∪ duo (i+1) = {i,i+1,i+2} := by
    ext j
    simp only [duo,mem_union,mem_insert,mem_singleton]
    omega
  rw [he]
  simp

theorem separate_card (hi : i≠j) (h₁ : i+1≠j) (h₂ : j+1≠i) :
    (duo i ∪ duo j).card=4 := by
  have hd : Disjoint (duo i) (duo j) := by
    apply disjoint_left.mpr
    intro x hx hy
    simp [duo] at hx hy
    omega
  rw [card_union_of_disjoint hd,duo_card,duo_card]

theorem joint_le (hn : 8≤n) (k : ℕ) (hi : i<n-1-1) (hj : j<n-1-1) :
    joint (n-1) k i j * n^4 ≤
    (n-1).choose k*(2*k)^4 +
      (if j=i+1 then (n-1).choose k*(2*k)^3*n else 0) +
      (if j=i-1 then (n-1).choose k*(2*k)^3*n else 0) := by
  have hh := contain_bound hn (union_subset (duo_subset hi) (duo_subset hj)) k
  unfold joint
  by_cases e : i=j
  · simp [e]
  rw [if_pos e]
  have hm (he : (duo i ∪ duo j).card = 3) :
      (contain (n-1) k (duo i ∪ duo j)).card * n^4 ≤ (n-1).choose k * (2*k)^3*n := by
    rw [he] at hh
    have h := Nat.mul_le_mul_right n (hh.resolve_right (by omega))
    rw [pow_succ,←Nat.mul_assoc]
    exact h
  by_cases h₁ : i+1=j
  · have he : (duo i ∪ duo j).card=3 := by rw [←h₁,consecutive_card]
    rw [if_pos h₁.symm]
    have := hm he
    omega
  by_cases h₂ : j+1=i
  · have he : (duo i ∪ duo j).card=3 := by rw [←h₂,union_comm,consecutive_card]
    rw [if_pos (show j=i-1 by omega)]
    have := hm he
    omega
  rw [separate_card e h₁ h₂] at hh
  omega

theorem single_sum (m t a : ℕ) : (∑ j ∈ range m, if j=t then a else 0) ≤ a := by
  rw [sum_ite_eq']
  split <;> omega

theorem second_bound (hn : 8≤n) (k : ℕ) :
    (∑ S ∈ choices (n-1) k, runsPairs S * (runsPairs S - 1)) * n^2 ≤
      32*(k+1)^4*(n-1).choose k := by
  let B := (n-1).choose k
  let M := n-1-1
  have hm : M≤n := by unfold M;omega
  have hl (i) (hi : i∈range M) :
      (∑ j ∈ range M, joint (n-1) k i j)*n^4 ≤ 32*(k+1)^4*B*n := by
    rw [sum_mul]
    apply (sum_le_sum (fun j hj => joint_le hn k (mem_range.mp hi)
      (show j<n-1-1 from mem_range.mp hj))).trans
    rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,smul_eq_mul]
    apply (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hm)
      (single_sum M (i+1) _)) (single_sum M (i-1) _)).trans
    change n*(B*(2*k)^4)+B*(2*k)^3*n+B*(2*k)^3*n ≤ _
    have hh : (2*k)^4 + 2*(2*k)^3 ≤ 32*(k+1)^4 := by
      linarith only [Nat.zero_le k,Nat.zero_le (k^2),Nat.zero_le (k^3),Nat.zero_le (k^4)]
    calc
      _ = ((2*k)^4 + 2*(2*k)^3)*B*n := by ring
      _ ≤ _ := Nat.mul_le_mul_right n (Nat.mul_le_mul_right B hh)
  rw [second_moment]
  apply Nat.le_of_mul_le_mul_right _ (show 0<n^2 by positivity)
  rw [mul_assoc,←pow_add,sum_mul]
  apply (sum_le_sum hl).trans
  rw [sum_const,card_range,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ hm).trans_eq (by unfold B;ring)

#print axioms first_moment
#print axioms second_bound
end
end AdjProb
end Blockwise

