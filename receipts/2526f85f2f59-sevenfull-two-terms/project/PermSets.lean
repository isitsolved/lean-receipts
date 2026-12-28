import Permutations
namespace Blockwise
open Finset
noncomputable section
open scoped Classical
def simples (n : ℕ) := univ.filter (fun π : P n => Simple π)
@[simp] theorem mem_simples {n : ℕ} {π : P n} : π ∈ simples n ↔ Simple π := by simp [simples]

def tailSet (n : ℕ) := (Icc 6 (n-4)).biUnion (intervals n)
theorem tail_bound (n : ℕ) (hn : 14 ≤ n) :
    n^4 * (tailSet n).card ≤ 760000*n.factorial := by
  let S := Icc 7 (n-7)
  let M := S.biUnion (intervals n)
  have hm : n^4 * M.card ≤ 645120*n.factorial := by
    have u : n^5 * M.card ≤ S.card * (645120 * n.factorial) := by
      apply union_mul
      intro k hk
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hk
      exact cancel_bound (r:=7) (by omega) (by omega) h₁ h₂ 5 rfl
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
    rw [← mul_assoc, ← pow_succ']
    exact u.trans (Nat.mul_le_mul_right _ (by simp [S,Nat.card_Icc];omega))
  have h6 := cancel_bound (n:=n) (r:=6) (k:=6) (by omega) (by omega) le_rfl (by omega) 4 rfl
  change n^4 * (intervals n 6).card ≤ 46080 * n.factorial at h6
  have hb (k : ℕ) (h1 : n-6 ≤ k) (h2 : k ≤ n-4) :
      n^4 * (intervals n k).card ≤ 18816*n.factorial := by
    have h := power_bound (n:=n) (r:=4) (k:=k) (by omega) (by omega) h2
    calc
      _ ≤ _ := h
      _ ≤ (2^4 * Nat.factorial 4) * (7^2 * n.factorial) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
      _ = _ := by rw [←mul_assoc]; rfl
  let E := (Icc (n-6) (n-4)).biUnion (intervals n)
  have he : n^4 * E.card ≤ 56448*n.factorial := by
    have u : n^4 * E.card ≤ (Icc (n-6) (n-4)).card * (18816 * n.factorial) :=
      union_mul _ _ _ _ (fun k hk => hb k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2)
    rw [Nat.card_Icc,show n-4+1-(n-6)=3 by omega,←mul_assoc] at u
    exact u
  have hsub : tailSet n ⊆ M ∪ intervals n 6 ∪ E := by
    intro π hp
    obtain ⟨k,hk,hπ⟩ := mem_biUnion.mp hp
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hk
    simp only [mem_union]
    rcases (show (7 ≤ k ∧ k ≤ n-7) ∨ k=6 ∨ (n-6 ≤ k ∧ k ≤ n-4) by omega) with h|rfl|h
    · exact .inl (.inl (mem_biUnion.mpr ⟨k,mem_Icc.mpr h,hπ⟩))
    · exact .inl (.inr hπ)
    · exact .inr (mem_biUnion.mpr ⟨k,mem_Icc.mpr h,hπ⟩)
  have hj : (tailSet n).card ≤ M.card + (intervals n 6).card + E.card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) le_rfl))
  have H := Nat.mul_le_mul_left (n^4) hj
  simp only [Nat.mul_add] at H
  omega
end
end Blockwise
