import ResidueRecoveryGrid

/-! Lemma 4 on the interval of the manuscript. The nodes start at
108h, a multiple of 12, and end at most at 324h for A ≤ h. -/
noncomputable section
open Finset
namespace Trinomial.ResidueRecovery

def pole (h A i : ℕ) : ℤ := i - 12*(h:ℤ) - 3*(A:ℤ)
def node (h i : ℕ) := 12*(9*h+i)

def sampled (h A : ℕ) (c : ℤ → ℝ) (n : ℕ) :=
  frac (12*h+6*A) (fun j => (pole h A j:ℝ)) (fun j => c (pole h A j)) n

def cost (h A : ℕ) (E : ℝ) :=
  (((12*h+6*A : ℕ):ℝ)+1)*E*(339*h)*((2*Real.exp 1*29)^(12*h+6*A))^2

theorem lemma4 (h A : ℕ) (hh : 0 < h) (ha : A ≤ h) (c : ℤ → ℝ) (E : ℝ)
    (he : ∀ n : ℕ, 12 ∣ n → 100*h ≤ n → n ≤ 1000*h → |sampled h A c n| ≤ E)
    (k : ℤ) (hl : -12*(h:ℤ)-3*A ≤ k) (hu : k ≤ 3*(A:ℤ)) :
    |c k| ≤ cost h A E := by
  let j := (k+12*h+3*A).toNat
  have hj : j ∈ range (12*h+6*A+1) := by rw [mem_range]; unfold j; omega
  have hkj : pole h A j = k := by unfold pole j;omega
  rw [← hkj]
  refine recover_grid (12*h+6*A) (fun i => (node h i:ℝ)) (fun i => (pole h A i:ℝ))
    (fun i => c (pole h A i)) (339*h) 29 E ?_ ?_ ?_ ?_ ?_ hj
  · intro i _ l _
    unfold node
    push_cast
    rw [show (12:ℝ)*(9*h+i)-12*(9*h+l) = 12*((i:ℝ)-l) by ring,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ) < 12)]
    linarith [abs_nonneg ((i:ℝ)-l)]
  · intro i _ l _
    unfold pole
    push_cast
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
  · intro i hi l hl
    rw [mem_range] at hi hl
    have h1 : (pole h A l:ℝ) < node h i := by
      exact_mod_cast (by unfold pole node; omega : pole h A l < (node h i:ℤ))
    have h2 : (node h i:ℝ) - pole h A l ≤ 339*h := by
      exact_mod_cast (by unfold pole node;omega : (node h i:ℤ) - pole h A l ≤ 339*(h:ℤ))
    exact ⟨h1.ne',by rwa [abs_of_pos (sub_pos.mpr h1)]⟩
  · exact_mod_cast (by omega : 339*h ≤ 29*(12*h+6*A))
  · intro i hi
    rw [mem_range] at hi
    exact he (node h i) (dvd_mul_right _ _) (by unfold node;omega) (by unfold node;omega)

#print axioms lemma4
end Trinomial.ResidueRecovery
