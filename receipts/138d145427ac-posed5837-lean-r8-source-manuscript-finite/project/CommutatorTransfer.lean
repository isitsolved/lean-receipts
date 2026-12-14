import CommutatorError

/-! §11 (25). Boundary terms are retained until after the finite
telescoping step. No summability of the undifferenced convolution is
required. -/
noncomputable section
open Filter Finset Trinomial.Residues
open scoped Topology
namespace Trinomial.CommutatorError

lemma telescope (F : ℤ → ℝ) (a : ℤ → ℝ)
    (ha : Summable a) (he : ∀ k, a k = F (k+1) - F k)
    (hp : Tendsto (fun n : ℕ => F n) atTop (𝓝 0))
    (hm : Tendsto (fun n : ℕ => F (-↑n)) atTop (𝓝 0)) :
    ∑' k, a k = 0 := by
  have sp : Summable (fun n : ℕ => a n) := ha.comp_injective Nat.cast_injective
  have sm : Summable (fun n : ℕ => a (-(↑n+1))) :=
    ha.comp_injective (i:=fun n : ℕ => -((n:ℤ)+1)) (by intro i j hij; dsimp at hij; omega)
  have ep : HasSum (fun n : ℕ => a n) (0 - F 0) := by
    apply (hasSum_iff_tendsto_nat_of_summable_norm sp.norm).mpr
    have h (n : ℕ) : ∑ i ∈ range n, a i = F n - F 0 := by
      simpa [he] using sum_range_sub (fun i : ℕ => F i) n
    simp only [h]
    exact hp.sub_const _
  have em : HasSum (fun n : ℕ => a (-(↑n+1))) (F 0 - 0) := by
    apply (hasSum_iff_tendsto_nat_of_summable_norm sm.norm).mpr
    have h (n : ℕ) : ∑ i ∈ range n, a (-(↑i+1)) = F 0 - F (-↑n) := by
      have e (i : ℕ) : a (-(↑i+1)) = F (-(i:ℤ)) - F (-↑(i+1:ℕ)) := by
        rw [he,show -((i:ℤ)+1)+1 = -↑i by omega,Nat.cast_add,Nat.cast_one]
      simp only [e]
      simpa [← sum_neg_distrib] using congrArg Neg.neg (sum_range_sub (fun i : ℕ => F (-↑i)) n)
    simp only [h]
    exact hm.const_sub _
  simpa using (HasSum.of_nat_of_neg_add_one (f:=a) ep em).tsum_eq

lemma slide (j n : ℕ) (k : ℤ) : G j (n+12) (k+12) = G j n k := by
  induction j generalizing n with
  | zero =>
    simp only [G,diff,kernel]
    push_cast
    rw [show (n:ℝ)+12-(k+12) = n-k by ring]
  | succ j ih =>
    change G j (n+12+12) (k+12) - G j (n+12) (k+12) = G j (n+12) k - G j n k
    rw [ih,ih]

def boundary (c : ℤ → ℝ) (n i j : ℕ) (k : ℤ) :=
  ∑ l ∈ range 12, zDiff 12 i c (k+l)*G j (n+12) (k+l)

def term (c : ℤ → ℝ) (n i j : ℕ) (k : ℤ) :=
  zDiff 12 i c k * G j n k

lemma step (c : ℤ → ℝ) (n i j : ℕ) (k : ℤ) :
    term c n (i+1) j k - term c n i (j+1) k =
      boundary c n i j (k+1) - boundary c n i j k := by
  let F (t : ℕ) := zDiff 12 i c (k+t)*G j (n+12) (k+t)
  have he : boundary c n i j (k+1) - boundary c n i j k = F 12 - F 0 := by
    rw [← sum_range_sub F, sum_sub_distrib]
    unfold boundary F
    simp only [Nat.cast_add,Nat.cast_one,add_assoc k,add_comm (1:ℤ)]
  rw [he]
  unfold F term
  rw [zDiff,Nat.cast_zero,add_zero]
  norm_num only [Nat.cast_ofNat]
  rw [slide]
  change (_ - _) * _ - _ * (G j (n+12) k - G j n k) = _
  ring

theorem formula25 (c : ℤ → ℝ) (n h : ℕ)
    (hs : ∀ i j, i+j = h → Summable (term c n i j))
    (hp : ∀ i j, i+j+1 = h → Tendsto (fun m : ℕ => boundary c n i j m) atTop (𝓝 0))
    (hm : ∀ i j, i+j+1 = h → Tendsto (fun m : ℕ => boundary c n i j (-↑m)) atTop (𝓝 0)) :
    (∑' k : ℤ, kernel n k * zDiff 12 h c k) = ∑' k : ℤ, c k * G h n k := by
  have aux (i j : ℕ) (he : i+j=h) :
      (∑' k, term c n i j k) = ∑' k : ℤ, c k * G h n k := by
    induction i generalizing j with
    | zero => simp only [zero_add] at he; subst j; rfl
    | succ i ih =>
      have ha := hs (i+1) j he
      have hb := hs i (j+1) (by omega)
      have ht := telescope (boundary c n i j) _ (ha.sub hb)
        (step c n i j) (hp i j (by omega)) (hm i j (by omega))
      rw [ha.tsum_sub hb] at ht
      exact (sub_eq_zero.mp ht).trans (ih (j+1) (by omega))
  rw [← aux h 0 (by omega)]
  apply tsum_congr
  intro k
  exact mul_comm _ _

#print axioms formula25
end Trinomial.CommutatorError
