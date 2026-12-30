import HMatrixStep

/-! Alternating complete blocks of sizes two and four give a six-periodic
valuation of every leading principal determinant. -/
namespace Han

open Matrix

private theorem extra_six (l r : ℕ) : extra (6*l+r) = extra r := by
  unfold extra
  rw [show (6*l+r) % 6 = r % 6 by omega]

/-- The integer matrix criterion used after removing the two initial pivots. -/
theorem matrix_law (S : ℕ → ℕ → ℤ) (hs : ∀ i j, S i j = S j i)
    (hd : ∀ i, 2 ∣ S i i)
    (ha : ∀ l, Block S (6*l) 2) (hb : ∀ l, Block S (6*l+2) 4)
    (ha' : ∀ l, 4 ∣ S (6*l) (6*l) - 2)
    (hb' : ∀ l, 8 ∣ S (6*l+2) (6*l+2) - 4)
    (hc' : ∀ l, 4 ∣ S (6*l+2) (6*l+3) - 2)
    (n : ℕ) : Exact (extra n) (Matrix.of (fun i j : Fin n => S i.val j.val)).det := by
  have step6 (l : ℕ) : Exact 0 (Step.head S (6*l)).det := by
    induction l with
    | zero =>
      rw [Nat.mul_zero, det_fin_zero]
      exact ⟨0,by simp⟩
    | succ l ih =>
      rw [show 6*(l+1) = 6*l+2+4 by omega]
      exact Step.full S hs hd (hb l) (Step.full S hs hd (ha l) ih)
  change Exact (extra n) (Step.head S n).det
  let l := n/6
  have h0 := step6 l
  have h2 := Step.full S hs hd (ha l) h0
  have v0 : Exact 1 (S (6*l) (6*l)) := Exact.iff_dvd.mpr (ha' l)
  have v2 : Exact 2 (S (6*l+2) (6*l+2)) := Exact.iff_dvd.mpr (hb' l)
  have v3 : Exact 1 (S (6*l+2) (6*l+3)) := Exact.iff_dvd.mpr (hc' l)
  have hn : n = 6*l+0 ∨ n = 6*l+1 ∨ n = 6*l+2 ∨
      n = 6*l+3 ∨ n = 6*l+4 ∨ n = 6*l+5 := by omega
  rcases hn with h|h|h|h|h|h <;> rw [h,extra_six]
  · exact h0
  · exact Step.one S hs hd (ha l) h0 (by decide) 1 (by decide) v0
  · exact h2
  · exact Step.one S hs hd (hb l) h2 (by decide) 2 (by decide) v2
  · exact Step.two S hs hd (hb l) h2 v2 v3
  · exact Step.three S hs hd (hb l) h2 v2

end Han
#print axioms Han.matrix_law
