import RCount

/-!
Sharp discrepancy of the first counting function on intervals [0, 5^k).
The six positive-index states are encoded by (bit n, extra n, extra (n+1)).
The relaxed lower offset is needed only at n=2, k=1.
-/
namespace FiveHan
namespace Sharp

private structure Offsets where
  gap : ℕ
  low : ℕ
  high : ℕ

private def offsets (e : ℤ) (u v : ℕ) : Offsets :=
  if e = 0 then ⟨1-v, 1+3*(1-v)-u, 1+2*v⟩
  else ⟨u+v, 1+3*(u+v), 2-v⟩

private def state (n : ℕ) : Offsets := offsets (bit n) (extra n) (extra (n+1))

private lemma pairs (n : ℕ) (hn : 1 ≤ n) :
    (extra n = 0 ∧ extra (n+1) = 0) ∨
    (extra n = 0 ∧ extra (n+1) = 1) ∨
    (extra n = 1 ∧ extra (n+1) = 0) := by
  have h : ¬ (2 ∣ D n ∧ 2 ∣ D (n+1)) := by
    obtain ⟨hx, hy, hz, ho⟩ := D_pair n hn
    unfold Int.ModEq at hx hy hz ho
    rcases bit_cases n with he | he
    · specialize hz he
      omega
    · specialize ho he
      omega
  unfold extra
  split_ifs <;> omega

private lemma limits (n : ℕ) (hn : 1 ≤ n) :
    (state n).gap ≤ 1 ∧ 2 ≤ (state n).high + 3 * (state n).gap ∧
    (state n).low ≤ 1 + 3 * (state n).gap := by
  unfold state
  rcases bit_cases n with he | he <;>
    rcases pairs n hn with ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ <;>
    rw [he,hu,hv] <;> decide

private def pref (f : ℕ → ℕ) (n r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range r, f (5*n+i)

/-- A transition with r added positions and prefix counts p,q. The second inequality
    gives the full lower offset at the child from the relaxed one at the parent. -/
private abbrev Fits (i j : Offsets) (r p q : ℕ) : Prop :=
  i.gap + q = j.gap + p ∧
  1 + 3 * j.gap + r ≤ 2 * i.low + 3 * q ∧
  j.high + 3 * q ≤ 2 * i.high + r

private def step (n r : ℕ) : Prop :=
  Fits (state n) (state (5*n+r)) r (pref extra n r) (pref companion n r)

/-- Verify all thirty entries of the six-state table. -/
private lemma steps (n : ℕ) (hn : 1 ≤ n) (r : ℕ) (hr : r < 5) : step n r := by
  suffices step n 0 ∧ step n 1 ∧ step n 2 ∧ step n 3 ∧ step n 4 by
    have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hr' with rfl | rfl | rfl | rfl | rfl
    · exact this.1
    · exact this.2.1
    · exact this.2.2.1
    · exact this.2.2.2.1
    · exact this.2.2.2.2
  have h₅ : extra (5*n+4+1) = extra (n+1) := by
    rw [show 5*n+4+1 = 5*(n+1) by omega, extra_five]
  unfold step state pref
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add,
    Nat.add_zero, bit_five, bit_five_one, bit_five_two, bit_five_three, bit_five_four, h₅]
  rcases bit_cases n with he | he
  · obtain ⟨t₀,t₁,t₂,t₃,t₄,b₀,b₁,b₂,b₃,_⟩ := count_row_zero n hn he
    simp only [he,t₀,t₁,t₂,t₃,t₄,b₀,b₁,b₂,b₃]
    rcases pairs n hn with ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ <;> rw [hu,hv] <;> decide
  · obtain ⟨t₀,t₁,t₂,t₃,t₄,b₀,b₁,b₂,b₃,_⟩ := count_row_one n hn he
    simp only [he,t₀,t₁,t₂,t₃,t₄,b₀,b₁,b₂,b₃]
    rcases pairs n hn with ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ <;> rw [hu,hv] <;> decide

private def Bounds (n k : ℕ) : Prop :=
  companionCount n = upperCount n + (state n).gap ∧
  n + (state n).low ≤ 3 * companionCount n + 2^k ∧
  3 * companionCount n + (state n).high ≤ n + 2^k ∧
  (2 ≤ k → n + 1 + 3 * (state n).gap ≤ 3 * companionCount n + 2^k)

private lemma base (n k : ℕ) (hn : 1 ≤ n) (hm : n < 5) (hk : 1 ≤ k) :
    Bounds n k := by
  have hp : 2 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hp' : 2 ≤ k → 4 ≤ 2^k := fun h => Nat.pow_le_pow_right (by decide : 0 < 2) h
  have e₁ : bit 1 = 0 := bit_five_one 0
  have e₂ : bit 2 = 0 := (bit_five_two 0).trans bit_zero
  have e₃ : bit 3 = 1 := bit_five_three 0
  have e₄ : bit 4 = 1 := bit_five_four 0
  obtain ⟨t₀,t₁,t₂,t₃,t₄,b₀,b₁,b₂,b₃,_⟩ := count_initial
  have t₅ : extra 5 = 0 := by simpa using extra_pow 1
  have hs : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases hs with rfl | rfl | rfl | rfl <;>
    norm_num [Bounds, state, offsets, upperCount, companionCount, Finset.sum_range_succ,
      t₀,t₁,t₂,t₃,t₄,t₅,b₀,b₁,b₂,b₃,e₁,e₂,e₃,e₄] <;> omega

private lemma advance (n k : ℕ) (hn : 1 ≤ n) (r : ℕ) (hr : r < 5) (hb : Bounds n k) :
    Bounds (5*n+r) (k+1) := by
  have ht : upperCount (5*n+r) = upperCount (5*n) + pref extra n r := by
    unfold upperCount pref
    rw [Finset.sum_range_add]
  have hs : companionCount (5*n+r) = companionCount (5*n) + pref companion n r := by
    unfold companionCount pref
    rw [Finset.sum_range_add]
  have hf := count_five n
  have hl := (limits (5*n+r) (by omega)).2.2
  have ha := steps n hn r hr
  unfold step Fits at ha
  unfold Bounds at hb ⊢
  rw [pow_succ]
  omega

private lemma bounds (n k : ℕ) (hn : 1 ≤ n) (hm : n < 5^k) : Bounds n k := by
  induction k generalizing n with
  | zero => rw [pow_zero] at hm; omega
  | succ k ih =>
    by_cases h : n < 5
    · exact base n (k+1) hn h (by omega)
    rw [pow_succ] at hm
    have hq : 1 ≤ n/5 := by omega
    have hb := advance (n/5) k hq (n%5) (by omega) (ih (n/5) hq (by omega))
    rw [show 5*(n/5)+n%5 = n by omega] at hb
    exact hb

end Sharp

theorem count_gap (n : ℕ) :
    upperCount n ≤ companionCount n ∧ companionCount n ≤ upperCount n + 1 := by
  by_cases h : n = 0
  · simp [h,upperCount,companionCount]
  have hp : n < 5^n := by
    clear h
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have h₁ := (Sharp.bounds n n (by omega) hp).1
  have h₂ := (Sharp.limits n (by omega)).1
  omega

theorem sharp_bound (N k : ℕ) (hk : 2 ≤ k) (hn : N < 5^k) :
    N + 1 ≤ 3 * upperCount N + 2^k ∧ 3 * upperCount N + 2 ≤ N + 2^k := by
  by_cases h : N = 0
  · have hp : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    simp only [h, upperCount, Finset.range_zero, Finset.sum_empty]
    omega
  obtain ⟨hs, _, hu, hl⟩ := Sharp.bounds N k (by omega) hn
  have hL := hl hk
  have hU := (Sharp.limits N (by omega)).2.1
  omega

end FiveHan
