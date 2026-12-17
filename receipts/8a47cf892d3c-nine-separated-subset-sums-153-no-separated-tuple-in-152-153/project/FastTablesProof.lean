import SubsetSumCore
import CutoffLemma
import HarperTables
import FastTables

open Finset BigOperators

namespace SubsetSums153

/-! ### Fast O(log N) `pre9Fast` and `suc9Fast` soundness via covering-relation DP -/

/-- Immediate covering predecessors of `m < 512` in the 9-cube suffix-dominance poset. -/
def covPred9 (m : Nat) : List Nat :=
  (List.range 9).foldl (fun acc i =>
    if Nat.testBit m i then
      let acc1 := (m ^^^ (1 <<< i)) :: acc
      if i > 0 && !(Nat.testBit m (i - 1)) then
        (m ^^^ (3 <<< (i - 1))) :: acc1
      else acc1
    else acc) []

/-- Immediate covering successors of `m < 512` in the 9-cube suffix-dominance poset. -/
def covSucc9 (m : Nat) : List Nat :=
  (List.range 9).foldl (fun acc i =>
    if !(Nat.testBit m i) then
      let acc1 := (m ^^^ (1 <<< i)) :: acc
      if i > 0 && Nat.testBit m (i - 1) then
        (m ^^^ (3 <<< (i - 1))) :: acc1
      else acc1
    else acc) []

def pre9DPCheck : Bool :=
  (List.range 512).all (fun m =>
    pre9Fast m == (1 <<< m) ||| (covPred9 m).foldl (fun acc p => acc ||| pre9Fast p) 0)

def suc9DPCheck : Bool :=
  (List.range 512).all (fun m =>
    suc9Fast m == (1 <<< m) ||| (covSucc9 m).foldl (fun acc q => acc ||| suc9Fast q) 0)

theorem pre9DPCheck_ok : pre9DPCheck = true := by decide +kernel
theorem suc9DPCheck_ok : suc9DPCheck = true := by decide +kernel

theorem pre9Fast_lt_ok : (List.range 512).all (fun m => decide (pre9Fast m < 2 ^ 512)) = true := by
  decide +kernel

theorem suc9Fast_lt_ok : (List.range 512).all (fun m => decide (suc9Fast m < 2 ^ 512)) = true := by
  decide +kernel

lemma pre9Fast_lt (m : Fin 512) : pre9Fast m.val < 2 ^ 512 := by
  have h := List.all_eq_true.mp pre9Fast_lt_ok m.val (List.mem_range.mpr m.isLt)
  exact of_decide_eq_true h

lemma suc9Fast_lt (m : Fin 512) : suc9Fast m.val < 2 ^ 512 := by
  have h := List.all_eq_true.mp suc9Fast_lt_ok m.val (List.mem_range.mpr m.isLt)
  exact of_decide_eq_true h

private lemma testBit_foldl_or (f : Nat → Nat) (ls : List Nat) (acc a : Nat) :
    Nat.testBit (ls.foldl (fun s x => s ||| f x) acc) a = true ↔
      Nat.testBit acc a = true ∨ ∃ x ∈ ls, Nat.testBit (f x) a = true := by
  induction ls generalizing acc with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
    constructor
    · rintro ((hacc | hx) | ⟨y, hy, hfy⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨x, Or.inl rfl, hx⟩
      · exact Or.inr ⟨y, Or.inr hy, hfy⟩
    · rintro (hacc | ⟨y, rfl | hy, hfy⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr hfy)
      · exact Or.inr ⟨y, hy, hfy⟩

private lemma testBit_one_shiftLeft (m a : Nat) :
    Nat.testBit (1 <<< m) a = true ↔ a = m := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : a = m
  · subst h; simp
  · by_cases hle : m ≤ a
    · cases hk : a - m with
      | zero => omega
      | succ k => simp [hle, Nat.testBit_succ, h]
    · simp [hle, h]

private lemma testBit_xor_one_shiftLeft (m i k : Nat) :
    Nat.testBit (m ^^^ (1 <<< i)) k = xor (Nat.testBit m k) (decide (k = i)) := by
  rw [Nat.testBit_xor]
  congr 1
  by_cases h : k = i
  · subst h; rw [decide_eq_true rfl]; exact (testBit_one_shiftLeft k k).mpr rfl
  · rw [decide_eq_false h, Bool.eq_false_iff]
    intro ht; exact h ((testBit_one_shiftLeft i k).mp ht)

private lemma testBit_xor_three_shiftLeft (m j k : Nat) :
    Nat.testBit (m ^^^ (3 <<< j)) k = xor (Nat.testBit m k) (decide (k = j ∨ k = j + 1)) := by
  rw [Nat.testBit_xor]
  congr 1
  rw [Nat.testBit_shiftLeft]
  by_cases h1 : k = j
  · subst h1; simp
  · by_cases h2 : k = j + 1
    · subst h2
      have hge : j ≤ j + 1 := by omega
      have hsub : j + 1 - j = 1 := by omega
      simp [hge, hsub]; decide
    · have hne : ¬(k = j ∨ k = j + 1) := fun h => h.elim h1 h2
      simp only [hne, decide_false]
      by_cases hle : j ≤ k
      · have hge2 : k - j ≥ 2 := by omega
        have hlt : (3 : Nat) < 2 ^ (k - j) := by
          calc (3 : Nat) < 4 := by omega
          _ = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (k - j) := Nat.pow_le_pow_right (by omega) hge2
        simp [hle, Nat.testBit_lt_two_pow hlt]
      · simp [hle]

private lemma lt_of_clear_bit {m i : Nat} (hm : Nat.testBit m i = true) :
    m ^^^ (1 <<< i) < m := by
  have hpow : 2 ^ i ≤ m := by
    by_contra hlt; push_neg at hlt
    rw [Nat.testBit_lt_two_pow hlt] at hm; exact Bool.false_ne_true hm
  have hsub : (m ^^^ (1 <<< i)) + 2 ^ i = m := by
    apply Nat.eq_of_testBit_eq; intro k
    have hfalse : Nat.testBit (m ^^^ (1 <<< i)) i = false := by
      rw [testBit_xor_one_shiftLeft, hm]; simp
    rw [testBit_add_two_pow_of_false _ i k hfalse, testBit_xor_one_shiftLeft]
    by_cases hki : k = i
    · subst hki; simp [hm]
    · simp [hki]
  have : 0 < 2 ^ i := Nat.two_pow_pos i
  omega

private lemma lt_of_shift_down {m i : Nat} (hi : i > 0) (hm1 : Nat.testBit m i = true)
    (hm0 : Nat.testBit m (i - 1) = false) :
    m ^^^ (3 <<< (i - 1)) < m := by
  have h1 : (m ^^^ (3 <<< (i - 1))) + 2 ^ (i - 1) = m := by
    have hclr : (m ^^^ (1 <<< i)) + 2 ^ i = m := by
      apply Nat.eq_of_testBit_eq; intro k
      have hf : Nat.testBit (m ^^^ (1 <<< i)) i = false := by
        rw [testBit_xor_one_shiftLeft, hm1]; simp
      rw [testBit_add_two_pow_of_false _ i k hf, testBit_xor_one_shiftLeft]
      by_cases hki : k = i
      · subst hki; simp [hm1]
      · simp [hki]
    have hset : (m ^^^ (1 <<< i)) + 2 ^ (i - 1) = m ^^^ (3 <<< (i - 1)) := by
      apply Nat.eq_of_testBit_eq; intro k
      have hf : Nat.testBit (m ^^^ (1 <<< i)) (i - 1) = false := by
        rw [testBit_xor_one_shiftLeft, hm0, show decide (i - 1 = i) = false by simp; omega]; rfl
      rw [testBit_add_two_pow_of_false _ (i - 1) k hf, testBit_xor_one_shiftLeft, testBit_xor_three_shiftLeft]
      have hsucc : i - 1 + 1 = i := by omega
      rw [hsucc]
      by_cases hk1 : k = i - 1
      · subst hk1; simp [hm0, show ¬(i - 1 = i) by omega]
      · by_cases hk2 : k = i
        · subst hk2; simp [hm1, hk1]
        · simp [hk1, hk2]
    have h2 : 2 ^ i = 2 ^ (i - 1) + 2 ^ (i - 1) := by
      have : i = (i - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      omega
    omega
  have : 0 < 2 ^ (i - 1) := Nat.two_pow_pos (i - 1)
  omega

private lemma mem_covPred9_iff (m p : Nat) :
    p ∈ covPred9 m ↔
      (∃ i < 9, Nat.testBit m i = true ∧ p = m ^^^ (1 <<< i)) ∨
      (∃ i < 9, i > 0 ∧ Nat.testBit m i = true ∧ Nat.testBit m (i - 1) = false ∧ p = m ^^^ (3 <<< (i - 1))) := by
  have hfold : ∀ (ls : List Nat) (acc : List Nat),
      p ∈ ls.foldl (fun acc i =>
        if Nat.testBit m i then
          let acc1 := (m ^^^ (1 <<< i)) :: acc
          if i > 0 && !(Nat.testBit m (i - 1)) then
            (m ^^^ (3 <<< (i - 1))) :: acc1
          else acc1
        else acc) acc ↔
      p ∈ acc ∨
      (∃ i ∈ ls, Nat.testBit m i = true ∧ p = m ^^^ (1 <<< i)) ∨
      (∃ i ∈ ls, i > 0 ∧ Nat.testBit m i = true ∧ Nat.testBit m (i - 1) = false ∧ p = m ^^^ (3 <<< (i - 1))) := by
    intro ls
    induction ls with
    | nil => intro acc; simp
    | cons x rest ih =>
      intro acc
      simp only [List.foldl_cons, ih, List.mem_cons]
      by_cases hmx : Nat.testBit m x = true
      · rw [if_pos hmx]
        by_cases hx2 : x > 0 ∧ Nat.testBit m (x - 1) = false
        · have hc : (x > 0 && !(Nat.testBit m (x - 1))) = true := by simp [hx2.1, hx2.2]
          rw [if_pos hc]
          simp only [List.mem_cons]
          constructor
          · rintro ((rfl | rfl | ha) | ⟨i, hi, h1, h2⟩ | ⟨i, hi, h1, h2, h3, h4⟩)
            · exact Or.inr (Or.inr ⟨x, Or.inl rfl, hx2.1, hmx, hx2.2, rfl⟩)
            · exact Or.inr (Or.inl ⟨x, Or.inl rfl, hmx, rfl⟩)
            · exact Or.inl ha
            · exact Or.inr (Or.inl ⟨i, Or.inr hi, h1, h2⟩)
            · exact Or.inr (Or.inr ⟨i, Or.inr hi, h1, h2, h3, h4⟩)
          · rintro (ha | ⟨i, rfl | hi, h1, h2⟩ | ⟨i, rfl | hi, h1, h2, h3, h4⟩)
            · exact Or.inl (Or.inr (Or.inr ha))
            · exact Or.inl (Or.inr (Or.inl h2))
            · exact Or.inr (Or.inl ⟨i, hi, h1, h2⟩)
            · exact Or.inl (Or.inl h4)
            · exact Or.inr (Or.inr ⟨i, hi, h1, h2, h3, h4⟩)
        · have hc : (x > 0 && !(Nat.testBit m (x - 1))) = false := by
            cases hb : Nat.testBit m (x - 1)
            · have : ¬(x > 0) := fun h => hx2 ⟨h, hb⟩
              simp [this]
            · simp
          rw [if_neg (by simp [hc])]
          simp only [List.mem_cons]
          constructor
          · rintro ((rfl | ha) | ⟨i, hi, h1, h2⟩ | ⟨i, hi, h1, h2, h3, h4⟩)
            · exact Or.inr (Or.inl ⟨x, Or.inl rfl, hmx, rfl⟩)
            · exact Or.inl ha
            · exact Or.inr (Or.inl ⟨i, Or.inr hi, h1, h2⟩)
            · exact Or.inr (Or.inr ⟨i, Or.inr hi, h1, h2, h3, h4⟩)
          · rintro (ha | ⟨i, rfl | hi, h1, h2⟩ | ⟨i, rfl | hi, h1, h2, h3, h4⟩)
            · exact Or.inl (Or.inr ha)
            · exact Or.inl (Or.inl h2)
            · exact Or.inr (Or.inl ⟨i, hi, h1, h2⟩)
            · exact (hx2 ⟨h1, h3⟩).elim
            · exact Or.inr (Or.inr ⟨i, hi, h1, h2, h3, h4⟩)
      · rw [if_neg hmx]
        constructor
        · rintro (ha | ⟨i, hi, h1, h2⟩ | ⟨i, hi, h1, h2, h3, h4⟩)
          · exact Or.inl ha
          · exact Or.inr (Or.inl ⟨i, Or.inr hi, h1, h2⟩)
          · exact Or.inr (Or.inr ⟨i, Or.inr hi, h1, h2, h3, h4⟩)
        · rintro (ha | ⟨i, rfl | hi, h1, h2⟩ | ⟨i, rfl | hi, h1, h2, h3, h4⟩)
          · exact Or.inl ha
          · exact (hmx h1).elim
          · exact Or.inr (Or.inl ⟨i, hi, h1, h2⟩)
          · exact (hmx h2).elim
          · exact Or.inr (Or.inr ⟨i, hi, h1, h2, h3, h4⟩)
  unfold covPred9
  rw [hfold (List.range 9) []]
  simp only [List.not_mem_nil, false_or, List.mem_range]

private lemma domLE_clear_bit (m i : Nat) (hi : i < 9) (hm : Nat.testBit m i = true) :
    domLE (m ^^^ (1 <<< i)) m = true := by
  rw [domLE_iff]; intro j
  unfold suffixCount
  apply card_le_card; intro k hk
  simp only [mem_filter, mem_univ, true_and, testBit_xor_one_shiftLeft] at hk ⊢
  refine ⟨hk.1, ?_⟩
  by_cases hki : k.val = i
  · subst hki; exact hm
  · simpa [hki] using hk.2

private lemma domLE_shift_down (m i : Nat) (hi : i < 9) (hi0 : i > 0)
    (hm1 : Nat.testBit m i = true) (hm0 : Nat.testBit m (i - 1) = false) :
    domLE (m ^^^ (3 <<< (i - 1))) m = true := by
  rw [domLE_iff]; intro j
  unfold suffixCount
  by_cases hj : j.val = i
  · -- At j = i, bit i is cleared in m', bit i-1 is < j, so strict subset!
    apply card_le_card; intro k hk
    simp only [mem_filter, mem_univ, true_and, testBit_xor_three_shiftLeft] at hk ⊢
    have hsucc : i - 1 + 1 = i := by omega
    rw [hsucc] at hk
    refine ⟨hk.1, ?_⟩
    have hne1 : k.val ≠ i - 1 := by omega
    by_cases hki : k.val = i
    · subst hki; exact hm1
    · simpa [hne1, hki] using hk.2
  · by_cases hlt : j.val < i
    · -- Both i and i-1 are ≥ j: bit i becomes 0 and bit i-1 becomes 1, same cardinality!
      have hbi : (⟨i, hi⟩ : Fin 9) ∈ Finset.univ.filter (fun k : Fin 9 => j.val ≤ k.val ∧ Nat.testBit m k.val = true) :=
        mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, hm1⟩
      have hbi1 : (⟨i - 1, by omega⟩ : Fin 9) ∈ Finset.univ.filter (fun k : Fin 9 => j.val ≤ k.val ∧ Nat.testBit (m ^^^ (3 <<< (i - 1))) k.val = true) :=
        mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, by
          dsimp only; rw [testBit_xor_three_shiftLeft, hm0]; simp⟩
      have hrest : (Finset.univ.filter (fun k : Fin 9 => j.val ≤ k.val ∧ Nat.testBit (m ^^^ (3 <<< (i - 1))) k.val = true)).erase ⟨i - 1, by omega⟩ =
          (Finset.univ.filter (fun k : Fin 9 => j.val ≤ k.val ∧ Nat.testBit m k.val = true)).erase ⟨i, hi⟩ := by
        ext k; simp only [mem_erase, mem_filter, mem_univ, true_and, testBit_xor_three_shiftLeft]
        have hsucc : i - 1 + 1 = i := by omega
        rw [hsucc]
        by_cases hk1 : k.val = i - 1
        · have h1 : k = ⟨i - 1, by omega⟩ := Fin.ext hk1
          have h2 : k ≠ ⟨i, hi⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
          simp [h1, h2, hk1, hm0]
        · by_cases hk2 : k.val = i
          · have h1 : k ≠ ⟨i - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
            have h2 : k = ⟨i, hi⟩ := Fin.ext hk2
            simp [h1, h2, hk1, hk2, hm1]
          · have h1 : k ≠ ⟨i - 1, by omega⟩ := fun h => hk1 (congrArg Fin.val h)
            have h2 : k ≠ ⟨i, hi⟩ := fun h => hk2 (congrArg Fin.val h)
            simp [h1, h2, hk1, hk2]
      have hc1 := card_erase_of_mem hbi1
      have hc2 := card_erase_of_mem hbi
      have hpos1 := card_pos.mpr ⟨_, hbi1⟩
      have hpos2 := card_pos.mpr ⟨_, hbi⟩
      rw [hrest] at hc1
      omega
    · -- j > i: bits ≥ j are identical!
      apply le_of_eq; congr 1; ext k
      simp only [mem_filter, mem_univ, true_and, testBit_xor_three_shiftLeft]
      have hsucc : i - 1 + 1 = i := by omega
      rw [hsucc]
      constructor
      · rintro ⟨hkj, htb⟩
        have hne : ¬(k.val = i - 1 ∨ k.val = i) := by omega
        simp [hne] at htb; exact ⟨hkj, htb⟩
      · rintro ⟨hkj, htb⟩
        have hne : ¬(k.val = i - 1 ∨ k.val = i) := by omega
        simp [hne, hkj, htb]

private lemma domLE_refl_local (a : Nat) : domLE a a = true := by
  rw [domLE_iff]; intro _; exact le_rfl

private lemma domLE_trans_local {a b c : Nat} (h1 : domLE a b = true) (h2 : domLE b c = true) :
    domLE a c = true := by
  rw [domLE_iff] at h1 h2 ⊢; intro j; exact le_trans (h1 j) (h2 j)

/-- Core theorem: `pre9Fast m` is the exact bitset of `{a < 512 | domLE a m}`. -/
theorem testBit_pre9Fast (m a : Fin 512) :
    Nat.testBit (pre9Fast m.val) a.val = domLE a.val m.val := by
  suffices h : ∀ (n : Nat) (hn : n < 512) (a : Fin 512),
      Nat.testBit (pre9Fast n) a.val = domLE a.val n from h m.val m.isLt a
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn a
    have hdp := List.all_eq_true.mp pre9DPCheck_ok n (List.mem_range.mpr hn)
    rw [beq_iff_eq] at hdp
    apply Bool.eq_iff_iff.mpr
    rw [hdp, Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft, testBit_foldl_or]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
    constructor
    · rintro (rfl | ⟨p, hp, hpa⟩)
      · exact domLE_refl_local a.val
      · rw [mem_covPred9_iff] at hp
        rcases hp with ⟨i, hi, hmi, rfl⟩ | ⟨i, hi, hi0, hmi, hmi0, rfl⟩
        · have hlt := lt_of_clear_bit hmi
          have hdom_ap : domLE a.val (n ^^^ (1 <<< i)) = true := by
            rw [← ih _ hlt (lt_trans hlt hn) a]; exact hpa
          exact domLE_trans_local hdom_ap (domLE_clear_bit n i hi hmi)
        · have hlt := lt_of_shift_down hi0 hmi hmi0
          have hdom_ap : domLE a.val (n ^^^ (3 <<< (i - 1))) = true := by
            rw [← ih _ hlt (lt_trans hlt hn) a]; exact hpa
          exact domLE_trans_local hdom_ap (domLE_shift_down n i hi hi0 hmi hmi0)
    · intro hdom
      by_cases hae : a.val = n
      · exact Or.inl hae
      · right
        have hdiff_ne : (Finset.univ.filter (fun k : Fin 9 => Nat.testBit a.val k.val ≠ Nat.testBit n k.val)).Nonempty := by
          by_contra hnot
          have hemp : Finset.univ.filter (fun k : Fin 9 => Nat.testBit a.val k.val ≠ Nat.testBit n k.val) = ∅ :=
            Finset.not_nonempty_iff_eq_empty.mp hnot
          apply hae; apply Nat.eq_of_testBit_eq; intro k
          by_cases hk : k < 9
          · by_contra hne
            have hmem : (⟨k, hk⟩ : Fin 9) ∈ Finset.univ.filter (fun x : Fin 9 => Nat.testBit a.val x.val ≠ Nat.testBit n x.val) :=
              mem_filter.mpr ⟨mem_univ _, hne⟩
            rw [hemp] at hmem; exact not_mem_empty _ hmem
          · have ha9 : a.val < 2 ^ 9 := a.isLt
            have hn9 : n < 2 ^ 9 := hn
            rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha9 (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 9 ≤ k))),
                Nat.testBit_lt_two_pow (lt_of_lt_of_le hn9 (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 9 ≤ k)))]
        set j := (Finset.univ.filter (fun k : Fin 9 => Nat.testBit a.val k.val ≠ Nat.testBit n k.val)).max' hdiff_ne
        have hj_diff : Nat.testBit a.val j.val ≠ Nat.testBit n j.val := (mem_filter.mp (max'_mem _ hdiff_ne)).2
        have habove : ∀ k : Fin 9, j < k → Nat.testBit a.val k.val = Nat.testBit n k.val := by
          intro k hjk
          by_contra hne
          have hle := le_max' (Finset.univ.filter (fun x : Fin 9 => Nat.testBit a.val x.val ≠ Nat.testBit n x.val))
            k (mem_filter.mpr ⟨mem_univ _, hne⟩)
          exact not_le_of_gt hjk hle
        -- At j, we must have testBit n j = true and testBit a j = false (from suffixCount a j ≤ suffixCount n j)!
        have hdom_j := (domLE_iff a.val n).mp hdom j
        have hjn : Nat.testBit n j.val = true ∧ Nat.testBit a.val j.val = false := by
          -- Above j, a and n agree, so suffixCount a (j+1) = suffixCount n (j+1)
          have hgt_eq : (Finset.univ.filter (fun k : Fin 9 => j.val + 1 ≤ k.val ∧ Nat.testBit a.val k.val = true)).card =
              (Finset.univ.filter (fun k : Fin 9 => j.val + 1 ≤ k.val ∧ Nat.testBit n k.val = true)).card := by
            congr 1; ext k; simp only [mem_filter, mem_univ, true_and]
            constructor <;> (rintro ⟨hk, htb⟩; refine ⟨hk, ?_⟩; have hjk : j < k := Fin.lt_def.mpr (by omega); first | rw [← habove k hjk]; exact htb | rw [habove k hjk]; exact htb)
          have hsplit : ∀ x, suffixCount x j.val = (if Nat.testBit x j.val then 1 else 0) +
              (Finset.univ.filter (fun k : Fin 9 => j.val + 1 ≤ k.val ∧ Nat.testBit x k.val = true)).card := by
            intro x; unfold suffixCount
            have hp : Finset.univ.filter (fun k : Fin 9 => j.val ≤ k.val ∧ Nat.testBit x k.val = true) =
                (if Nat.testBit x j.val then {j} else ∅) ∪
                Finset.univ.filter (fun k : Fin 9 => j.val + 1 ≤ k.val ∧ Nat.testBit x k.val = true) := by
              ext k; simp only [mem_filter, mem_univ, true_and, mem_union]
              split_ifs with hx
              · simp only [mem_singleton]; constructor
                · rintro ⟨hle, hk⟩; by_cases hkj : k = j; exact Or.inl hkj; exact Or.inr ⟨by have : k.val ≠ j.val := fun h => hkj (Fin.ext h); omega, hk⟩
                · rintro (rfl | ⟨hle, hk⟩); exact ⟨le_rfl, hx⟩; exact ⟨by omega, hk⟩
              · simp only [not_mem_empty, false_or]; constructor
                · rintro ⟨hle, hk⟩; have : k.val ≠ j.val := fun h => hx (h ▸ hk); exact ⟨by omega, hk⟩
                · rintro ⟨hle, hk⟩; exact ⟨by omega, hk⟩
            rw [hp, card_union_of_disjoint]
            · split_ifs <;> simp
            · split_ifs
              · rw [Finset.disjoint_singleton_left]; simp
              · exact disjoint_empty_left _
          rw [hsplit a.val, hsplit n, hgt_eq] at hdom_j
          cases ha_j : Nat.testBit a.val j.val <;> cases hn_j : Nat.testBit n j.val <;> simp_all
        -- Case split: is there any k < j with testBit a k = true ∧ testBit n k = false?
        set B := Finset.univ.filter (fun k : Fin 9 => k.val < j.val ∧ Nat.testBit a.val k.val = true ∧ Nat.testBit n k.val = false)
        by_cases hB : B.Nonempty
        · -- Let k_max = B.max' hB, and r = min {r : k_max < r ∧ testBit n r = true} (exists since j is in it)!
          set km := B.max' hB
          have hkm_mem := mem_filter.mp (max'_mem B hB)
          set R := Finset.univ.filter (fun r : Fin 9 => km.val < r.val ∧ Nat.testBit n r.val = true)
          have hRne : R.Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ _, hkm_mem.2.1, hjn.1⟩⟩
          set r := R.min' hRne
          have hr_mem := mem_filter.mp (min'_mem R hRne)
          have hr_tb : Nat.testBit n r.val = true := hr_mem.2.2
          have hr_le_j : r.val ≤ j.val := min'_le R j (mem_filter.mpr ⟨mem_univ _, hkm_mem.2.1, hjn.1⟩)
          have hr0 : r.val > 0 := by omega
          have hr_prev0 : Nat.testBit n (r.val - 1) = false := by
            by_cases hprev : r.val - 1 = km.val
            · rw [hprev]; exact hkm_mem.2.2.2
            · cases htb : Nat.testBit n (r.val - 1) with
              | false => rfl
              | true =>
                exfalso
                have hkm_lt_r : km.val < r.val := hr_mem.2.1
                have hmemR : (⟨r.val - 1, by have := r.isLt; omega⟩ : Fin 9) ∈ R :=
                  mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, htb⟩
                have hle := min'_le R _ hmemR
                change r.val ≤ r.val - 1 at hle; omega
          set p := n ^^^ (3 <<< (r.val - 1))
          have hp_mem : p ∈ covPred9 n :=
            (mem_covPred9_iff n p).mpr (Or.inr ⟨r.val, r.isLt, hr0, hr_mem.2.2, hr_prev0, rfl⟩)
          have hp_lt : p < n := lt_of_shift_down hr0 hr_mem.2.2 hr_prev0
          -- Prove domLE a p = true!
          have hdom_ap : domLE a.val p = true := by
            rw [domLE_iff]; intro t
            have hdom_t := (domLE_iff a.val n).mp hdom t
            -- For t ≠ r, suffixCount p t = suffixCount n t; for t = r, suffixCount p r = suffixCount n r - 1 ≥ suffixCount a r!
            by_cases htr : t.val = r.val
            · -- At t = r, for all k ≥ r: either k > j (a, n agree), or r ≤ k ≤ j (since k > km, not in B, so a_k ≤ n_k), and at j: a_j = 0 < 1 = n_j!
              have hstrict : suffixCount a.val r.val < suffixCount n r.val := by
                unfold suffixCount
                apply card_lt_card
                rw [Finset.ssubset_iff_of_subset]
                · refine ⟨j, mem_filter.mpr ⟨mem_univ _, hr_le_j, hjn.1⟩, ?_⟩
                  simp [hjn.2]
                · intro k hk
                  simp only [mem_filter, mem_univ, true_and] at hk ⊢
                  refine ⟨hk.1, ?_⟩
                  by_cases hkj : j < k
                  · rw [← habove k hkj]; exact hk.2
                  · by_cases hkeq : k = j
                    · subst hkeq; rw [hjn.2] at hk; exact (Bool.false_ne_true hk.2).elim
                    · have hklt : k.val < j.val := by have : k.val ≠ j.val := fun h => hkeq (Fin.ext h); have : ¬(j.val < k.val) := hkj; omega
                      cases hnf : Nat.testBit n k.val with
                      | true => rfl
                      | false =>
                        exfalso
                        have hkB : k ∈ B := mem_filter.mpr ⟨mem_univ _, hklt, hk.2, hnf⟩
                        have hle_km := le_max' B k hkB
                        change k.val ≤ km.val at hle_km; omega
              have hsc_p : suffixCount p r.val + 1 = suffixCount n r.val := by
                unfold suffixCount
                have hsp : Finset.univ.filter (fun k : Fin 9 => r.val ≤ k.val ∧ Nat.testBit n k.val = true) =
                    insert r (Finset.univ.filter (fun k : Fin 9 => r.val ≤ k.val ∧ Nat.testBit p k.val = true)) := by
                  ext k; simp only [mem_filter, mem_univ, true_and, mem_insert, p, testBit_xor_three_shiftLeft]
                  have hsucc : r.val - 1 + 1 = r.val := by omega
                  rw [hsucc]
                  by_cases hkr : k = r
                  · subst hkr; simp [hr_tb]
                  · have hne1 : k.val ≠ r.val := fun h => hkr (Fin.ext h)
                    by_cases hkle : r.val ≤ k.val
                    · have hne2 : k.val ≠ r.val - 1 := by omega
                      simp [hkr, hne1, hne2, hkle]
                    · simp [hkr, hkle]
                rw [hsp, card_insert_of_not_mem]
                simp only [mem_filter, mem_univ, true_and, p, testBit_xor_three_shiftLeft,
                  show r.val - 1 + 1 = r.val by omega, hr_tb]
                simp
              rw [htr]; omega
            · -- t ≠ r: suffixCount p t = suffixCount n t!
              have hsc_eq : suffixCount p t.val = suffixCount n t.val := by
                unfold suffixCount
                by_cases hlt : t.val < r.val
                · have hbi : r ∈ Finset.univ.filter (fun k : Fin 9 => t.val ≤ k.val ∧ Nat.testBit n k.val = true) :=
                    mem_filter.mpr ⟨mem_univ _, by omega, hr_mem.2.2⟩
                  have hbi1 : (⟨r.val - 1, by have := r.isLt; omega⟩ : Fin 9) ∈ Finset.univ.filter (fun k : Fin 9 => t.val ≤ k.val ∧ Nat.testBit p k.val = true) :=
                    mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, by
                      dsimp only; rw [testBit_xor_three_shiftLeft, hr_prev0]; simp⟩
                  have hrest : (Finset.univ.filter (fun k : Fin 9 => t.val ≤ k.val ∧ Nat.testBit p k.val = true)).erase ⟨r.val - 1, by have := r.isLt; omega⟩ =
                      (Finset.univ.filter (fun k : Fin 9 => t.val ≤ k.val ∧ Nat.testBit n k.val = true)).erase r := by
                    ext k; simp only [mem_erase, mem_filter, mem_univ, true_and, p, testBit_xor_three_shiftLeft]
                    have hsucc : r.val - 1 + 1 = r.val := by omega
                    rw [hsucc]
                    by_cases hk1 : k.val = r.val - 1
                    · have h1 : k = ⟨r.val - 1, by have := r.isLt; omega⟩ := Fin.ext hk1
                      have h2 : k ≠ r := fun h => by have := congrArg Fin.val h; omega
                      simp [h1, h2, hk1, hr_prev0]
                    · by_cases hk2 : k.val = r.val
                      · have h1 : k ≠ ⟨r.val - 1, by have := r.isLt; omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
                        have h2 : k = r := Fin.ext hk2
                        simp [h1, h2, hk1, hk2, hr_tb]
                      · have h1 : k ≠ ⟨r.val - 1, by have := r.isLt; omega⟩ := fun h => hk1 (congrArg Fin.val h)
                        have h2 : k ≠ r := fun h => hk2 (congrArg Fin.val h)
                        simp [h1, h2, hk1, hk2]
                  have hc1 := card_erase_of_mem hbi1
                  have hc2 := card_erase_of_mem hbi
                  have hpos1 := card_pos.mpr ⟨_, hbi1⟩
                  have hpos2 := card_pos.mpr ⟨_, hbi⟩
                  rw [hrest] at hc1; omega
                · congr 1; ext k; simp only [mem_filter, mem_univ, true_and, p, testBit_xor_three_shiftLeft]
                  have hsucc : r.val - 1 + 1 = r.val := by omega
                  rw [hsucc]
                  constructor
                  · rintro ⟨hkt, htb⟩; have hne : ¬(k.val = r.val - 1 ∨ k.val = r.val) := by omega
                    simp [hne] at htb; exact ⟨hkt, htb⟩
                  · rintro ⟨hkt, htb⟩; have hne : ¬(k.val = r.val - 1 ∨ k.val = r.val) := by omega
                    simp [hne, hkt, htb]
              rw [hsc_eq]; exact hdom_t
          exact ⟨p, hp_mem, by rw [ih p hp_lt (lt_trans hp_lt hn) a]; exact hdom_ap⟩
        · -- B is empty: for every k < 9, testBit a k = true → testBit n k = true, and testBit a j = false!
          set p := n ^^^ (1 <<< j.val)
          have hp_mem : p ∈ covPred9 n :=
            (mem_covPred9_iff n p).mpr (Or.inl ⟨j.val, j.isLt, hjn.1, rfl⟩)
          have hp_lt : p < n := lt_of_clear_bit hjn.1
          have hdom_ap : domLE a.val p = true := by
            rw [domLE_iff]; intro t
            unfold suffixCount
            apply card_le_card; intro k hk
            simp only [mem_filter, mem_univ, true_and, p, testBit_xor_one_shiftLeft] at hk ⊢
            refine ⟨hk.1, ?_⟩
            by_cases hkj : k = j
            · subst hkj; rw [hjn.2] at hk; exact (Bool.false_ne_true hk.2).elim
            · have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
              simp only [hne, decide_false, Bool.xor_false]
              by_cases hgt : j < k
              · rw [← habove k hgt]; exact hk.2
              · have hklt : k.val < j.val := by have : ¬(j.val < k.val) := hgt; omega
                cases hnf : Nat.testBit n k.val with
                | true => rfl
                | false => exact (hB ⟨k, mem_filter.mpr ⟨mem_univ _, hklt, hk.2, hnf⟩⟩).elim
          exact ⟨p, hp_mem, by rw [ih p hp_lt (lt_trans hp_lt hn) a]; exact hdom_ap⟩

/-- Bitwise complement reverses `domLE`: `domLE m b = domLE (511 - b) (511 - m)`. -/
lemma domLE_compl (m b : Fin 512) : domLE m.val b.val = domLE (511 - b.val) (511 - m.val) := by
  have htb : ∀ (x : Fin 512) (k : Fin 9), Nat.testBit (511 - x.val) k.val = !Nat.testBit x.val k.val :=
    fun x k => testBit_511_sub x.val x.isLt k.val k.isLt
  have hsc : ∀ (x : Fin 512) (j : Fin 9),
      suffixCount (511 - x.val) j.val + suffixCount x.val j.val = 9 - j.val := by
    intro x j
    unfold suffixCount
    have hdisj : Disjoint (Finset.univ.filter (fun k : Fin 9 => j.val ≤ k.val ∧ Nat.testBit (511 - x.val) k.val = true))
        (Finset.univ.filter (fun k : Fin 9 => j.val ≤ k.val ∧ Nat.testBit x.val k.val = true)) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      have hb1 := (mem_filter.mp h1).2.2
      have hb2 := (mem_filter.mp h2).2.2
      rw [htb x k, hb2] at hb1; simp at hb1
    rw [← card_union_of_disjoint hdisj]
    have hunion : Finset.univ.filter (fun k : Fin 9 => j.val ≤ k.val ∧ Nat.testBit (511 - x.val) k.val = true) ∪
        Finset.univ.filter (fun k : Fin 9 => j.val ≤ k.val ∧ Nat.testBit x.val k.val = true) =
        Finset.univ.filter (fun k : Fin 9 => j.val ≤ k.val) := by
      ext k; simp only [mem_union, mem_filter, mem_univ, true_and, htb x k]
      cases Nat.testBit x.val k.val <;> simp
    rw [hunion]
    have hbij : (Finset.univ.filter (fun k : Fin 9 => j.val ≤ k.val)).card = (Finset.range (9 - j.val)).card := by
      refine Finset.card_bij (fun k _ => k.val - j.val) ?_ ?_ ?_
      · intro k hk; dsimp only; rw [mem_range]; have := (mem_filter.mp hk).2; have := k.isLt; omega
      · intro k₁ hk₁ k₂ hk₂ heq; dsimp only at heq
        have h1 := (mem_filter.mp hk₁).2; have h2 := (mem_filter.mp hk₂).2; ext; omega
      · intro r hr; rw [mem_range] at hr
        exact ⟨⟨j.val + r, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩
    rw [hbij, card_range]
  apply Bool.eq_iff_iff.mpr
  rw [domLE_iff, domLE_iff]
  constructor
  · intro h j
    have h1 := h j; have h2 := hsc m j; have h3 := hsc b j; omega
  · intro h j
    have h1 := h j; have h2 := hsc m j; have h3 := hsc b j; omega

/-- Check that `suc9Fast` is the exact transpose of `pre9Fast` via `suc9DPCheck` + complementation. -/
private lemma covSucc9_compl (m : Fin 512) (q : Nat) :
    q ∈ covSucc9 m.val ↔ q < 512 ∧ (511 - q) ∈ covPred9 (511 - m.val) := by
  have htb_m : ∀ k < 9, Nat.testBit (511 - m.val) k = !Nat.testBit m.val k := fun k hk =>
    testBit_511_sub m.val m.isLt k hk
  have hfold : ∀ (ls : List Nat) (acc : List Nat),
      q ∈ ls.foldl (fun acc i =>
        if !(Nat.testBit m.val i) then
          let acc1 := (m.val ^^^ (1 <<< i)) :: acc
          if i > 0 && Nat.testBit m.val (i - 1) then
            (m.val ^^^ (3 <<< (i - 1))) :: acc1
          else acc1
        else acc) acc ↔
      q ∈ acc ∨
      (∃ i ∈ ls, Nat.testBit m.val i = false ∧ q = m.val ^^^ (1 <<< i)) ∨
      (∃ i ∈ ls, i > 0 ∧ Nat.testBit m.val i = false ∧ Nat.testBit m.val (i - 1) = true ∧ q = m.val ^^^ (3 <<< (i - 1))) := by
    intro ls
    induction ls with
    | nil => intro acc; simp
    | cons x rest ih =>
      intro acc
      simp only [List.foldl_cons, ih, List.mem_cons]
      cases hmx : Nat.testBit m.val x with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        by_cases hx2 : x > 0 ∧ Nat.testBit m.val (x - 1) = true
        · have hc : (x > 0 && Nat.testBit m.val (x - 1)) = true := by simp [hx2.1, hx2.2]
          rw [if_pos hc]
          simp only [List.mem_cons]
          constructor
          · rintro ((rfl | rfl | ha) | ⟨i, hi, h1, h2⟩ | ⟨i, hi, h1, h2, h3, h4⟩)
            · exact Or.inr (Or.inr ⟨x, Or.inl rfl, hx2.1, hmx, hx2.2, rfl⟩)
            · exact Or.inr (Or.inl ⟨x, Or.inl rfl, hmx, rfl⟩)
            · exact Or.inl ha
            · exact Or.inr (Or.inl ⟨i, Or.inr hi, h1, h2⟩)
            · exact Or.inr (Or.inr ⟨i, Or.inr hi, h1, h2, h3, h4⟩)
          · rintro (ha | ⟨i, rfl | hi, h1, h2⟩ | ⟨i, rfl | hi, h1, h2, h3, h4⟩)
            · exact Or.inl (Or.inr (Or.inr ha))
            · exact Or.inl (Or.inr (Or.inl h2))
            · exact Or.inr (Or.inl ⟨i, hi, h1, h2⟩)
            · exact Or.inl (Or.inl h4)
            · exact Or.inr (Or.inr ⟨i, hi, h1, h2, h3, h4⟩)
        · have hc : (x > 0 && Nat.testBit m.val (x - 1)) = false := by
            cases hb : Nat.testBit m.val (x - 1)
            · simp
            · have : ¬(x > 0) := fun h => hx2 ⟨h, hb⟩; simp [this]
          rw [if_neg (by simp [hc])]
          simp only [List.mem_cons]
          constructor
          · rintro ((rfl | ha) | ⟨i, hi, h1, h2⟩ | ⟨i, hi, h1, h2, h3, h4⟩)
            · exact Or.inr (Or.inl ⟨x, Or.inl rfl, hmx, rfl⟩)
            · exact Or.inl ha
            · exact Or.inr (Or.inl ⟨i, Or.inr hi, h1, h2⟩)
            · exact Or.inr (Or.inr ⟨i, Or.inr hi, h1, h2, h3, h4⟩)
          · rintro (ha | ⟨i, rfl | hi, h1, h2⟩ | ⟨i, rfl | hi, h1, h2, h3, h4⟩)
            · exact Or.inl (Or.inr ha)
            · exact Or.inl (Or.inl h2)
            · exact Or.inr (Or.inl ⟨i, hi, h1, h2⟩)
            · exact (hx2 ⟨h1, h3⟩).elim
            · exact Or.inr (Or.inr ⟨i, hi, h1, h2, h3, h4⟩)
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro (ha | ⟨i, hi, h1, h2⟩ | ⟨i, hi, h1, h2, h3, h4⟩)
          · exact Or.inl ha
          · exact Or.inr (Or.inl ⟨i, Or.inr hi, h1, h2⟩)
          · exact Or.inr (Or.inr ⟨i, Or.inr hi, h1, h2, h3, h4⟩)
        · rintro (ha | ⟨i, rfl | hi, h1, h2⟩ | ⟨i, rfl | hi, h1, h2, h3, h4⟩)
          · exact Or.inl ha
          · rw [hmx] at h1; exact (Bool.false_ne_true h1.symm).elim
          · exact Or.inr (Or.inl ⟨i, hi, h1, h2⟩)
          · rw [hmx] at h2; exact (Bool.false_ne_true h2.symm).elim
          · exact Or.inr (Or.inr ⟨i, hi, h1, h2, h3, h4⟩)
  unfold covSucc9
  rw [hfold (List.range 9) [], mem_covPred9_iff]
  simp only [List.not_mem_nil, false_or, List.mem_range]
  have hxor1 : ∀ i < 9, m.val ^^^ (1 <<< i) < 512 ∧ 511 - (m.val ^^^ (1 <<< i)) = (511 - m.val) ^^^ (1 <<< i) := by
    intro i hi
    have hlt : m.val ^^^ (1 <<< i) < 512 := by
      have : 1 <<< i < 2 ^ 9 := by
        rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) hi
      exact Nat.xor_lt_two_pow m.isLt this
    refine ⟨hlt, ?_⟩
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 9
    · have h1 := testBit_511_sub (m.val ^^^ (1 <<< i)) hlt k hk
      rw [h1, testBit_xor_one_shiftLeft, testBit_xor_one_shiftLeft, htb_m k hk]
      cases Nat.testBit m.val k <;> cases decide (k = i) <;> rfl
    · have h1 : 511 - (m.val ^^^ (1 <<< i)) < 2 ^ k := lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) (by omega : 9 ≤ k))
      have h2 : (511 - m.val) ^^^ (1 <<< i) < 2 ^ k := by
        have hlt2 : (511 - m.val) ^^^ (1 <<< i) < 2 ^ 9 :=
          Nat.xor_lt_two_pow (by omega) (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) hi)
        exact lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by omega) (by omega : 9 ≤ k))
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  have hxor3 : ∀ i < 9, i > 0 → m.val ^^^ (3 <<< (i - 1)) < 512 ∧ 511 - (m.val ^^^ (3 <<< (i - 1))) = (511 - m.val) ^^^ (3 <<< (i - 1)) := by
    intro i hi hi0
    have h3lt : 3 <<< (i - 1) < 2 ^ 9 := by
      rw [Nat.shiftLeft_eq]
      have h1 : 2 ^ (i - 1) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hlt : m.val ^^^ (3 <<< (i - 1)) < 512 := Nat.xor_lt_two_pow m.isLt h3lt
    refine ⟨hlt, ?_⟩
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 9
    · have h1 := testBit_511_sub (m.val ^^^ (3 <<< (i - 1))) hlt k hk
      rw [h1, testBit_xor_three_shiftLeft, testBit_xor_three_shiftLeft, htb_m k hk]
      cases Nat.testBit m.val k <;> cases decide (k = i - 1 ∨ k = i - 1 + 1) <;> rfl
    · have h1 : 511 - (m.val ^^^ (3 <<< (i - 1))) < 2 ^ k := lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) (by omega : 9 ≤ k))
      have h2 : (511 - m.val) ^^^ (3 <<< (i - 1)) < 2 ^ k :=
        lt_of_lt_of_le (Nat.xor_lt_two_pow (by omega) h3lt) (Nat.pow_le_pow_right (by omega) (by omega : 9 ≤ k))
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  constructor
  · rintro (⟨i, hi, hmf, rfl⟩ | ⟨i, hi, hi0, hmf, hmt, rfl⟩)
    · refine ⟨(hxor1 i hi).1, Or.inl ⟨i, hi, by rw [htb_m i hi, hmf]; rfl, (hxor1 i hi).2⟩⟩
    · refine ⟨(hxor3 i hi hi0).1, Or.inr ⟨i, hi, hi0, by rw [htb_m i hi, hmf]; rfl, by rw [htb_m (i - 1) (by omega), hmt]; rfl, (hxor3 i hi hi0).2⟩⟩
  · rintro ⟨hqlt, ⟨i, hi, hmt, hqeq⟩ | ⟨i, hi, hi0, hmt, hmf, hqeq⟩⟩
    · left
      have hmf : Nat.testBit m.val i = false := by rw [htb_m i hi] at hmt; cases h : Nat.testBit m.val i <;> simp_all
      refine ⟨i, hi, hmf, ?_⟩
      have h1 := (hxor1 i hi).2
      have h2 := (hxor1 i hi).1
      omega
    · right
      have hmf' : Nat.testBit m.val i = false := by rw [htb_m i hi] at hmt; cases h : Nat.testBit m.val i <;> simp_all
      have hmt' : Nat.testBit m.val (i - 1) = true := by rw [htb_m (i - 1) (by omega)] at hmf; cases h : Nat.testBit m.val (i - 1) <;> simp_all
      refine ⟨i, hi, hi0, hmf', hmt', ?_⟩
      have h1 := (hxor3 i hi hi0).2
      have h2 := (hxor3 i hi hi0).1
      omega

/-- Core theorem: `suc9Fast m` is the exact bitset of `{b < 512 | domLE m b}`. -/
theorem testBit_suc9Fast (m b : Fin 512) :
    Nat.testBit (suc9Fast m.val) b.val = domLE m.val b.val := by
  suffices h : ∀ (d : Nat) (m : Fin 512), 511 - m.val = d → ∀ b : Fin 512,
      Nat.testBit (suc9Fast m.val) b.val = Nat.testBit (pre9Fast (511 - m.val)) (511 - b.val) by
    rw [h (511 - m.val) m rfl b]
    have hpre := testBit_pre9Fast ⟨511 - m.val, by have := m.isLt; omega⟩ ⟨511 - b.val, by have := b.isLt; omega⟩
    simp only [Fin.val_mk] at hpre
    rw [hpre, ← domLE_compl m b]
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro m hd b
    have hdp_s := List.all_eq_true.mp suc9DPCheck_ok m.val (List.mem_range.mpr m.isLt)
    have hdp_p := List.all_eq_true.mp pre9DPCheck_ok (511 - m.val) (List.mem_range.mpr (by have := m.isLt; omega))
    rw [beq_iff_eq] at hdp_s hdp_p
    apply Bool.eq_iff_iff.mpr
    rw [hdp_s, hdp_p, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true,
        testBit_one_shiftLeft, testBit_one_shiftLeft, testBit_foldl_or, testBit_foldl_or]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
    constructor
    · rintro (hbm | ⟨q, hq, hqb⟩)
      · exact Or.inl (by have := m.isLt; have := b.isLt; omega)
      · right
        obtain ⟨hqlt, hqp⟩ := (covSucc9_compl m q).mp hq
        have hlt_d : 511 - q < d := by
          rw [← hd]
          rw [mem_covPred9_iff] at hqp
          rcases hqp with ⟨i, _, hmi, hqe⟩ | ⟨i, _, hi0, hmi, hmi0, hqe⟩
          · rw [hqe]; exact lt_of_clear_bit hmi
          · rw [hqe]; exact lt_of_shift_down hi0 hmi hmi0
        have heq := ih (511 - q) hlt_d ⟨q, hqlt⟩ rfl b
        exact ⟨511 - q, hqp, heq ▸ hqb⟩
    · rintro (hbm | ⟨p, hp, hpb⟩)
      · exact Or.inl (by have := m.isLt; have := b.isLt; omega)
      · right
        have hplt : p < 511 - m.val := by
          rw [mem_covPred9_iff] at hp
          rcases hp with ⟨i, _, hmi, rfl⟩ | ⟨i, _, hi0, hmi, hmi0, rfl⟩
          · exact lt_of_clear_bit hmi
          · exact lt_of_shift_down hi0 hmi hmi0
        have hqlt : 511 - p < 512 := by omega
        have hq_mem : 511 - p ∈ covSucc9 m.val :=
          (covSucc9_compl m (511 - p)).mpr ⟨hqlt, by rwa [show 511 - (511 - p) = p by omega]⟩
        have heq := ih p (hd ▸ hplt) ⟨511 - p, hqlt⟩ (by dsimp only; omega) b
        exact ⟨511 - p, hq_mem, by rw [heq, show 511 - (511 - p) = p by omega]; exact hpb⟩

end SubsetSums153
