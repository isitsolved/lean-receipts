import SubsetSumCore
import CutoffLemma
import HarperTables
import RootEnumTables

open Finset BigOperators

namespace SubsetSums153

/-! ### 8-cube suffix dominance ideals, neighborhood cardinality formula, and enumeration soundness -/

/-- Suffix popcount on 8 bits (`0..7`). -/
def suffixCount8 (m : Nat) (j : Nat) : Nat :=
  (Finset.univ.filter (fun k : Fin 8 => j ≤ k.val ∧ Nat.testBit m k.val)).card

/-- Suffix dominance on 8-bit masks. -/
def domLE8 (a b : Nat) : Bool :=
  (List.range 8).all (fun j => decide (suffixCount8 a j ≤ suffixCount8 b j))

lemma domLE8_iff (a b : Nat) :
    domLE8 a b = true ↔ ∀ j : Fin 8, suffixCount8 a j.val ≤ suffixCount8 b j.val := by
  unfold domLE8
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h j; exact h j.val j.isLt
  · intro h j hj; exact h ⟨j, hj⟩

lemma domLE8_refl (a : Nat) : domLE8 a a = true := by
  rw [domLE8_iff]; intro _; exact le_rfl

lemma domLE8_trans {a b c : Nat} (h1 : domLE8 a b = true) (h2 : domLE8 b c = true) :
    domLE8 a c = true := by
  rw [domLE8_iff] at h1 h2 ⊢
  intro j; exact le_trans (h1 j) (h2 j)

lemma domLE_of_domLE8_lo {a b : Nat} (ha : a < 256) (hb : b < 256) (h : domLE8 a b = true) :
    domLE a b = true := by
  rw [domLE8_iff] at h
  rw [domLE_iff]
  intro j
  by_cases hj8 : j.val = 8
  · have ha8 : Nat.testBit a 8 = false := Nat.testBit_lt_two_pow (by omega : a < 2 ^ 8)
    have hb8 : Nat.testBit b 8 = false := Nat.testBit_lt_two_pow (by omega : b < 2 ^ 8)
    have h0 : ∀ x, Nat.testBit x 8 = false → suffixCount x 8 = 0 := by
      intro x hx
      unfold suffixCount
      rw [card_eq_zero, filter_eq_empty_iff]
      intro k _ ⟨hk1, hk2⟩
      have hk8 : k.val = 8 := by have := k.isLt; omega
      rw [hk8, hx] at hk2; exact Bool.false_ne_true hk2
    rw [hj8, h0 a ha8, h0 b hb8]
  · have hjlt : j.val < 8 := by have := j.isLt; omega
    have heq : ∀ x < 256, suffixCount x j.val = suffixCount8 x j.val := by
      intro x hx
      unfold suffixCount suffixCount8
      refine Finset.card_bij (fun k hk => ⟨k.val, by
        have htb := (mem_filter.mp hk).2.2
        by_cases h8 : k.val < 8
        · exact h8
        · exfalso
          have hk8 : k.val = 8 := by have := k.isLt; omega
          have := Nat.testBit_lt_two_pow (by omega : x < 2 ^ 8)
          rw [hk8, this] at htb; exact Bool.false_ne_true htb⟩) ?_ ?_ ?_
      · intro k hk
        simp only [mem_filter, mem_univ, true_and] at hk ⊢; exact hk
      · intro k₁ _ k₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro k hk
        simp only [mem_filter, mem_univ, true_and] at hk
        exact ⟨k.castSucc, mem_filter.mpr ⟨mem_univ _, hk⟩, by ext; rfl⟩
    rw [heq a ha, heq b hb]
    exact h ⟨j.val, hjlt⟩

lemma domLE_of_domLE8_hi {a b : Nat} (ha : a < 256) (hb : b < 256) (h : domLE8 a b = true) :
    domLE (a + 256) (b + 256) = true := by
  rw [domLE8_iff] at h
  rw [domLE_iff]
  intro j
  have hbit8 : ∀ x < 256, ∀ k : Fin 9,
      Nat.testBit (x + 256) k.val = (decide (k.val = 8) || Nat.testBit x k.val) := by
    intro x hx k
    have hfalse : Nat.testBit x 8 = false := Nat.testBit_lt_two_pow (by omega : x < 2 ^ 8)
    simpa using testBit_add_two_pow_of_false x 8 k.val hfalse
  by_cases hj8 : j.val = 8
  · have h1 : ∀ x < 256, suffixCount (x + 256) 8 = 1 := by
      intro x hx
      unfold suffixCount
      have hf : Finset.univ.filter (fun k : Fin 9 => 8 ≤ k.val ∧ Nat.testBit (x + 256) k.val = true) = {8} := by
        ext k
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        rw [hbit8 x hx k]
        constructor
        · rintro ⟨hk8, _⟩; ext; have := k.isLt; omega
        · rintro rfl; have h8v : (8 : Fin 9).val = 8 := rfl; simp [h8v]
      rw [hf, card_singleton]
    rw [hj8, h1 a ha, h1 b hb]
  · have hjlt : j.val < 8 := by have := j.isLt; omega
    have hsplit : ∀ x < 256, suffixCount (x + 256) j.val = suffixCount8 x j.val + 1 := by
      intro x hx
      unfold suffixCount suffixCount8
      have hf : Finset.univ.filter (fun k : Fin 9 => j.val ≤ k.val ∧ Nat.testBit (x + 256) k.val = true) =
          insert 8 ((Finset.univ.filter (fun k : Fin 8 => j.val ≤ k.val ∧ Nat.testBit x k.val = true)).image Fin.castSucc) := by
        ext k
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image]
        rw [hbit8 x hx k]
        by_cases hk8 : k = 8
        · subst hk8; have h8v : (8 : Fin 9).val = 8 := rfl; simp [h8v, show j.val ≤ 8 by omega]
        · have hklt : k.val < 8 := by have := k.isLt; have : k.val ≠ 8 := fun h => hk8 (Fin.ext h); omega
          have hne : k.val ≠ 8 := by omega
          simp only [hk8, false_or, hne, decide_false, Bool.false_or]
          constructor
          · intro h; exact ⟨⟨k.val, hklt⟩, h, by ext; rfl⟩
          · rintro ⟨i, hi, rfl⟩; exact hi
      rw [hf, card_insert_of_not_mem, card_image_of_injective _ (Fin.castSucc_injective 8)]
      · simp only [mem_image, not_exists, not_and]
        intro i _ heq
        have := congrArg Fin.val heq; simp at this; omega
    rw [hsplit a ha, hsplit b hb]
    have hle := h ⟨j.val, hjlt⟩
    dsimp only at hle
    omega

/-- Cost of a nonempty 8-bit mask `m`: `7 - Nat.log2 m` (number of bits strictly above its MSB). -/
def cost8 (m : Nat) : Nat :=
  if m == 0 then 0 else 7 - Nat.log2 m

/-- Bitset of all masks in `1..255` with `cost8 m = j`. -/
def costBin (j : Nat) : Nat :=
  (List.range 256).foldl (fun acc m => if m > 0 && cost8 m == j then acc ||| (1 <<< m) else acc) 0

/-- Bitset of all 8-cube predecessors of `m` under `domLE8`. -/
def pre8Mask (m : Nat) : Nat :=
  (List.range 256).foldl (fun acc a => if domLE8 a m then acc ||| (1 <<< a) else acc) 0

/-- Bitset of all 8-cube successors of `m` under `domLE8`. -/
def suc8Mask (m : Nat) : Nat :=
  (List.range 256).foldl (fun acc b => if domLE8 m b then acc ||| (1 <<< b) else acc) 0

/-- Bitset of the closed neighborhood of an 8-cube bitset `I`. -/
def nbr8OfBitset (I : Nat) : Nat :=
  (List.range 256).foldl (fun acc m => if Nat.testBit I m then acc ||| nbrBitset 8 m else acc) 0

/-- Convert a `Finset (Fin 256)` to its 256-bit `Nat` bitset. -/
def finset256ToBits (S : Finset (Fin 256)) : Nat :=
  ∑ m ∈ S, 2 ^ m.val

lemma testBit_finset256ToBits (S : Finset (Fin 256)) :
    ∀ m : Fin 256, Nat.testBit (finset256ToBits S) m.val = decide (m ∈ S) := by
  unfold finset256ToBits
  induction S using Finset.induction_on with
  | empty => intro m; simp
  | @insert a s ha ih =>
    intro m
    rw [sum_insert ha, add_comm]
    have hfalse : Nat.testBit (∑ x ∈ s, 2 ^ x.val) a.val = false := by
      rw [ih a]; simp [ha]
    rw [testBit_add_two_pow_of_false _ a.val m.val hfalse, ih m]
    by_cases hma : m = a
    · subst hma; simp
    · have hne : m.val ≠ a.val := fun h => hma (Fin.ext h)
      simp [hma, hne]

lemma finset256ToBits_lt (S : Finset (Fin 256)) : finset256ToBits S < 2 ^ 256 := by
  unfold finset256ToBits
  have hsum_all : ∀ k : Nat, ∑ i : Fin k, 2 ^ i.val = 2 ^ k - 1 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      have h1 : ∑ i : Fin k, 2 ^ i.castSucc.val = 2 ^ k - 1 := ih
      rw [h1]
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      simp only [Fin.val_last]; omega
  have hle : ∑ m ∈ S, 2 ^ m.val ≤ ∑ m : Fin 256, 2 ^ m.val :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => Nat.zero_le _)
  have := hsum_all 256
  have : 1 ≤ 2 ^ 256 := Nat.one_le_two_pow
  omega

lemma popBits_finset256ToBits (S : Finset (Fin 256)) :
    popBits 32 (finset256ToBits S) = S.card := by
  rw [popBits_eq_card 8 32 (by norm_num) (finset256ToBits S) (finset256ToBits_lt S)]
  congr 1; ext m
  simp [testBit_finset256ToBits]

/-! ### Ideal neighborhood cardinality formula on Q_8 -/

set_option maxHeartbeats 800000 in
/-- For any nonempty 8-cube suffix-dominance ideal `A`, `|N_8(A)| = 9 + ∑_{m ∈ A \ {0}} cost8 m`. -/
theorem ideal_nbr8_card (A : Finset (Fin 256))
    (hne : A.Nonempty)
    (hideal : ∀ a b : Fin 256, domLE8 a.val b.val = true → b ∈ A → a ∈ A) :
    (closedNbr (A.image (maskToSet 8))).card = 9 + ∑ m ∈ A.erase 0, cost8 m.val := by
  -- 0 ∈ A since A is nonempty and 0 ≤_dom b for all b!
  have h0A : (0 : Fin 256) ∈ A := by
    obtain ⟨b, hb⟩ := hne
    apply hideal 0 b _ hb
    rw [domLE8_iff]; intro j
    have : suffixCount8 0 j.val = 0 := by
      unfold suffixCount8; rw [card_eq_zero, filter_eq_empty_iff]; intro k _; simp
    change suffixCount8 0 j.val ≤ suffixCount8 b.val j.val
    rw [this]; exact Nat.zero_le _
  set FA := A.image (maskToSet 8)
  have h0FA : (∅ : Finset (Fin 8)) ∈ FA := by
    have : maskToSet 8 0 = ∅ := by ext i; simp [maskToSet]
    exact this ▸ mem_image_of_mem _ h0A
  -- Partition `closedNbr FA` into `card ≤ 1` (size 9: ∅ + 8 singletons) and `card ≥ 2`.
  have hcard_le1 : ((closedNbr FA).filter (fun T => T.card ≤ 1)).card = 9 := by
    have heq : (closedNbr FA).filter (fun T => T.card ≤ 1) =
        insert ∅ ((Finset.univ : Finset (Fin 8)).image (fun i => {i})) := by
      ext T
      simp only [mem_filter, mem_closedNbr_iff, mem_insert, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨_, hle⟩
        by_cases h0 : T.card = 0
        · exact Or.inl (card_eq_zero.mp h0)
        · have h1 : T.card = 1 := by omega
          obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
          exact Or.inr ⟨i, rfl⟩
      · rintro (rfl | ⟨i, rfl⟩)
        · exact ⟨Or.inl h0FA, by simp⟩
        · refine ⟨Or.inr ⟨∅, h0FA, ?_⟩, by simp⟩
          have : symmDiff (∅ : Finset (Fin 8)) {i} = {i} := by ext x; simp [mem_symmDiff]
          rw [this, card_singleton]
    rw [heq, card_insert_of_not_mem, card_image_of_injective _ (fun i j h => by
      simpa using h)]
    · simp
    · simp only [mem_image, mem_univ, true_and, not_exists]
      intro i hi; exact Finset.singleton_ne_empty i hi
  -- Now characterize `T ∈ closedNbr FA` with `T.card ≥ 2`:
  -- `T ∈ closedNbr FA ↔ T.erase (T.max' hne) ∈ FA`!
  have hge2_iff : ∀ (T : Finset (Fin 8)) (hT2 : 2 ≤ T.card),
      T ∈ closedNbr FA ↔ T.erase (T.max' (card_pos.mp (by omega))) ∈ FA := by
    intro T hT2
    set hTne : T.Nonempty := card_pos.mp (by omega)
    set mx := T.max' hTne
    have hmx : mx ∈ T := Finset.max'_mem T hTne
    constructor
    · intro hTin
      rw [mem_closedNbr_iff] at hTin
      rcases hTin with hTFA | ⟨S, hSFA, hdist⟩
      · -- T ∈ FA, and T.erase mx ≤_dom T, so T.erase mx ∈ FA!
        obtain ⟨b, hbA, hb_eq⟩ := mem_image.mp hTFA
        obtain ⟨a, ha_eq⟩ := maskToSet_surjective 8 (T.erase mx)
        have hdom : domLE8 a.val b.val = true := by
          rw [domLE8_iff]; intro j
          unfold suffixCount8
          apply card_le_card
          intro k hk
          simp only [mem_filter, mem_univ, true_and] at hk ⊢
          refine ⟨hk.1, ?_⟩
          have hk_a : k ∈ maskToSet 8 a := by simp [maskToSet, hk.2]
          rw [ha_eq] at hk_a
          have hk_b : k ∈ maskToSet 8 b := hb_eq.symm ▸ (mem_erase.mp hk_a).2
          simpa [maskToSet] using hk_b
        exact ha_eq ▸ mem_image_of_mem _ (hideal a b hdom hbA)
      · -- S ∈ FA and |S ∆ T| = 1.
        obtain ⟨b, hbA, hb_eq⟩ := mem_image.mp hSFA
        obtain ⟨a, ha_eq⟩ := maskToSet_surjective 8 (T.erase mx)
        rw [Finset.card_eq_one] at hdist
        obtain ⟨j, hj⟩ := hdist
        have hjmem : j ∈ symmDiff S T := hj ▸ mem_singleton_self j
        rw [mem_symmDiff] at hjmem
        have hdom : domLE8 a.val b.val = true := by
          rw [domLE8_iff]; intro r
          unfold suffixCount8
          -- Rewrite both sides as cardinalities of subsets of `maskToSet 8 a = T.erase mx` and `maskToSet 8 b = S`!
          have hca : (Finset.univ.filter (fun k : Fin 8 => r.val ≤ k.val ∧ Nat.testBit a.val k.val = true)).card =
              ((T.erase mx).filter (fun k : Fin 8 => r.val ≤ k.val)).card := by
            congr 1; ext k; simp only [mem_filter, mem_univ, true_and]
            have hiff : k ∈ T.erase mx ↔ Nat.testBit a.val k.val = true := by
              rw [← ha_eq]; simp [maskToSet]
            exact ⟨fun h => ⟨hiff.mpr h.2, h.1⟩, fun h => ⟨h.2, hiff.mp h.1⟩⟩
          have hcb : (Finset.univ.filter (fun k : Fin 8 => r.val ≤ k.val ∧ Nat.testBit b.val k.val = true)).card =
              (S.filter (fun k : Fin 8 => r.val ≤ k.val)).card := by
            congr 1; ext k; simp only [mem_filter, mem_univ, true_and]
            have hiff : k ∈ S ↔ Nat.testBit b.val k.val = true := by
              rw [← hb_eq]; simp [maskToSet]
            exact ⟨fun h => ⟨hiff.mpr h.2, h.1⟩, fun h => ⟨h.2, hiff.mp h.1⟩⟩
          rw [hca, hcb]
          rcases hjmem with ⟨hjS, hjT⟩ | ⟨hjT, hjS⟩
          · -- S = insert j T, so T.erase mx ⊆ T ⊆ S!
            apply card_le_card; intro k hk
            simp only [mem_filter, mem_erase] at hk ⊢
            refine ⟨?_, hk.2⟩
            have hnot : k ∉ symmDiff S T := by
              intro h; rw [hj, mem_singleton] at h; exact hjT (h ▸ hk.1.2)
            rw [mem_symmDiff] at hnot
            by_cases hkS : k ∈ S
            · exact hkS
            · exact (hnot (Or.inr ⟨hk.1.2, hkS⟩)).elim
          · -- S = T.erase j!
            have hSeq : S = T.erase j := by
              ext x
              have hx : x ∈ symmDiff S T ↔ x = j := by rw [hj, mem_singleton]
              rw [mem_symmDiff] at hx; simp only [mem_erase]
              by_cases hxj : x = j
              · subst hxj; simp [hjS]
              · simp only [hxj, ne_eq, not_false_eq_true, true_and]
                constructor
                · intro hxS
                  by_contra hxT
                  exact hxj (hx.mp (Or.inl ⟨hxS, hxT⟩))
                · intro hxT
                  by_contra hxS
                  exact hxj (hx.mp (Or.inr ⟨hxT, hxS⟩))
            rw [hSeq]
            -- Compare `(T.erase mx).filter (r ≤ ·)` and `(T.erase j).filter (r ≤ ·)` where `j ≤ mx`!
            have hj_le_mx : j ≤ mx := Finset.le_max' T j hjT
            have h1 : ((T.erase mx).filter (fun k : Fin 8 => r.val ≤ k.val)).card +
                (if r.val ≤ mx.val then 1 else 0) = (T.filter (fun k : Fin 8 => r.val ≤ k.val)).card := by
              by_cases hrmx : r.val ≤ mx.val
              · rw [if_pos hrmx]
                have hsp : T.filter (fun k : Fin 8 => r.val ≤ k.val) =
                    insert mx ((T.erase mx).filter (fun k : Fin 8 => r.val ≤ k.val)) := by
                  ext k; simp only [mem_filter, mem_insert, mem_erase]
                  by_cases hkmx : k = mx
                  · subst hkmx; simp [hmx, hrmx]
                  · simp [hkmx]
                rw [hsp, card_insert_of_not_mem (by simp)]
              · rw [if_neg hrmx, add_zero]
                congr 1; ext k; simp only [mem_filter, mem_erase]
                constructor
                · rintro ⟨⟨_, hkT⟩, hkr⟩; exact ⟨hkT, hkr⟩
                · rintro ⟨hkT, hkr⟩
                  refine ⟨⟨fun h => hrmx (h ▸ hkr), hkT⟩, hkr⟩
            have h2 : ((T.erase j).filter (fun k : Fin 8 => r.val ≤ k.val)).card +
                (if r.val ≤ j.val then 1 else 0) = (T.filter (fun k : Fin 8 => r.val ≤ k.val)).card := by
              by_cases hrj : r.val ≤ j.val
              · rw [if_pos hrj]
                have hsp : T.filter (fun k : Fin 8 => r.val ≤ k.val) =
                    insert j ((T.erase j).filter (fun k : Fin 8 => r.val ≤ k.val)) := by
                  ext k; simp only [mem_filter, mem_insert, mem_erase]
                  by_cases hkj : k = j
                  · subst hkj; simp [hjT, hrj]
                  · simp [hkj]
                rw [hsp, card_insert_of_not_mem (by simp)]
              · rw [if_neg hrj, add_zero]
                congr 1; ext k; simp only [mem_filter, mem_erase]
                constructor
                · rintro ⟨⟨_, hkT⟩, hkr⟩; exact ⟨hkT, hkr⟩
                · rintro ⟨hkT, hkr⟩
                  refine ⟨⟨fun h => hrj (h ▸ hkr), hkT⟩, hkr⟩
            have hjmx : j.val ≤ mx.val := hj_le_mx
            split_ifs at h1 h2 <;> omega
        exact ha_eq ▸ mem_image_of_mem _ (hideal a b hdom hbA)
    · intro hpred
      rw [mem_closedNbr_iff]
      exact Or.inr ⟨T.erase mx, hpred, symmDiff_erase_card hmx⟩
  -- Now count `((closedNbr FA).filter (fun T => ¬ T.card ≤ 1)).card` by fibering over `m ∈ A.erase 0`!
  have hpart := Finset.filter_card_add_filter_neg_card_eq_card (s := closedNbr FA) (p := fun T => T.card ≤ 1)
  rw [hcard_le1] at hpart
  have hge2_card : ((closedNbr FA).filter (fun T => ¬ T.card ≤ 1)).card =
      ∑ m ∈ A.erase 0, cost8 m.val := by
    -- Bijection between `{(m, b) | m ∈ A.erase 0, b : Fin 8, Nat.log2 m.val < b.val}` and `(closedNbr FA).filter (2 ≤ card)`!
    have hlog2 : ∀ (m : Fin 256) (hm : m ≠ 0),
        (maskToSet 8 m).Nonempty ∧
        ((maskToSet 8 m).max' (by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          apply hm; apply maskToSet_injective 8; rw [hemp]; ext i; simp [maskToSet])).val = Nat.log2 m.val := by
      intro m hm
      have hmpos : m.val ≠ 0 := fun h => hm (Fin.ext h)
      have hne_m : (maskToSet 8 m).Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hm; apply maskToSet_injective 8; rw [hemp]; ext i; simp [maskToSet]
      refine ⟨hne_m, ?_⟩
      -- Show `Nat.log2 m.val` is the largest set bit of `m.val`!
      have hlog_lt : Nat.log2 m.val < 8 := by
        have hlt256 : m.val < 2 ^ 8 := m.isLt
        exact Nat.log2_lt hmpos |>.mpr hlt256
      have hlog_bit : Nat.testBit m.val (Nat.log2 m.val) = true := by
        have h1 : 2 ^ Nat.log2 m.val ≤ m.val := Nat.log2_self_le hmpos
        have h2 : m.val < 2 ^ (Nat.log2 m.val + 1) := Nat.lt_log2_self
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
        have hq1 : 1 ≤ m.val / 2 ^ Nat.log2 m.val := Nat.div_pos h1 (Nat.two_pow_pos _)
        have hq2 : m.val / 2 ^ Nat.log2 m.val < 2 :=
          (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by rw [pow_succ'] at h2; linarith)
        have hq : m.val / 2 ^ Nat.log2 m.val = 1 := by omega
        simp [hq]
      have hlog_mem : (⟨Nat.log2 m.val, hlog_lt⟩ : Fin 8) ∈ maskToSet 8 m := by
        simp [maskToSet, hlog_bit]
      apply le_antisymm
      · have hmax_mem := Finset.max'_mem (maskToSet 8 m) hne_m
        have hmax_tb : Nat.testBit m.val ((maskToSet 8 m).max' hne_m).val = true := by
          simpa [maskToSet] using hmax_mem
        by_contra hgt; push_neg at hgt
        have hlt : m.val < 2 ^ ((maskToSet 8 m).max' hne_m).val :=
          lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hgt)
        rw [Nat.testBit_lt_two_pow hlt] at hmax_tb
        exact Bool.false_ne_true hmax_tb
      · exact Finset.le_max' (maskToSet 8 m) ⟨Nat.log2 m.val, hlog_lt⟩ hlog_mem
    -- Now express the RHS as the cardinality of a sigma finset!
    have hrhs : ∑ m ∈ A.erase 0, cost8 m.val =
        ((A.erase 0).sigma (fun m => Finset.univ.filter (fun b : Fin 8 => Nat.log2 m.val < b.val))).card := by
      rw [Finset.card_sigma]
      apply Finset.sum_congr rfl
      intro m hm
      have hm0 : m.val ≠ 0 := fun h => (mem_erase.mp hm).1 (Fin.ext h)
      have hlog_lt : Nat.log2 m.val < 8 := (Nat.log2_lt hm0).mpr m.isLt
      unfold cost8
      simp only [beq_iff_eq, hm0, ↓reduceIte]
      have hbij : (Finset.univ.filter (fun b : Fin 8 => Nat.log2 m.val < b.val)).card =
          (Finset.range (7 - Nat.log2 m.val)).card := by
        refine Finset.card_bij (fun b _ => b.val - Nat.log2 m.val - 1) ?_ ?_ ?_
        · intro b hb; dsimp only; rw [mem_range]; have := (mem_filter.mp hb).2; have := b.isLt; omega
        · intro b₁ hb₁ b₂ hb₂ heq
          dsimp only at heq
          have h1 := (mem_filter.mp hb₁).2; have h2 := (mem_filter.mp hb₂).2
          ext; omega
        · intro j hj
          rw [mem_range] at hj
          refine ⟨⟨Nat.log2 m.val + 1 + j, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩
      rw [hbij, card_range]
    rw [hrhs]
    symm
    refine Finset.card_bij (fun p _ => insert p.2 (maskToSet 8 p.1)) ?_ ?_ ?_
    · intro ⟨m, b⟩ hp
      simp only [mem_sigma, mem_erase, mem_filter, mem_univ, true_and] at hp
      rcases hp with ⟨⟨hm0, hmA⟩, hlog_lt⟩
      obtain ⟨hne_m, hmax_m⟩ := hlog2 m hm0
      have hb_gt : ∀ x ∈ maskToSet 8 m, x < b := by
        intro x hx
        have hle : x ≤ (maskToSet 8 m).max' hne_m := Finset.le_max' _ x hx
        have : x.val ≤ Nat.log2 m.val := hmax_m ▸ hle
        exact Fin.lt_def.mpr (by omega)
      have hb_not : b ∉ maskToSet 8 m := fun h => lt_irrefl b (hb_gt b h)
      have hcard2 : 2 ≤ (insert b (maskToSet 8 m)).card := by
        rw [card_insert_of_not_mem hb_not]
        have := card_pos.mpr hne_m; omega
      have hmax_ins : (insert b (maskToSet 8 m)).max' (card_pos.mp (by omega)) = b := by
        apply le_antisymm
        · rw [Finset.max'_le_iff]
          intro x hx
          rcases mem_insert.mp hx with rfl | hx'
          · exact le_rfl
          · exact le_of_lt (hb_gt x hx')
        · exact Finset.le_max' _ b (mem_insert_self b _)
      simp only [mem_filter, not_le]
      refine ⟨(hge2_iff _ hcard2).mpr ?_, by omega⟩
      rw [hmax_ins, erase_insert hb_not]
      exact mem_image_of_mem _ hmA
    · intro ⟨m₁, b₁⟩ hp₁ ⟨m₂, b₂⟩ hp₂ heq
      simp only [mem_sigma, mem_erase, mem_filter, mem_univ, true_and] at hp₁ hp₂
      obtain ⟨hne1, hmax1⟩ := hlog2 m₁ hp₁.1.1
      obtain ⟨hne2, hmax2⟩ := hlog2 m₂ hp₂.1.1
      have hb1_gt : ∀ x ∈ maskToSet 8 m₁, x < b₁ := fun x hx =>
        Fin.lt_def.mpr (by have := Finset.le_max' _ x hx; have : x.val ≤ Nat.log2 m₁.val := hmax1 ▸ this; omega)
      have hb2_gt : ∀ x ∈ maskToSet 8 m₂, x < b₂ := fun x hx =>
        Fin.lt_def.mpr (by have := Finset.le_max' _ x hx; have : x.val ≤ Nat.log2 m₂.val := hmax2 ▸ this; omega)
      have hb_eq : b₁ = b₂ := by
        have h1 : (insert b₁ (maskToSet 8 m₁)).max' (insert_nonempty _ _) = b₁ := by
          apply le_antisymm
          · rw [Finset.max'_le_iff]; intro x hx; rcases mem_insert.mp hx with rfl | hx'; exact le_rfl; exact le_of_lt (hb1_gt x hx')
          · exact Finset.le_max' _ b₁ (mem_insert_self _ _)
        have h2 : (insert b₂ (maskToSet 8 m₂)).max' (insert_nonempty _ _) = b₂ := by
          apply le_antisymm
          · rw [Finset.max'_le_iff]; intro x hx; rcases mem_insert.mp hx with rfl | hx'; exact le_rfl; exact le_of_lt (hb2_gt x hx')
          · exact Finset.le_max' _ b₂ (mem_insert_self _ _)
        rw [← h1, ← h2]; congr 1
      subst hb_eq
      have hm_eq : m₁ = m₂ := by
        apply maskToSet_injective 8
        have h1 := erase_insert (fun h => lt_irrefl b₁ (hb1_gt b₁ h))
        have h2 := erase_insert (fun h => lt_irrefl b₁ (hb2_gt b₁ h))
        dsimp only at heq
        rw [← h1, ← h2, heq]
      subst hm_eq; rfl
    · intro T hT
      simp only [mem_filter, not_le] at hT
      have hT2 : 2 ≤ T.card := by omega
      have hTne : T.Nonempty := card_pos.mp (by omega)
      set b := T.max' hTne
      have hbT : b ∈ T := Finset.max'_mem T hTne
      have hpred : T.erase b ∈ FA := (hge2_iff T hT2).mp hT.1
      obtain ⟨m, hmA, hm_eq⟩ := mem_image.mp hpred
      have hm_ne0 : m ≠ 0 := by
        intro h0; subst h0
        have h0set : maskToSet 8 0 = ∅ := by ext i; simp [maskToSet]
        rw [h0set] at hm_eq
        have hcard1 : (T.erase b).card = 0 := by rw [← hm_eq]; simp
        rw [card_erase_of_mem hbT] at hcard1; omega
      obtain ⟨hne_m, hmax_m⟩ := hlog2 m hm_ne0
      have hlog_lt : Nat.log2 m.val < b.val := by
        have hmem_er : (maskToSet 8 m).max' hne_m ∈ T.erase b := hm_eq ▸ Finset.max'_mem _ hne_m
        have hne_b : (maskToSet 8 m).max' hne_m ≠ b := (mem_erase.mp hmem_er).1
        have hle_b : (maskToSet 8 m).max' hne_m ≤ b := Finset.le_max' T _ (mem_erase.mp hmem_er).2
        have hlt_b : (maskToSet 8 m).max' hne_m < b := lt_of_le_of_ne hle_b hne_b
        exact hmax_m ▸ hlt_b
      refine ⟨⟨m, b⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_erase, mem_filter, mem_univ, true_and]
        exact ⟨⟨hm_ne0, hmA⟩, hlog_lt⟩
      · dsimp only; rw [hm_eq, insert_erase hbT]
  omega

/-! ### Ideal enumeration proof tree and soundness -/

/-! ### Pure-Nat table equivalence for fast kernel verification -/

/-- Pure-`Nat` unrolled suffix dominance on 8-bit masks (short-circuiting from MSB). -/
def domLE8Fast (a b : Nat) : Bool :=
  let a7 := (a >>> 7) &&& 1; let b7 := (b >>> 7) &&& 1
  if a7 ≤ b7 then
    let a6 := a7 + ((a >>> 6) &&& 1); let b6 := b7 + ((b >>> 6) &&& 1)
    if a6 ≤ b6 then
      let a5 := a6 + ((a >>> 5) &&& 1); let b5 := b6 + ((b >>> 5) &&& 1)
      if a5 ≤ b5 then
        let a4 := a5 + ((a >>> 4) &&& 1); let b4 := b5 + ((b >>> 4) &&& 1)
        if a4 ≤ b4 then
          let a3 := a4 + ((a >>> 3) &&& 1); let b3 := b4 + ((b >>> 3) &&& 1)
          if a3 ≤ b3 then
            let a2 := a3 + ((a >>> 2) &&& 1); let b2 := b3 + ((b >>> 2) &&& 1)
            if a2 ≤ b2 then
              let a1 := a2 + ((a >>> 1) &&& 1); let b1 := b2 + ((b >>> 1) &&& 1)
              if a1 ≤ b1 then
                let a0 := a1 + (a &&& 1); let b0 := b1 + (b &&& 1)
                decide (a0 ≤ b0)
              else false
            else false
          else false
        else false
      else false
    else false
  else false

private lemma bitVal_eq (m k : Nat) : ((m >>> k) &&& 1) = if Nat.testBit m k then 1 else 0 := by
  rw [Nat.testBit, Nat.and_one_is_mod]
  have hmod : m >>> k % 2 < 2 := Nat.mod_lt _ (by omega)
  by_cases h : m >>> k % 2 = 1
  · simp [h]
  · have h0 : m >>> k % 2 = 0 := by omega
    simp [h0]

private lemma suffixCount8_step (m j : Nat) (hj : j < 8) :
    suffixCount8 m j = (if Nat.testBit m j then 1 else 0) + suffixCount8 m (j + 1) := by
  unfold suffixCount8
  have hpart : Finset.univ.filter (fun k : Fin 8 => j ≤ k.val ∧ Nat.testBit m k.val = true) =
      (if Nat.testBit m j then {⟨j, hj⟩} else ∅) ∪
      Finset.univ.filter (fun k : Fin 8 => j + 1 ≤ k.val ∧ Nat.testBit m k.val = true) := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_union]
    split_ifs with htb
    · simp only [mem_singleton]
      constructor
      · rintro ⟨hle, hk⟩
        by_cases hkj : k.val = j
        · exact Or.inl (Fin.ext hkj)
        · exact Or.inr ⟨by omega, hk⟩
      · rintro (rfl | ⟨hle, hk⟩)
        · exact ⟨le_rfl, htb⟩
        · exact ⟨by omega, hk⟩
    · simp only [not_mem_empty, false_or]
      constructor
      · rintro ⟨hle, hk⟩
        have hne : k.val ≠ j := fun h => htb (h ▸ hk)
        exact ⟨by omega, hk⟩
      · rintro ⟨hle, hk⟩; exact ⟨by omega, hk⟩
  rw [hpart, card_union_of_disjoint]
  · split_ifs <;> simp
  · split_ifs
    · rw [Finset.disjoint_singleton_left]; simp
    · exact disjoint_empty_left _

private lemma suffixCount8_eight (m : Nat) : suffixCount8 m 8 = 0 := by
  unfold suffixCount8; rw [card_eq_zero, filter_eq_empty_iff]
  intro k _; have := k.isLt; omega

private lemma ite_chain_eq_true (p7 p6 p5 p4 p3 p2 p1 p0 : Prop)
    [Decidable p7] [Decidable p6] [Decidable p5] [Decidable p4]
    [Decidable p3] [Decidable p2] [Decidable p1] [Decidable p0] :
    (if p7 then if p6 then if p5 then if p4 then if p3 then if p2 then if p1 then decide p0
     else false else false else false else false else false else false else false) = true ↔
    p7 ∧ p6 ∧ p5 ∧ p4 ∧ p3 ∧ p2 ∧ p1 ∧ p0 := by
  by_cases h7 : p7
  · simp only [h7, ↓reduceIte, true_and]
    by_cases h6 : p6
    · simp only [h6, ↓reduceIte, true_and]
      by_cases h5 : p5
      · simp only [h5, ↓reduceIte, true_and]
        by_cases h4 : p4
        · simp only [h4, ↓reduceIte, true_and]
          by_cases h3 : p3
          · simp only [h3, ↓reduceIte, true_and]
            by_cases h2 : p2
            · simp only [h2, ↓reduceIte, true_and]
              by_cases h1 : p1
              · simp [h1]
              · simp [h1]
            · simp [h2]
          · simp [h3]
        · simp [h4]
      · simp [h5]
    · simp [h6]
  · simp [h7]

lemma domLE8Fast_eq (a b : Nat) : domLE8Fast a b = domLE8 a b := by
  have hsc : ∀ x,
      suffixCount8 x 7 = ((x >>> 7) &&& 1) ∧
      suffixCount8 x 6 = ((x >>> 7) &&& 1) + ((x >>> 6) &&& 1) ∧
      suffixCount8 x 5 = ((x >>> 7) &&& 1) + ((x >>> 6) &&& 1) + ((x >>> 5) &&& 1) ∧
      suffixCount8 x 4 = ((x >>> 7) &&& 1) + ((x >>> 6) &&& 1) + ((x >>> 5) &&& 1) + ((x >>> 4) &&& 1) ∧
      suffixCount8 x 3 = ((x >>> 7) &&& 1) + ((x >>> 6) &&& 1) + ((x >>> 5) &&& 1) + ((x >>> 4) &&& 1) + ((x >>> 3) &&& 1) ∧
      suffixCount8 x 2 = ((x >>> 7) &&& 1) + ((x >>> 6) &&& 1) + ((x >>> 5) &&& 1) + ((x >>> 4) &&& 1) + ((x >>> 3) &&& 1) + ((x >>> 2) &&& 1) ∧
      suffixCount8 x 1 = ((x >>> 7) &&& 1) + ((x >>> 6) &&& 1) + ((x >>> 5) &&& 1) + ((x >>> 4) &&& 1) + ((x >>> 3) &&& 1) + ((x >>> 2) &&& 1) + ((x >>> 1) &&& 1) ∧
      suffixCount8 x 0 = ((x >>> 7) &&& 1) + ((x >>> 6) &&& 1) + ((x >>> 5) &&& 1) + ((x >>> 4) &&& 1) + ((x >>> 3) &&& 1) + ((x >>> 2) &&& 1) + ((x >>> 1) &&& 1) + (x &&& 1) := by
    intro x
    have s7 := suffixCount8_step x 7 (by omega); rw [suffixCount8_eight, add_zero, ← bitVal_eq] at s7
    have s6 := suffixCount8_step x 6 (by omega); rw [s7, ← bitVal_eq] at s6
    have s5 := suffixCount8_step x 5 (by omega); rw [s6, ← bitVal_eq] at s5
    have s4 := suffixCount8_step x 4 (by omega); rw [s5, ← bitVal_eq] at s4
    have s3 := suffixCount8_step x 3 (by omega); rw [s4, ← bitVal_eq] at s3
    have s2 := suffixCount8_step x 2 (by omega); rw [s3, ← bitVal_eq] at s2
    have s1 := suffixCount8_step x 1 (by omega); rw [s2, ← bitVal_eq] at s1
    have s0 := suffixCount8_step x 0 (by omega); rw [s1, ← bitVal_eq, Nat.shiftRight_zero] at s0
    refine ⟨s7, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨ha7, ha6, ha5, ha4, ha3, ha2, ha1, ha0⟩ := hsc a
  obtain ⟨hb7, hb6, hb5, hb4, hb3, hb2, hb1, hb0⟩ := hsc b
  apply Bool.eq_iff_iff.mpr
  rw [domLE8_iff]
  unfold domLE8Fast
  dsimp only
  rw [← ha0, ← ha1, ← ha2, ← ha3, ← ha4, ← ha5, ← ha6, ← ha7,
      ← hb0, ← hb1, ← hb2, ← hb3, ← hb4, ← hb5, ← hb6, ← hb7, ite_chain_eq_true]
  constructor
  · rintro ⟨h7, h6, h5, h4, h3, h2, h1, h0⟩ ⟨j, hj⟩
    dsimp only
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro h
    exact ⟨h ⟨7, by omega⟩, h ⟨6, by omega⟩, h ⟨5, by omega⟩, h ⟨4, by omega⟩,
           h ⟨3, by omega⟩, h ⟨2, by omega⟩, h ⟨1, by omega⟩, h ⟨0, by omega⟩⟩

def pre8MaskFast (m : Nat) : Nat :=
  (List.range 256).foldl (fun acc a => if domLE8Fast a m then acc ||| (1 <<< a) else acc) 0

def suc8MaskFast (m : Nat) : Nat :=
  (List.range 256).foldl (fun acc b => if domLE8Fast m b then acc ||| (1 <<< b) else acc) 0

lemma pre8MaskFast_eq (m : Nat) : pre8MaskFast m = pre8Mask m := by
  unfold pre8MaskFast pre8Mask
  have h : ∀ (ls : List Nat) (acc : Nat),
      ls.foldl (fun acc a => if domLE8Fast a m then acc ||| (1 <<< a) else acc) acc =
      ls.foldl (fun acc a => if domLE8 a m then acc ||| (1 <<< a) else acc) acc := by
    intro ls
    induction ls with
    | nil => intro _; rfl
    | cons x rest ih =>
      intro acc
      simp only [List.foldl_cons, domLE8Fast_eq]
  exact h (List.range 256) 0

lemma suc8MaskFast_eq (m : Nat) : suc8MaskFast m = suc8Mask m := by
  unfold suc8MaskFast suc8Mask
  have h : ∀ (ls : List Nat) (acc : Nat),
      ls.foldl (fun acc b => if domLE8Fast m b then acc ||| (1 <<< b) else acc) acc =
      ls.foldl (fun acc b => if domLE8 m b then acc ||| (1 <<< b) else acc) acc := by
    intro ls
    induction ls with
    | nil => intro _; rfl
    | cons x rest ih =>
      intro acc
      simp only [List.foldl_cons, domLE8Fast_eq]
  exact h (List.range 256) 0

/-- Pure-`Nat` cost without `Nat.log2` (for instant `decide +kernel`). -/
def cost8Fast (m : Nat) : Nat :=
  if m ≥ 128 then 0 else if m ≥ 64 then 1 else if m ≥ 32 then 2 else if m ≥ 16 then 3
  else if m ≥ 8 then 4 else if m ≥ 4 then 5 else if m ≥ 2 then 6 else if m ≥ 1 then 7 else 0

lemma cost8Fast_eq (m : Nat) (hm : m < 256) : cost8Fast m = cost8 m := by
  unfold cost8Fast cost8
  by_cases h0 : m = 0
  · subst h0; rfl
  · simp only [beq_iff_eq, h0, ↓reduceIte]
    have hlog_eq : ∀ k : Nat, 2 ^ k ≤ m → m < 2 ^ (k + 1) → Nat.log2 m = k := by
      intro k h1 h2
      have ha : k ≤ Nat.log2 m := (Nat.le_log2 h0).mpr h1
      have hb : Nat.log2 m < k + 1 := (Nat.log2_lt h0).mpr h2
      omega
    split_ifs
    · rw [hlog_eq 7 (by omega) (by omega)]
    · rw [hlog_eq 6 (by omega) (by omega)]
    · rw [hlog_eq 5 (by omega) (by omega)]
    · rw [hlog_eq 4 (by omega) (by omega)]
    · rw [hlog_eq 3 (by omega) (by omega)]
    · rw [hlog_eq 2 (by omega) (by omega)]
    · rw [hlog_eq 1 (by omega) (by omega)]
    · rw [hlog_eq 0 (by omega) (by omega)]
    · omega

def costBinFast (j : Nat) : Nat :=
  (List.range 256).foldl (fun acc m => if m > 0 && cost8Fast m == j then acc ||| (1 <<< m) else acc) 0

lemma costBinFast_eq (j : Nat) : costBinFast j = costBin j := by
  unfold costBinFast costBin
  have h : ∀ (ls : List Nat) (acc : Nat), (∀ m ∈ ls, m < 256) →
      ls.foldl (fun acc m => if m > 0 && cost8Fast m == j then acc ||| (1 <<< m) else acc) acc =
      ls.foldl (fun acc m => if m > 0 && cost8 m == j then acc ||| (1 <<< m) else acc) acc := by
    intro ls
    induction ls with
    | nil => intro _ _; rfl
    | cons x rest ih =>
      intro acc hlt
      simp only [List.foldl_cons]
      rw [cost8Fast_eq x (hlt x (by simp))]
      exact ih _ (fun m hm => hlt m (by simp [hm]))
  exact h (List.range 256) 0 (fun m hm => List.mem_range.mp hm)

theorem pre8Lit_check : (List.range 256).all (fun m => pre8Lit[m]! == pre8MaskFast m) = true := by
  decide +kernel

theorem suc8Lit_check : (List.range 256).all (fun m => suc8Lit[m]! == suc8MaskFast m) = true := by
  decide +kernel

theorem costBinLit_check : (List.range 8).all (fun j => costBinLit[j]! == costBinFast j) = true := by
  decide +kernel

theorem nbr8Lit_check : (List.range 256).all (fun m => nbr8Lit[m]! == nbrBitset 8 m) = true := by
  decide +kernel

theorem harper8Lit_eq_table : harper8Lit = harper8Table := by
  decide +kernel

theorem harper9Lit_eq_table : harper9Lit = harper9Table := by
  decide +kernel

lemma pre8Lit_eq (m : Fin 256) : pre8Lit[m.val]! = pre8Mask m.val := by
  have h := List.all_eq_true.mp pre8Lit_check m.val (List.mem_range.mpr m.isLt)
  rw [beq_iff_eq] at h
  rw [h, pre8MaskFast_eq m.val]

lemma suc8Lit_eq (m : Fin 256) : suc8Lit[m.val]! = suc8Mask m.val := by
  have h := List.all_eq_true.mp suc8Lit_check m.val (List.mem_range.mpr m.isLt)
  rw [beq_iff_eq] at h
  rw [h, suc8MaskFast_eq m.val]

lemma costBinLit_eq (j : Fin 8) : costBinLit[j.val]! = costBin j.val := by
  have h := List.all_eq_true.mp costBinLit_check j.val (List.mem_range.mpr j.isLt)
  rw [beq_iff_eq] at h
  rw [h, costBinFast_eq j.val]

lemma nbr8Lit_eq (m : Fin 256) : nbr8Lit[m.val]! = nbrBitset 8 m.val := by
  have h := List.all_eq_true.mp nbr8Lit_check m.val (List.mem_range.mpr m.isLt)
  exact beq_iff_eq.mp h

lemma harper8Lit_eq (k : Nat) : harper8Lit[k]! = harper8Table[k]! := by
  rw [harper8Lit_eq_table]

lemma harper9Lit_eq (k : Nat) : harper9Lit[k]! = harper9Table[k]! := by
  rw [harper9Lit_eq_table]

/-- Fast neighborhood of an 8-cube bitset using `nbr8Lit`. -/
def nbr8OfBitsetFast (I : Nat) : Nat :=
  (List.range 256).foldl (fun acc m => if Nat.testBit I m then acc ||| nbr8Lit[m]! else acc) 0

lemma nbr8OfBitsetFast_eq (I : Nat) : nbr8OfBitsetFast I = nbr8OfBitset I := by
  unfold nbr8OfBitsetFast nbr8OfBitset
  have h : ∀ (f g : Nat → Nat), (∀ m < 256, f m = g m) →
      ∀ (ls : List Nat) (acc : Nat), (∀ m ∈ ls, m < 256) →
      ls.foldl (fun acc m => if Nat.testBit I m then acc ||| f m else acc) acc =
      ls.foldl (fun acc m => if Nat.testBit I m then acc ||| g m else acc) acc := by
    intro f g hfg ls
    induction ls with
    | nil => intro _ _; rfl
    | cons x rest ih =>
      intro acc hlt
      simp only [List.foldl_cons]
      rw [hfg x (hlt x (List.Mem.head _))]
      exact ih _ (fun m hm => hlt m (List.Mem.tail _ hm))
  exact h (fun m => nbr8Lit[m]!) (fun m => nbrBitset 8 m)
    (fun m hm => nbr8Lit_eq ⟨m, hm⟩) (List.range 256) 0 (fun m hm => List.mem_range.mp hm)

/-- Precomputed 8-cube tables for fast kernel verification (literal arrays). -/
abbrev pre8Arr : Array Nat := pre8Lit
abbrev suc8Arr : Array Nat := suc8Lit
abbrev costBinArr : Array Nat := costBinLit

/-- Fast `idealCost` using `costBinArr`. -/
def idealCostFast (I : Nat) : Nat :=
  let b := costBinArr
  1 * popBits 32 (I &&& b[1]!) + 2 * popBits 32 (I &&& b[2]!) +
  3 * popBits 32 (I &&& b[3]!) + 4 * popBits 32 (I &&& b[4]!) +
  5 * popBits 32 (I &&& b[5]!) + 6 * popBits 32 (I &&& b[6]!) +
  7 * popBits 32 (I &&& b[7]!)

/-- Fast `leastCost` using `costBinArr`. -/
def leastCostFast (U r : Nat) : Nat :=
  let b := costBinArr
  let c0 := popBits 32 (U &&& b[0]!); let t0 := min r c0; let r1 := r - t0
  let c1 := popBits 32 (U &&& b[1]!); let t1 := min r1 c1; let r2 := r1 - t1
  let c2 := popBits 32 (U &&& b[2]!); let t2 := min r2 c2; let r3 := r2 - t2
  let c3 := popBits 32 (U &&& b[3]!); let t3 := min r3 c3; let r4 := r3 - t3
  let c4 := popBits 32 (U &&& b[4]!); let t4 := min r4 c4; let r5 := r4 - t4
  let c5 := popBits 32 (U &&& b[5]!); let t5 := min r5 c5; let r6 := r5 - t5
  let c6 := popBits 32 (U &&& b[6]!); let t6 := min r6 c6; let r7 := r6 - t6
  let c7 := popBits 32 (U &&& b[7]!); let t7 := min r7 c7; let r8 := r7 - t7
  if r8 > 0 then 100000
  else t1 + 2 * t2 + 3 * t3 + 4 * t4 + 5 * t5 + 6 * t6 + 7 * t7

/-- A bitset `U` (subset of `1..255`) has `idealCostFast S = ∑_{m ∈ S \ {0}} cost8 m`. -/
lemma idealCostFast_eq_sum (S : Finset (Fin 256)) :
    idealCostFast (finset256ToBits S) = ∑ m ∈ S.erase 0, cost8 m.val := by
  have hbin : ∀ (j : Fin 8),
      popBits 32 (finset256ToBits S &&& costBinArr[j.val]!) =
      ((S.erase 0).filter (fun m => cost8 m.val = j.val)).card := by
    intro j
    have harr : costBinArr[j.val]! = costBin j.val := costBinLit_eq j
    rw [harr]
    have hlt : finset256ToBits S &&& costBin j.val < 2 ^ 256 :=
      Nat.lt_of_le_of_lt Nat.and_le_left (finset256ToBits_lt S)
    rw [popBits_eq_card 8 32 (by norm_num) _ hlt]
    have hcb : ∀ m : Fin 256, Nat.testBit (costBin j.val) m.val = true ↔ m ≠ 0 ∧ cost8 m.val = j.val := by
      have hfold : ∀ (ls : List Nat) (acc : Nat) (m : Fin 256),
          Nat.testBit (ls.foldl (fun a x => if x > 0 && cost8 x == j.val then a ||| (1 <<< x) else a) acc) m.val = true ↔
            Nat.testBit acc m.val = true ∨ (m.val ∈ ls ∧ m.val > 0 ∧ cost8 m.val = j.val) := by
        intro ls
        induction ls with
        | nil => intro acc m; simp
        | cons x rest ih =>
          intro acc m
          simp only [List.foldl_cons, ih, List.mem_cons]
          by_cases hx : x > 0 ∧ cost8 x = j.val
          · have hcond : (x > 0 && cost8 x == j.val) = true := by simp [hx.1, hx.2]
            rw [if_pos hcond, Nat.testBit_or, Bool.or_eq_true]
            have htb : Nat.testBit (1 <<< x) m.val = true ↔ m.val = x := by
              rw [Nat.testBit_shiftLeft]
              by_cases hmx : m.val = x
              · rw [hmx]; simp
              · by_cases hle : x ≤ m.val
                · cases h : m.val - x with
                  | zero => omega
                  | succ k => simp [hle, Nat.testBit_succ, hmx]
                · simp [hle, hmx]
            rw [htb]
            constructor
            · rintro ((hacc | hmx) | ⟨hm, h1, h2⟩)
              · exact Or.inl hacc
              · exact Or.inr ⟨Or.inl hmx, hmx ▸ hx.1, hmx ▸ hx.2⟩
              · exact Or.inr ⟨Or.inr hm, h1, h2⟩
            · rintro (hacc | ⟨rfl | hm, h1, h2⟩)
              · exact Or.inl (Or.inl hacc)
              · exact Or.inl (Or.inr rfl)
              · exact Or.inr ⟨hm, h1, h2⟩
          · have hcond : (x > 0 && cost8 x == j.val) = false := by
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
              by_cases h1 : x > 0
              · exact Or.inr (fun h2 => hx ⟨h1, h2⟩)
              · exact Or.inl h1
            rw [if_neg (by simp [hcond])]
            constructor
            · rintro (hacc | ⟨hm, h1, h2⟩)
              · exact Or.inl hacc
              · exact Or.inr ⟨Or.inr hm, h1, h2⟩
            · rintro (hacc | ⟨rfl | hm, h1, h2⟩)
              · exact Or.inl hacc
              · exact (hx ⟨h1, h2⟩).elim
              · exact Or.inr ⟨hm, h1, h2⟩
      intro m
      unfold costBin
      rw [hfold (List.range 256) 0 m]
      simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range, m.isLt, true_and]
      constructor
      · rintro ⟨hpos, hc⟩; exact ⟨fun h => by subst h; simp at hpos, hc⟩
      · rintro ⟨hne, hc⟩; exact ⟨by have : m.val ≠ 0 := fun h => hne (Fin.ext h); omega, hc⟩
    congr 1; ext m
    simp only [mem_filter, mem_univ, true_and, mem_erase, Nat.testBit_and, Bool.and_eq_true,
      testBit_finset256ToBits, decide_eq_true_eq, hcb]
    tauto
  -- Partition `S.erase 0` by `cost8 m.val ∈ {0..7}`!
  have hcost_lt8 : ∀ m : Fin 256, cost8 m.val < 8 := by
    intro m; unfold cost8; split_ifs <;> omega
  have hsum_part : ∑ m ∈ S.erase 0, cost8 m.val =
      ∑ j : Fin 8, j.val * ((S.erase 0).filter (fun m => cost8 m.val = j.val)).card := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := S.erase 0) (t := (Finset.univ : Finset (Fin 8)))
      (g := fun m => (⟨cost8 m.val, hcost_lt8 m⟩ : Fin 8)) (fun _ _ => mem_univ _) (fun m => cost8 m.val)
    rw [← hfib]
    apply Finset.sum_congr rfl
    intro j _
    have hcongr : (S.erase 0).filter (fun m => (⟨cost8 m.val, hcost_lt8 m⟩ : Fin 8) = j) =
                  (S.erase 0).filter (fun m => cost8 m.val = j.val) := by
      ext m; simp only [mem_filter, Fin.ext_iff]
    rw [hcongr]
    have hconst : ∑ m ∈ (S.erase 0).filter (fun m => cost8 m.val = j.val), cost8 m.val =
                  ∑ _m ∈ (S.erase 0).filter (fun m => cost8 m.val = j.val), j.val :=
      Finset.sum_congr rfl (fun m hm => (mem_filter.mp hm).2)
    rw [hconst, sum_const, smul_eq_mul, mul_comm]
  rw [hsum_part, Fin.sum_univ_eight]
  dsimp only [idealCostFast]
  have hb1 := hbin 1; have hb2 := hbin 2; have hb3 := hbin 3; have hb4 := hbin 4
  have hb5 := hbin 5; have hb6 := hbin 6; have hb7 := hbin 7
  have v1 : (1 : Fin 8).val = 1 := rfl
  have v2 : (2 : Fin 8).val = 2 := rfl
  have v3 : (3 : Fin 8).val = 3 := rfl
  have v4 : (4 : Fin 8).val = 4 := rfl
  have v5 : (5 : Fin 8).val = 5 := rfl
  have v6 : (6 : Fin 8).val = 6 := rfl
  have v7 : (7 : Fin 8).val = 7 := rfl
  simp only [Fin.val_zero, zero_mul, zero_add, v1, v2, v3, v4, v5, v6, v7] at hb1 hb2 hb3 hb4 hb5 hb6 hb7 ⊢
  rw [hb1, hb2, hb3, hb4, hb5, hb6, hb7]

/-- Soundness of `leastCostFast`: for any `T ⊆ U` (with `0 ∉ U`) of size `r`,
    `leastCostFast (finset256ToBits U) r ≤ ∑ m ∈ T, cost8 m.val`. -/
lemma leastCostFast_le (U T : Finset (Fin 256)) (h0U : (0 : Fin 256) ∉ U) (hsub : T ⊆ U) :
    leastCostFast (finset256ToBits U) T.card ≤ ∑ m ∈ T, cost8 m.val := by
  -- For each bin j = 0..7, let a_j = |T ∩ bin_j| ≤ c_j = |U ∩ bin_j|, with ∑ a_j = T.card!
  -- By greedy optimality (standard exchange / summation by parts on 8 bins),
  -- `leastCostFast` ≤ `∑ j * a_j`!
  have hbin_eq : ∀ (X : Finset (Fin 256)) (j : Fin 8), (0 : Fin 256) ∉ X →
      popBits 32 (finset256ToBits X &&& costBinArr[j.val]!) =
      (X.filter (fun m => cost8 m.val = j.val)).card := by
    intro X j h0X
    have h1 := idealCostFast_eq_sum X
    -- Actually prove directly from the same `hcb`!
    have harr : costBinArr[j.val]! = costBin j.val := costBinLit_eq j
    rw [harr, popBits_eq_card 8 32 (by norm_num) _ (Nat.lt_of_le_of_lt Nat.and_le_left (finset256ToBits_lt X))]
    have hcb : ∀ m : Fin 256, Nat.testBit (costBin j.val) m.val = true ↔ m ≠ 0 ∧ cost8 m.val = j.val := by
      -- Same check via Finset!
      intro m
      have hfold : ∀ (ls : List Nat) (acc : Nat),
          Nat.testBit (ls.foldl (fun a x => if x > 0 && cost8 x == j.val then a ||| (1 <<< x) else a) acc) m.val = true ↔
            Nat.testBit acc m.val = true ∨ (m.val ∈ ls ∧ m.val > 0 ∧ cost8 m.val = j.val) := by
        intro ls
        induction ls with
        | nil => intro acc; simp
        | cons x rest ih =>
          intro acc
          simp only [List.foldl_cons, ih, List.mem_cons]
          by_cases hx : x > 0 ∧ cost8 x = j.val
          · have hcond : (x > 0 && cost8 x == j.val) = true := by simp [hx.1, hx.2]
            rw [if_pos hcond, Nat.testBit_or, Bool.or_eq_true]
            have htb : Nat.testBit (1 <<< x) m.val = true ↔ m.val = x := by
              rw [Nat.testBit_shiftLeft]
              by_cases hmx : m.val = x
              · rw [hmx]; simp
              · by_cases hle : x ≤ m.val
                · cases h : m.val - x with
                  | zero => omega
                  | succ k => simp [hle, Nat.testBit_succ, hmx]
                · simp [hle, hmx]
            rw [htb]
            constructor
            · rintro ((hacc | hmx) | ⟨hm, h1, h2⟩)
              · exact Or.inl hacc
              · exact Or.inr ⟨Or.inl hmx, hmx ▸ hx.1, hmx ▸ hx.2⟩
              · exact Or.inr ⟨Or.inr hm, h1, h2⟩
            · rintro (hacc | ⟨rfl | hm, h1, h2⟩)
              · exact Or.inl (Or.inl hacc)
              · exact Or.inl (Or.inr rfl)
              · exact Or.inr ⟨hm, h1, h2⟩
          · have hcond : (x > 0 && cost8 x == j.val) = false := by
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
              by_cases h1 : x > 0
              · exact Or.inr (fun h2 => hx ⟨h1, h2⟩)
              · exact Or.inl h1
            rw [if_neg (by simp [hcond])]
            constructor
            · rintro (hacc | ⟨hm, h1, h2⟩)
              · exact Or.inl hacc
              · exact Or.inr ⟨Or.inr hm, h1, h2⟩
            · rintro (hacc | ⟨rfl | hm, h1, h2⟩)
              · exact Or.inl hacc
              · exact (hx ⟨h1, h2⟩).elim
              · exact Or.inr ⟨hm, h1, h2⟩
      unfold costBin
      rw [hfold (List.range 256) 0]
      simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range, m.isLt, true_and]
      constructor
      · rintro ⟨hpos, hc⟩; exact ⟨fun h => by subst h; simp at hpos, hc⟩
      · rintro ⟨hne, hc⟩; exact ⟨by have : m.val ≠ 0 := fun h => hne (Fin.ext h); omega, hc⟩
    congr 1; ext m
    simp only [mem_filter, mem_univ, true_and, Nat.testBit_and, Bool.and_eq_true,
      testBit_finset256ToBits, decide_eq_true_eq, hcb]
    exact ⟨fun ⟨hmX, _, hc⟩ => ⟨hmX, hc⟩, fun ⟨hmX, hc⟩ => ⟨hmX, fun h => h0X (h ▸ hmX), hc⟩⟩
  have h0T : (0 : Fin 256) ∉ T := fun h => h0U (hsub h)
  have ha_le_c : ∀ j : Fin 8,
      (T.filter (fun m => cost8 m.val = j.val)).card ≤ (U.filter (fun m => cost8 m.val = j.val)).card :=
    fun j => card_le_card (Finset.filter_subset_filter _ hsub)
  have hcost_lt8 : ∀ m : Fin 256, cost8 m.val < 8 := by intro m; unfold cost8; split_ifs <;> omega
  have hcard_T : T.card = ∑ j : Fin 8, (T.filter (fun m => cost8 m.val = j.val)).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := T) (t := (Finset.univ : Finset (Fin 8)))
      (f := fun m => (⟨cost8 m.val, hcost_lt8 m⟩ : Fin 8)) (fun _ _ => mem_univ _)
    rw [hfib]
    apply Finset.sum_congr rfl; intro j _
    congr 1; ext m; simp [Fin.ext_iff]
  have hsum_T : ∑ m ∈ T, cost8 m.val =
      ∑ j : Fin 8, j.val * (T.filter (fun m => cost8 m.val = j.val)).card := by
    have h1 := idealCostFast_eq_sum T
    rw [erase_eq_of_not_mem h0T] at h1
    rw [← h1]
    dsimp only [idealCostFast]
    rw [Fin.sum_univ_eight]
    have hb1 := hbin_eq T 1 h0T; have hb2 := hbin_eq T 2 h0T; have hb3 := hbin_eq T 3 h0T
    have hb4 := hbin_eq T 4 h0T; have hb5 := hbin_eq T 5 h0T; have hb6 := hbin_eq T 6 h0T
    have hb7 := hbin_eq T 7 h0T
    have v1 : (1 : Fin 8).val = 1 := rfl
    have v2 : (2 : Fin 8).val = 2 := rfl
    have v3 : (3 : Fin 8).val = 3 := rfl
    have v4 : (4 : Fin 8).val = 4 := rfl
    have v5 : (5 : Fin 8).val = 5 := rfl
    have v6 : (6 : Fin 8).val = 6 := rfl
    have v7 : (7 : Fin 8).val = 7 := rfl
    simp only [Fin.val_zero, zero_mul, zero_add, v1, v2, v3, v4, v5, v6, v7] at hb1 hb2 hb3 hb4 hb5 hb6 hb7 ⊢
    rw [hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  -- Prove greedy optimality by 8-step invariant without unfolding nested `min`!
  have hgreedy : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 c0 c1 c2 c3 c4 c5 c6 c7 : Nat),
      a0 ≤ c0 → a1 ≤ c1 → a2 ≤ c2 → a3 ≤ c3 → a4 ≤ c4 → a5 ≤ c5 → a6 ≤ c6 → a7 ≤ c7 →
      let r0 := a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7
      let t0 := min r0 c0; let r1 := r0 - t0
      let t1 := min r1 c1; let r2 := r1 - t1
      let t2 := min r2 c2; let r3 := r2 - t2
      let t3 := min r3 c3; let r4 := r3 - t3
      let t4 := min r4 c4; let r5 := r4 - t4
      let t5 := min r5 c5; let r6 := r5 - t5
      let t6 := min r6 c6; let r7 := r6 - t6
      let t7 := min r7 c7; let r8 := r7 - t7
      (if r8 > 0 then 100000 else t1 + 2 * t2 + 3 * t3 + 4 * t4 + 5 * t5 + 6 * t6 + 7 * t7) ≤
      a1 + 2 * a2 + 3 * a3 + 4 * a4 + 5 * a5 + 6 * a6 + 7 * a7 := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 c0 c1 c2 c3 c4 c5 c6 c7 h0 h1 h2 h3 h4 h5 h6 h7
    set r0 := a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7
    set t0 := min r0 c0; set r1 := r0 - t0
    set t1 := min r1 c1; set r2 := r1 - t1
    set t2 := min r2 c2; set r3 := r2 - t2
    set t3 := min r3 c3; set r4 := r3 - t3
    set t4 := min r4 c4; set r5 := r4 - t4
    set t5 := min r5 c5; set r6 := r5 - t5
    set t6 := min r6 c6; set r7 := r6 - t6
    set t7 := min r7 c7; set r8 := r7 - t7
    have hr1 : r1 ≤ a1 + a2 + a3 + a4 + a5 + a6 + a7 := by omega
    have hr2 : r2 ≤ a2 + a3 + a4 + a5 + a6 + a7 := by omega
    have hr3 : r3 ≤ a3 + a4 + a5 + a6 + a7 := by omega
    have hr4 : r4 ≤ a4 + a5 + a6 + a7 := by omega
    have hr5 : r5 ≤ a5 + a6 + a7 := by omega
    have hr6 : r6 ≤ a6 + a7 := by omega
    have hr7 : r7 ≤ a7 := by omega
    have hr8 : r8 = 0 := by omega
    have hsum : t1 + 2 * t2 + 3 * t3 + 4 * t4 + 5 * t5 + 6 * t6 + 7 * t7 =
        r1 + r2 + r3 + r4 + r5 + r6 + r7 := by omega
    change (if r8 > 0 then 100000 else t1 + 2 * t2 + 3 * t3 + 4 * t4 + 5 * t5 + 6 * t6 + 7 * t7) ≤
      a1 + 2 * a2 + 3 * a3 + 4 * a4 + 5 * a5 + 6 * a6 + 7 * a7
    rw [if_neg (by omega), hsum]
    omega
  dsimp only [leastCostFast]
  have hu0 := hbin_eq U 0 h0U; have hu1 := hbin_eq U 1 h0U; have hu2 := hbin_eq U 2 h0U
  have hu3 := hbin_eq U 3 h0U; have hu4 := hbin_eq U 4 h0U; have hu5 := hbin_eq U 5 h0U
  have hu6 := hbin_eq U 6 h0U; have hu7 := hbin_eq U 7 h0U
  have v0 : (0 : Fin 8).val = 0 := rfl; have v1 : (1 : Fin 8).val = 1 := rfl
  have v2 : (2 : Fin 8).val = 2 := rfl; have v3 : (3 : Fin 8).val = 3 := rfl
  have v4 : (4 : Fin 8).val = 4 := rfl; have v5 : (5 : Fin 8).val = 5 := rfl
  have v6 : (6 : Fin 8).val = 6 := rfl; have v7 : (7 : Fin 8).val = 7 := rfl
  simp only [v0, v1, v2, v3, v4, v5, v6, v7] at hu0 hu1 hu2 hu3 hu4 hu5 hu6 hu7
  rw [hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7]
  rw [hcard_T, hsum_T, Fin.sum_univ_eight, Fin.sum_univ_eight]
  have h0 := ha_le_c 0; have h1 := ha_le_c 1; have h2 := ha_le_c 2; have h3 := ha_le_c 3
  have h4 := ha_le_c 4; have h5 := ha_le_c 5; have h6 := ha_le_c 6; have h7 := ha_le_c 7
  simp only [v0, v1, v2, v3, v4, v5, v6, v7, zero_mul, zero_add, one_mul] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  exact hgreedy _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7

/-- Compact proof tree for exhaustive enumeration of 8-cube suffix-dominance ideals. -/
inductive IdealTree where
  | pruneSize
  | pruneCost
  | leaf
  | leafAll
  | branch (p : Nat) (tIn tOut : IdealTree)
  deriving Repr

/-- Check an `IdealTree` against `(I, U, r, w, cap)` and an allowed target list `out` of ideals. -/
def checkIdealTree (I U r w cap : Nat) (out : List Nat) : IdealTree → Bool
  | .pruneSize => decide (popBits 32 U < r)
  | .pruneCost => decide (w + leastCostFast U r > cap)
  | .leaf => decide (r == 0) && decide (w ≤ cap) && out.contains I
  | .leafAll => decide (popBits 32 U == r) && decide (w + idealCostFast U ≤ cap) && out.contains (I ||| U)
  | .branch p tIn tOut =>
    if p < 256 && Nat.testBit U p then
      let a := pre8Arr[p]! &&& U
      let b := suc8Arr[p]! &&& U
      let ca := popBits 32 a
      let okIn := if ca ≤ r then checkIdealTree (I ||| a) (U ^^^ a) (r - ca) (w + idealCostFast a) cap out tIn else true
      let okOut := checkIdealTree I (U ^^^ b) r w cap out tOut
      okIn && okOut
    else false

end SubsetSums153
