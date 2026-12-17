import RootEnum

open Finset BigOperators

namespace SubsetSums153

/-! ### Soundness of `checkIdealTree` and root cut realization -/

lemma testBit_pre8Mask (m a : Fin 256) :
    Nat.testBit (pre8Mask m.val) a.val = domLE8 a.val m.val := by
  have hfold : ∀ (ls : List Nat) (acc : Nat),
      Nat.testBit (ls.foldl (fun s x => if domLE8 x m.val then s ||| (1 <<< x) else s) acc) a.val = true ↔
        Nat.testBit acc a.val = true ∨ (a.val ∈ ls ∧ domLE8 a.val m.val = true) := by
    intro ls
    induction ls with
    | nil => intro acc; simp
    | cons x rest ih =>
      intro acc
      simp only [List.foldl_cons, ih, List.mem_cons]
      by_cases hx : domLE8 x m.val = true
      · rw [if_pos hx, Nat.testBit_or, Bool.or_eq_true]
        have htb : Nat.testBit (1 <<< x) a.val = true ↔ a.val = x := by
          rw [Nat.testBit_shiftLeft]
          by_cases hax : a.val = x
          · rw [hax]; simp
          · by_cases hle : x ≤ a.val
            · cases h : a.val - x with
              | zero => omega
              | succ k => simp [hle, Nat.testBit_succ, hax]
            · simp [hle, hax]
        rw [htb]
        constructor
        · rintro ((hacc | hax) | ⟨ha, hd⟩)
          · exact Or.inl hacc
          · exact Or.inr ⟨Or.inl hax, hax ▸ hx⟩
          · exact Or.inr ⟨Or.inr ha, hd⟩
        · rintro (hacc | ⟨rfl | ha, hd⟩)
          · exact Or.inl (Or.inl hacc)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨ha, hd⟩
      · rw [if_neg hx]
        constructor
        · rintro (hacc | ⟨ha, hd⟩)
          · exact Or.inl hacc
          · exact Or.inr ⟨Or.inr ha, hd⟩
        · rintro (hacc | ⟨rfl | ha, hd⟩)
          · exact Or.inl hacc
          · exact (hx hd).elim
          · exact Or.inr ⟨ha, hd⟩
  unfold pre8Mask
  cases h : domLE8 a.val m.val
  · simp only [Bool.eq_false_iff]; intro ht
    have := (hfold (List.range 256) 0).mp ht
    simp [h] at this
  · exact (hfold (List.range 256) 0).mpr (Or.inr ⟨List.mem_range.mpr a.isLt, h⟩)

lemma testBit_suc8Mask (m b : Fin 256) :
    Nat.testBit (suc8Mask m.val) b.val = domLE8 m.val b.val := by
  have hfold : ∀ (ls : List Nat) (acc : Nat),
      Nat.testBit (ls.foldl (fun s x => if domLE8 m.val x then s ||| (1 <<< x) else s) acc) b.val = true ↔
        Nat.testBit acc b.val = true ∨ (b.val ∈ ls ∧ domLE8 m.val b.val = true) := by
    intro ls
    induction ls with
    | nil => intro acc; simp
    | cons x rest ih =>
      intro acc
      simp only [List.foldl_cons, ih, List.mem_cons]
      by_cases hx : domLE8 m.val x = true
      · rw [if_pos hx, Nat.testBit_or, Bool.or_eq_true]
        have htb : Nat.testBit (1 <<< x) b.val = true ↔ b.val = x := by
          rw [Nat.testBit_shiftLeft]
          by_cases hbx : b.val = x
          · rw [hbx]; simp
          · by_cases hle : x ≤ b.val
            · cases h : b.val - x with
              | zero => omega
              | succ k => simp [hle, Nat.testBit_succ, hbx]
            · simp [hle, hbx]
        rw [htb]
        constructor
        · rintro ((hacc | hbx) | ⟨hb, hd⟩)
          · exact Or.inl hacc
          · exact Or.inr ⟨Or.inl hbx, hbx ▸ hx⟩
          · exact Or.inr ⟨Or.inr hb, hd⟩
        · rintro (hacc | ⟨rfl | hb, hd⟩)
          · exact Or.inl (Or.inl hacc)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨hb, hd⟩
      · rw [if_neg hx]
        constructor
        · rintro (hacc | ⟨hb, hd⟩)
          · exact Or.inl hacc
          · exact Or.inr ⟨Or.inr hb, hd⟩
        · rintro (hacc | ⟨rfl | hb, hd⟩)
          · exact Or.inl hacc
          · exact (hx hd).elim
          · exact Or.inr ⟨hb, hd⟩
  unfold suc8Mask
  cases h : domLE8 m.val b.val
  · simp only [Bool.eq_false_iff]; intro ht
    have := (hfold (List.range 256) 0).mp ht
    simp [h] at this
  · exact (hfold (List.range 256) 0).mpr (Or.inr ⟨List.mem_range.mpr b.isLt, h⟩)

lemma finset256ToBits_union_of_disjoint {A B : Finset (Fin 256)} (h : Disjoint A B) :
    finset256ToBits (A ∪ B) = finset256ToBits A ||| finset256ToBits B := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases hi : i < 256
  · have := testBit_finset256ToBits (A ∪ B) ⟨i, hi⟩
    have hA := testBit_finset256ToBits A ⟨i, hi⟩
    have hB := testBit_finset256ToBits B ⟨i, hi⟩
    simp only [Fin.val_mk] at this hA hB
    rw [this, hA, hB]
    by_cases mA : (⟨i, hi⟩ : Fin 256) ∈ A <;> by_cases mB : (⟨i, hi⟩ : Fin 256) ∈ B <;> simp [mA, mB]
  · have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (finset256ToBits_lt (A ∪ B)) (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 256 ≤ i)))
    have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (finset256ToBits_lt A) (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 256 ≤ i)))
    have h3 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (finset256ToBits_lt B) (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 256 ≤ i)))
    rw [h1, h2, h3]; rfl

lemma finset256ToBits_sdiff_of_subset {A B : Finset (Fin 256)} (h : B ⊆ A) :
    finset256ToBits (A \ B) = finset256ToBits A ^^^ finset256ToBits B := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases hi : i < 256
  · have := testBit_finset256ToBits (A \ B) ⟨i, hi⟩
    have hA := testBit_finset256ToBits A ⟨i, hi⟩
    have hB := testBit_finset256ToBits B ⟨i, hi⟩
    simp only [Fin.val_mk] at this hA hB
    rw [this, hA, hB]
    by_cases mB : (⟨i, hi⟩ : Fin 256) ∈ B
    · have mA : (⟨i, hi⟩ : Fin 256) ∈ A := h mB
      simp [mA, mB]
    · by_cases mA : (⟨i, hi⟩ : Fin 256) ∈ A <;> simp [mA, mB]
  · have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (finset256ToBits_lt (A \ B)) (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 256 ≤ i)))
    have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (finset256ToBits_lt A) (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 256 ≤ i)))
    have h3 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (finset256ToBits_lt B) (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 256 ≤ i)))
    rw [h1, h2, h3]; rfl

lemma testBit_add_256 (x : Nat) (hx : x < 256) (t : Nat) :
    Nat.testBit (x + 256) t = (decide (t = 8) || Nat.testBit x t) := by
  have hfalse : Nat.testBit x 8 = false := Nat.testBit_lt_two_pow (by omega : x < 2 ^ 8)
  have h := testBit_add_two_pow_of_false x 8 t hfalse
  simpa using h

lemma pre8Arr_get (p : Nat) (hp : p < 256) : pre8Arr[p]! = pre8Mask p :=
  pre8Lit_eq ⟨p, hp⟩

lemma suc8Arr_get (p : Nat) (hp : p < 256) : suc8Arr[p]! = suc8Mask p :=
  suc8Lit_eq ⟨p, hp⟩

set_option maxHeartbeats 800000 in
/-- Soundness of `checkIdealTree`: any 8-cube suffix-dominance ideal `S` fitting the invariant
    must have its bitset `finset256ToBits S` in `out`! -/
theorem checkIdealTree_sound (tree : IdealTree) :
    ∀ (I U S : Finset (Fin 256)) (r w cap : Nat) (out : List Nat),
      Disjoint I U → (0 : Fin 256) ∉ U →
      I ⊆ S → S ⊆ I ∪ U → S.card = I.card + r →
      (∑ m ∈ I.erase 0, cost8 m.val) = w →
      (∑ m ∈ S.erase 0, cost8 m.val) ≤ cap →
      (∀ a b : Fin 256, domLE8 a.val b.val = true → b ∈ S → a ∈ S) →
      checkIdealTree (finset256ToBits I) (finset256ToBits U) r w cap out tree = true →
      finset256ToBits S ∈ out := by
  induction tree with
  | pruneSize =>
    intro I U S r w cap out hdisj _ hIS hSIU hcard _ _ _ hchk
    simp only [checkIdealTree, popBits_finset256ToBits, decide_eq_true_eq] at hchk
    have hsub : S \ I ⊆ U := by
      intro x hx
      rcases mem_union.mp (hSIU (mem_sdiff.mp hx).1) with hI | hU
      · exact ((mem_sdiff.mp hx).2 hI).elim
      · exact hU
    have hle := card_le_card hsub
    rw [card_sdiff hIS] at hle
    omega
  | pruneCost =>
    intro I U S r w cap out hdisj h0U hIS hSIU hcard hw hcap _ hchk
    simp only [checkIdealTree, decide_eq_true_eq] at hchk
    have hsub : S \ I ⊆ U := by
      intro x hx
      rcases mem_union.mp (hSIU (mem_sdiff.mp hx).1) with hI | hU
      · exact ((mem_sdiff.mp hx).2 hI).elim
      · exact hU
    have hcard_sd : (S \ I).card = r := by rw [card_sdiff hIS]; omega
    have hleast := leastCostFast_le U (S \ I) h0U hsub
    rw [hcard_sd] at hleast
    have h0_not_sd : (0 : Fin 256) ∉ S \ I := fun h => h0U (hsub h)
    have hsplit : S.erase 0 = I.erase 0 ∪ (S \ I) := by
      ext x
      simp only [mem_erase, mem_union, mem_sdiff]
      constructor
      · rintro ⟨hx0, hxS⟩
        by_cases hxI : x ∈ I
        · exact Or.inl ⟨hx0, hxI⟩
        · exact Or.inr ⟨hxS, hxI⟩
      · rintro (⟨hx0, hxI⟩ | ⟨hxS, hxI⟩)
        · exact ⟨hx0, hIS hxI⟩
        · exact ⟨fun h => h0_not_sd (h ▸ mem_sdiff.mpr ⟨hxS, hxI⟩), hxS⟩
    have hdisj_er : Disjoint (I.erase 0) (S \ I) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (mem_sdiff.mp hx2).2 (mem_erase.mp hx1).2
    have hsum_eq : ∑ m ∈ S.erase 0, cost8 m.val = w + ∑ m ∈ S \ I, cost8 m.val := by
      rw [hsplit, Finset.sum_union hdisj_er, hw]
    omega
  | leaf =>
    intro I U S r w cap out _ _ hIS _ hcard _ _ _ hchk
    simp only [checkIdealTree, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.contains_eq_mem] at hchk
    rcases hchk with ⟨⟨hr0, _⟩, hmem⟩
    have heq : I = S := Finset.eq_of_subset_of_card_le hIS (by omega)
    exact heq ▸ hmem
  | leafAll =>
    intro I U S r w cap out hdisj _ hIS hSIU hcard _ _ _ hchk
    simp only [checkIdealTree, popBits_finset256ToBits, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq, List.contains_eq_mem] at hchk
    rcases hchk with ⟨⟨hUcard, _⟩, hmem⟩
    have heq : S = I ∪ U := Finset.eq_of_subset_of_card_le hSIU (by
      rw [card_union_of_disjoint hdisj]; omega)
    rw [heq, finset256ToBits_union_of_disjoint hdisj]
    exact hmem
  | branch p tIn tOut ihIn ihOut =>
    intro I U S r w cap out hdisj h0U hIS hSIU hcard hw hcap hideal hchk
    by_cases hp : p < 256 ∧ Nat.testBit (finset256ToBits U) p = true
    · rcases hp with ⟨hp256, hpU_tb⟩
      simp only [checkIdealTree, hp256, hpU_tb, decide_true, Bool.and_self, ↓reduceIte,
        pre8Arr_get p hp256, suc8Arr_get p hp256] at hchk
      rw [Bool.and_eq_true] at hchk
      rcases hchk with ⟨hokIn, hokOut⟩
      set pf : Fin 256 := ⟨p, hp256⟩
      let Aset : Finset (Fin 256) := U.filter (fun m => domLE8 m.val p)
      let Bset : Finset (Fin 256) := U.filter (fun m => domLE8 p m.val)
      have hA_bits : finset256ToBits Aset = pre8Mask p &&& finset256ToBits U := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and]
        by_cases hi : i < 256
        · have h1 := testBit_finset256ToBits Aset ⟨i, hi⟩
          have h2 := testBit_finset256ToBits U ⟨i, hi⟩
          have h3 := testBit_pre8Mask pf ⟨i, hi⟩
          simp only [Fin.val_mk, pf] at h1 h2 h3
          rw [h1, h2, h3]
          simp only [Aset, mem_filter]
          by_cases hU : (⟨i, hi⟩ : Fin 256) ∈ U <;> cases hd : domLE8 i p <;> simp [hU, hd]
        · have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (finset256ToBits_lt Aset) (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 256 ≤ i)))
          have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (finset256ToBits_lt U) (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 256 ≤ i)))
          rw [h1, h2, Bool.and_false]
      have hB_bits : finset256ToBits Bset = suc8Mask p &&& finset256ToBits U := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and]
        by_cases hi : i < 256
        · have h1 := testBit_finset256ToBits Bset ⟨i, hi⟩
          have h2 := testBit_finset256ToBits U ⟨i, hi⟩
          have h3 := testBit_suc8Mask pf ⟨i, hi⟩
          simp only [Fin.val_mk, pf] at h1 h2 h3
          rw [h1, h2, h3]
          simp only [Bset, mem_filter]
          by_cases hU : (⟨i, hi⟩ : Fin 256) ∈ U <;> cases hd : domLE8 p i <;> simp [hU, hd]
        · have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (finset256ToBits_lt Bset) (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 256 ≤ i)))
          have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (finset256ToBits_lt U) (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 256 ≤ i)))
          rw [h1, h2, Bool.and_false]
      by_cases hpS : pf ∈ S
      · have hAsubS : Aset ⊆ S := fun m hm => hideal m pf (mem_filter.mp hm).2 hpS
        have hAsubU : Aset ⊆ U := filter_subset _ U
        have hdisjIA : Disjoint I Aset := Finset.disjoint_of_subset_right hAsubU hdisj
        have hIU_A : I ∪ Aset ⊆ S := union_subset hIS hAsubS
        have hAcard_le : Aset.card ≤ r := by
          have h1 : (I ∪ Aset).card ≤ S.card := card_le_card hIU_A
          rw [card_union_of_disjoint hdisjIA, hcard] at h1; omega
        have hpopA : popBits 32 (pre8Mask p &&& finset256ToBits U) = Aset.card := by
          rw [← hA_bits, popBits_finset256ToBits]
        rw [hpopA, if_pos hAcard_le] at hokIn
        rw [← hA_bits, ← finset256ToBits_union_of_disjoint hdisjIA, ← finset256ToBits_sdiff_of_subset hAsubU] at hokIn
        have h0A : (0 : Fin 256) ∉ Aset := fun h => h0U (hAsubU h)
        have hcostA : idealCostFast (finset256ToBits Aset) = ∑ m ∈ Aset, cost8 m.val := by
          rw [idealCostFast_eq_sum, erase_eq_of_not_mem h0A]
        rw [hcostA] at hokIn
        apply ihIn (I ∪ Aset) (U \ Aset) S (r - Aset.card) (w + ∑ m ∈ Aset, cost8 m.val) cap out
        · rw [Finset.disjoint_left]; intro x hx1 hx2
          rcases mem_union.mp hx1 with hxI | hxA
          · exact Finset.disjoint_left.mp hdisj hxI (mem_sdiff.mp hx2).1
          · exact (mem_sdiff.mp hx2).2 hxA
        · exact fun h => h0U (mem_sdiff.mp h).1
        · exact hIU_A
        · intro x hxS
          rcases mem_union.mp (hSIU hxS) with hxI | hxU
          · exact mem_union_left _ (mem_union_left _ hxI)
          · by_cases hxA : x ∈ Aset
            · exact mem_union_left _ (mem_union_right _ hxA)
            · exact mem_union_right _ (mem_sdiff.mpr ⟨hxU, hxA⟩)
        · rw [card_union_of_disjoint hdisjIA]; omega
        · have her : (I ∪ Aset).erase 0 = I.erase 0 ∪ Aset := by
            ext x; simp only [mem_erase, mem_union]
            constructor
            · rintro ⟨hx0, hxI | hxA⟩; exact Or.inl ⟨hx0, hxI⟩; exact Or.inr hxA
            · rintro (⟨hx0, hxI⟩ | hxA); exact ⟨hx0, Or.inl hxI⟩; exact ⟨fun h => h0A (h ▸ hxA), Or.inr hxA⟩
          rw [her, Finset.sum_union (Finset.disjoint_of_subset_left (erase_subset _ _) hdisjIA), hw]
        · exact hcap
        · exact hideal
        · exact hokIn
      · have hBsubU : Bset ⊆ U := filter_subset _ U
        have hBdisjS : Disjoint Bset S := by
          rw [Finset.disjoint_left]; intro m hmB hmS
          exact hpS (hideal pf m (mem_filter.mp hmB).2 hmS)
        rw [← hB_bits, ← finset256ToBits_sdiff_of_subset hBsubU] at hokOut
        apply ihOut I (U \ Bset) S r w cap out
        · exact Finset.disjoint_of_subset_right sdiff_subset hdisj
        · exact fun h => h0U (mem_sdiff.mp h).1
        · exact hIS
        · intro x hxS
          rcases mem_union.mp (hSIU hxS) with hxI | hxU
          · exact mem_union_left _ hxI
          · exact mem_union_right _ (mem_sdiff.mpr ⟨hxU, fun hxB => Finset.disjoint_left.mp hBdisjS hxB hxS⟩)
        · exact hcard
        · exact hw
        · exact hcap
        · exact hideal
        · exact hokOut
    · have hpf : (decide (p < 256) && Nat.testBit (finset256ToBits U) p) = false := by
        cases h1 : decide (p < 256) <;> cases h2 : Nat.testBit (finset256ToBits U) p
        · rfl
        · rfl
        · rfl
        · exact (hp ⟨of_decide_eq_true h1, h2⟩).elim
      simp only [checkIdealTree, hpf, Bool.false_eq_true, ↓reduceIte] at hchk

/-! ### Connecting a `SepTuple` at a critical cut `k` to its `(A, C)` 8-cube ideals -/

/-- The 512-bit bitset of `prefixSet T k`. -/
noncomputable def prefixBits (T : SepTuple) (k : Nat) : Nat :=
  ∑ m ∈ prefixSet T k, 2 ^ m.val

/-- The 512-bit bitset of `N_9(prefixSet T k)`. -/
noncomputable def prefixNbrBits (T : SepTuple) (k : Nat) : Nat :=
  ∑ u ∈ Finset.univ.filter (fun u : Fin 512 => ∃ m ∈ prefixSet T k, u ∈ nbr9 m), 2 ^ u.val

/-- What it means for a `SepTuple` `T` to realize state `(J, V)` at cut `k`. -/
def realizes (T : SepTuple) (k J V : Nat) : Prop :=
  prefixBits T k = J ∧ prefixNbrBits T k = V ∧
  ∀ u : Fin 512, Nat.testBit V u.val = true → rk T u ≤ k + 151

lemma testBit_finset512ToBits (S : Finset (Fin 512)) :
    ∀ m : Fin 512, Nat.testBit (∑ x ∈ S, 2 ^ x.val) m.val = decide (m ∈ S) := by
  induction S using Finset.induction_on with
  | empty => intro m; simp
  | @insert a s ha ih =>
    intro m
    rw [sum_insert ha, add_comm]
    have hfalse : Nat.testBit (∑ x ∈ s, 2 ^ x.val) a.val = false := by rw [ih a]; simp [ha]
    rw [testBit_add_two_pow_of_false _ a.val m.val hfalse, ih m]
    by_cases hma : m = a
    · subst hma; simp
    · have hne : m.val ≠ a.val := fun h => hma (Fin.ext h)
      simp [hma, hne]

lemma finset512ToBits_lt (S : Finset (Fin 512)) : (∑ x ∈ S, 2 ^ x.val) < 2 ^ 512 := by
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
  have hle : ∑ m ∈ S, 2 ^ m.val ≤ ∑ m : Fin 512, 2 ^ m.val :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => Nat.zero_le _)
  have := hsum_all 512
  have : 1 ≤ 2 ^ 512 := Nat.one_le_two_pow
  omega

set_option maxHeartbeats 1200000 in
/-- Key structural theorem: at any critical cut `k`, `T` produces 8-cube ideals `(A, C)` satisfying
    all conditions of the root enumeration! -/
theorem prefix_sections_valid
    (hBM : ∀ a : Fin 9 → ℕ, (∀ i, 0 < a i) → (∀ i, a i ≤ 152) →
      ∃ S T : Finset (Fin 9), S ≠ T ∧ S.sum a = T.sum a)
    (T : SepTuple) (k : Nat) (hk_lo : 1 ≤ k) (hk_hi : k + 152 ≤ 512)
    (hB_lo : 17 ≤ Int.natAbs ((2 * k : Int) - 361))
    (hB_hi : Int.natAbs ((2 * k : Int) - 361) ≤ 53) :
    ∃ A C : Finset (Fin 256),
      (∀ a b : Fin 256, domLE8 a.val b.val = true → b ∈ A → a ∈ A) ∧
      (∀ a b : Fin 256, domLE8 a.val b.val = true → b ∈ C → a ∈ C) ∧
      A.Nonempty ∧ C ⊆ A ∧
      A.card + C.card = k ∧ C.card ≤ k / 2 ∧
      harper8Table[C.card]! ≤ A.card ∧
      harper8Table[A.card]! ≤ C.card + 151 ∧
      (∑ m ∈ A.erase 0, cost8 m.val) ≤ C.card + 151 - 9 ∧
      (∀ m ∈ C, (nbrBitset 8 m.val &&& finset256ToBits A) = nbrBitset 8 m.val) ∧
      (C.Nonempty → (∑ m ∈ C.erase 0, cost8 m.val) ≤ A.card - 9) ∧
      realizes T k (finset256ToBits A ||| (finset256ToBits C <<< 256))
                   (nbr8OfBitset (finset256ToBits A) ||| (finset256ToBits A <<< 256)) := by
  let A : Finset (Fin 256) := Finset.univ.filter (fun m => rk T ⟨m.val, by omega⟩ ≤ k)
  let C : Finset (Fin 256) := Finset.univ.filter (fun m => rk T ⟨m.val + 256, by omega⟩ ≤ k)
  have hA_ideal : ∀ a b : Fin 256, domLE8 a.val b.val = true → b ∈ A → a ∈ A := by
    intro a b hdom hb
    simp only [A, mem_filter, mem_univ, true_and] at hb ⊢
    exact le_trans (T.rk_mono_of_domLE (a := ⟨a.val, by omega⟩) (b := ⟨b.val, by omega⟩)
      (domLE_of_domLE8_lo a.isLt b.isLt hdom)) hb
  have hC_ideal : ∀ a b : Fin 256, domLE8 a.val b.val = true → b ∈ C → a ∈ C := by
    intro a b hdom hb
    simp only [C, mem_filter, mem_univ, true_and] at hb ⊢
    exact le_trans (T.rk_mono_of_domLE (a := ⟨a.val + 256, by omega⟩) (b := ⟨b.val + 256, by omega⟩)
      (domLE_of_domLE8_hi a.isLt b.isLt hdom)) hb
  -- Weight of `m + 256` equals `weight m + T.x 8`!
  have hw_add256 : ∀ m : Fin 256,
      weight T.x ⟨m.val + 256, by omega⟩ = weight T.x ⟨m.val, by omega⟩ + T.x 8 := by
    intro m
    have hfalse : Nat.testBit m.val 8 = false := Nat.testBit_lt_two_pow m.isLt
    have hmask : maskSet ⟨m.val + 256, by omega⟩ = insert 8 (maskSet ⟨m.val, by omega⟩) := by
      ext j
      simp only [maskSet, mem_filter, mem_univ, true_and, mem_insert]
      rw [testBit_add_256 m.val m.isLt j.val]
      have h8v : (8 : Fin 9).val = 8 := rfl
      simp [Fin.ext_iff, h8v]
    unfold weight
    rw [hmask, sum_insert, add_comm]
    have h8v : (8 : Fin 9).val = 8 := rfl
    simp [maskSet, h8v, hfalse]
  -- `0 ∈ A` since `rk T 0 = 1 ≤ k`!
  have hA_ne : A.Nonempty := by
    refine ⟨0, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    have h0rk : rk T ⟨0, by omega⟩ = 1 := by
      unfold rk
      have hf : Finset.univ.filter (fun u : Fin 512 => weight T.x u ≤ weight T.x ⟨0, by omega⟩) = {⟨0, by omega⟩} := by
        ext u
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro hle
          have h0w : weight T.x ⟨0, by omega⟩ = 0 := by unfold weight; rw [maskSet_0]; simp
          have hu_nonneg : 0 ≤ weight T.x u :=
            Finset.sum_nonneg (fun i _ => le_of_lt (T.hpos i))
          exact T.weight_injective (le_antisymm hle (by linarith))
        · rintro rfl; exact le_rfl
      rw [hf, card_singleton]
    change rk T ⟨0, by omega⟩ ≤ k
    omega
  -- `C ⊆ A` since `weight m < weight (m + 256)`!
  have hC_sub_A : C ⊆ A := by
    intro m hm
    simp only [A, C, mem_filter, mem_univ, true_and] at hm ⊢
    have hlt : rk T ⟨m.val, by omega⟩ < rk T ⟨m.val + 256, by omega⟩ :=
      (rk_lt_iff T _ _).mpr (by rw [hw_add256]; linarith [T.hpos 8])
    omega
  -- `A.card + C.card = k`!
  have hcard_sum : A.card + C.card = k := by
    have hpk := card_prefixSet T k (by omega)
    have hpart := Finset.filter_card_add_filter_neg_card_eq_card (s := prefixSet T k) (p := fun m : Fin 512 => m.val < 256)
    have hA_eq : A.card = ((prefixSet T k).filter (fun m : Fin 512 => m.val < 256)).card := by
      refine Finset.card_bij (fun m _ => ⟨m.val, by omega⟩) ?_ ?_ ?_
      · intro m hm; simp only [A, prefixSet, mem_filter, mem_univ, true_and] at hm ⊢; exact ⟨hm, m.isLt⟩
      · intro m₁ _ m₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro m hm; simp only [prefixSet, mem_filter, mem_univ, true_and] at hm
        exact ⟨⟨m.val, hm.2⟩, mem_filter.mpr ⟨mem_univ _, hm.1⟩, by ext; rfl⟩
    have hC_eq : C.card = ((prefixSet T k).filter (fun m : Fin 512 => ¬ m.val < 256)).card := by
      refine Finset.card_bij (fun m _ => ⟨m.val + 256, by omega⟩) ?_ ?_ ?_
      · intro m hm; simp only [C, prefixSet, mem_filter, mem_univ, true_and] at hm ⊢; exact ⟨hm, by omega⟩
      · intro m₁ _ m₂ _ h; have := congrArg Fin.val h; simp at this; exact Fin.ext (by omega)
      · intro m hm; simp only [prefixSet, mem_filter, mem_univ, true_and] at hm
        refine ⟨⟨m.val - 256, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, by ext; simp; omega⟩
        have hfin : (⟨m.val - 256 + 256, by omega⟩ : Fin 512) = m := Fin.ext (by dsimp only; omega)
        rw [hfin]; exact hm.1
    omega
  have hC_le_half : C.card ≤ k / 2 := by
    have := card_le_card hC_sub_A; omega
  -- `N_8(C) ⊆ A`: for `m ∈ C` and `u` with `testBit (nbrBitset 8 m) u`, `u ∈ A`!
  have hnbr8_C_sub_A : ∀ m ∈ C, ∀ u : Fin 256, Nat.testBit (nbrBitset 8 m.val) u.val = true → u ∈ A := by
    intro m hm u hu
    rw [testBit_nbrBitset_iff 8 m u] at hu
    simp only [A, C, mem_filter, mem_univ, true_and] at hm ⊢
    rcases hu with rfl | hdist
    · exact (mem_filter.mp (hC_sub_A (mem_filter.mpr ⟨mem_univ _, hm⟩))).2
    · -- `weight u ≤ weight m + T.x 7 < weight m + T.x 8 = weight (m + 256)`!
      have hw_le : weight T.x ⟨u.val, by omega⟩ ≤ weight T.x ⟨m.val + 256, by omega⟩ := by
        rw [hw_add256]
        -- Since `|symmDiff (maskToSet 8 m) (maskToSet 8 u)| = 1`, `|symmDiff (maskSet m) (maskSet u)| = 1`!
        have hsd9 : (symmDiff (maskSet ⟨m.val, by omega⟩) (maskSet ⟨u.val, by omega⟩)).card = 1 := by
          have hlift : symmDiff (maskSet ⟨m.val, by omega⟩) (maskSet ⟨u.val, by omega⟩) =
              (symmDiff (maskToSet 8 m) (maskToSet 8 u)).image Fin.castSucc := by
            ext j
            simp only [mem_symmDiff, maskSet, maskToSet, mem_filter, mem_univ, true_and, mem_image]
            by_cases hj8 : j = 8
            · subst hj8
              have hm8 : Nat.testBit m.val 8 = false := Nat.testBit_lt_two_pow m.isLt
              have hu8 : Nat.testBit u.val 8 = false := Nat.testBit_lt_two_pow u.isLt
              have h8v : (8 : Fin 9).val = 8 := rfl
              simp only [h8v, hm8, hu8, Bool.false_eq_true, not_false_eq_true, and_true, or_self, false_iff,
                not_exists, not_and]
              intro x _ h; have := congrArg Fin.val h; simp at this; omega
            · have hjlt : j.val < 8 := by have := j.isLt; have : j.val ≠ 8 := fun h => hj8 (Fin.ext h); omega
              constructor
              · intro h; exact ⟨⟨j.val, hjlt⟩, h, by ext; rfl⟩
              · rintro ⟨x, hx, rfl⟩; exact hx
          rw [hlift, card_image_of_injective _ (Fin.castSucc_injective 8), hdist]
        exact weight_le_of_mem_nbr9 T (mem_filter.mpr ⟨mem_univ _, Or.inr hsd9⟩)
      exact le_trans ((rk_le_iff T _ _).mpr hw_le) hm
  have hC_nbr_sub_A : closedNbr (C.image (maskToSet 8)) ⊆ A.image (maskToSet 8) := by
    intro B hB
    obtain ⟨u, rfl⟩ := maskToSet_surjective 8 B
    rw [mem_closedNbr_iff] at hB
    rcases hB with hBin | ⟨S, hSin, hdist⟩
    · obtain ⟨m, hmC, hm_eq⟩ := mem_image.mp hBin
      have : m = u := maskToSet_injective 8 hm_eq
      subst this; exact mem_image_of_mem _ (hC_sub_A hmC)
    · obtain ⟨m, hmC, rfl⟩ := mem_image.mp hSin
      have htb : Nat.testBit (nbrBitset 8 m.val) u.val = true :=
        (testBit_nbrBitset_iff 8 m u).mpr (Or.inr hdist)
      exact mem_image_of_mem _ (hnbr8_C_sub_A m hmC u htb)
  -- Therefore `closedNbr (C.image (maskToSet 8)) ⊆ A.image (maskToSet 8)`, giving `harper8Table[C.card]! ≤ A.card`!
  have hharper_C : harper8Table[C.card]! ≤ A.card := by
    have hCle : C.card ≤ 256 := le_trans (card_le_univ C) (by simp)
    rw [harper8Table_eq C.card hCle]
    have hH := harper 8 (C.image (maskToSet 8))
    rw [card_image_of_injective C (maskToSet_injective 8)] at hH
    have hcardA : (A.image (maskToSet 8)).card = A.card := card_image_of_injective A (maskToSet_injective 8)
    have hle := card_le_card hC_nbr_sub_A
    rw [hcardA] at hle
    exact le_trans hH hle
  -- Check `C.Nonempty → ∑ m ∈ C.erase 0, cost8 m.val ≤ A.card - 9`!
  have hC_cost : C.Nonempty → (∑ m ∈ C.erase 0, cost8 m.val) ≤ A.card - 9 := by
    intro hCne
    have hform := ideal_nbr8_card C hCne hC_ideal
    have hle := card_le_card hC_nbr_sub_A
    rw [hform, card_image_of_injective A (maskToSet_injective 8)] at hle
    omega
  -- Check `prefixBits T k = finset256ToBits A ||| (finset256ToBits C <<< 256)`!
  have hJ_eq : prefixBits T k = finset256ToBits A ||| (finset256ToBits C <<< 256) := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hi : i < 512
    · unfold prefixBits
      have h1 := testBit_finset512ToBits (prefixSet T k) ⟨i, hi⟩
      simp only [Fin.val_mk] at h1; rw [h1]
      by_cases hi256 : i < 256
      · have hA := testBit_finset256ToBits A ⟨i, hi256⟩
        simp only [Fin.val_mk] at hA; rw [hA]
        have hge : ¬ (256 ≤ i) := by omega
        simp only [hge, decide_false, Bool.false_and, Bool.or_false, A, prefixSet, mem_filter, mem_univ, true_and]
      · have hA0 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (finset256ToBits_lt A) (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 256 ≤ i)))
        have hC := testBit_finset256ToBits C ⟨i - 256, by omega⟩
        simp only [Fin.val_mk] at hC
        have hge : 256 ≤ i := by omega
        have hfin : (⟨i - 256 + 256, by omega⟩ : Fin 512) = ⟨i, hi⟩ := Fin.ext (by dsimp only; omega)
        simp only [hA0, hge, decide_true, Bool.true_and, Bool.false_or, hC, C, prefixSet, mem_filter, mem_univ, true_and, hfin]
    · unfold prefixBits
      have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (finset512ToBits_lt (prefixSet T k)) (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 512 ≤ i)))
      have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (finset256ToBits_lt A) (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 256 ≤ i)))
      have h3 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (finset256ToBits_lt C) (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 256 ≤ i - 256)))
      rw [h1, h2, h3]; simp
  -- Check `testBit (nbr8OfBitset (finset256ToBits A)) u ↔ maskToSet 8 u ∈ closedNbr (A.image (maskToSet 8))`!
  have hnbr8_bits : ∀ u : Fin 256,
      Nat.testBit (nbr8OfBitset (finset256ToBits A)) u.val = true ↔
      maskToSet 8 u ∈ closedNbr (A.image (maskToSet 8)) := by
    have hfold : ∀ (ls : List Nat) (acc : Nat) (u : Fin 256),
        Nat.testBit (ls.foldl (fun s m => if Nat.testBit (finset256ToBits A) m then s ||| nbrBitset 8 m else s) acc) u.val = true ↔
          Nat.testBit acc u.val = true ∨ ∃ m ∈ ls, Nat.testBit (finset256ToBits A) m = true ∧ Nat.testBit (nbrBitset 8 m) u.val = true := by
      intro ls
      induction ls with
      | nil => intro acc u; simp
      | cons x rest ih =>
        intro acc u
        simp only [List.foldl_cons, ih, List.mem_cons]
        by_cases hx : Nat.testBit (finset256ToBits A) x = true
        · rw [if_pos hx, Nat.testBit_or, Bool.or_eq_true]
          constructor
          · rintro ((hacc | hnbr) | ⟨m, hm, hA, hmn⟩)
            · exact Or.inl hacc
            · exact Or.inr ⟨x, Or.inl rfl, hx, hnbr⟩
            · exact Or.inr ⟨m, Or.inr hm, hA, hmn⟩
          · rintro (hacc | ⟨m, rfl | hm, hA, hmn⟩)
            · exact Or.inl (Or.inl hacc)
            · exact Or.inl (Or.inr hmn)
            · exact Or.inr ⟨m, hm, hA, hmn⟩
        · rw [if_neg hx]
          constructor
          · rintro (hacc | ⟨m, hm, hA, hmn⟩)
            · exact Or.inl hacc
            · exact Or.inr ⟨m, Or.inr hm, hA, hmn⟩
          · rintro (hacc | ⟨m, rfl | hm, hA, hmn⟩)
            · exact Or.inl hacc
            · exact (hx hA).elim
            · exact Or.inr ⟨m, hm, hA, hmn⟩
    intro u
    unfold nbr8OfBitset
    rw [hfold (List.range 256) 0 u]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range, mem_closedNbr_iff, mem_image]
    constructor
    · rintro ⟨m, hm256, hmA, hnbr⟩
      have hmA' : (⟨m, hm256⟩ : Fin 256) ∈ A := by
        have := testBit_finset256ToBits A ⟨m, hm256⟩
        simp only [Fin.val_mk] at this; rw [this] at hmA; exact of_decide_eq_true hmA
      rw [testBit_nbrBitset_iff 8 ⟨m, hm256⟩ u] at hnbr
      rcases hnbr with rfl | hdist
      · exact Or.inl ⟨⟨m, hm256⟩, hmA', rfl⟩
      · exact Or.inr ⟨maskToSet 8 ⟨m, hm256⟩, ⟨⟨m, hm256⟩, hmA', rfl⟩, hdist⟩
    · rintro (⟨m, hmA, hmeq⟩ | ⟨S, ⟨m, hmA, rfl⟩, hdist⟩)
      · have : m = u := maskToSet_injective 8 hmeq
        subst this
        refine ⟨m.val, m.isLt, ?_, (testBit_nbrBitset_iff 8 m m).mpr (Or.inl rfl)⟩
        rw [testBit_finset256ToBits]; simp [hmA]
      · refine ⟨m.val, m.isLt, ?_, (testBit_nbrBitset_iff 8 m u).mpr (Or.inr hdist)⟩
        rw [testBit_finset256ToBits]; simp [hmA]
  have hnbr8_lt : nbr8OfBitset (finset256ToBits A) < 2 ^ 256 := by
    have hfold : ∀ (ls : List Nat) (acc : Nat), (∀ m ∈ ls, m < 256) → acc < 2 ^ 256 →
        ls.foldl (fun s m => if Nat.testBit (finset256ToBits A) m then s ||| nbrBitset 8 m else s) acc < 2 ^ 256 := by
      intro ls; induction ls with
      | nil => intro acc _ h; exact h
      | cons x rest ih =>
        intro acc hls hacc
        simp only [List.foldl_cons]
        apply ih _ (fun y hy => hls y (List.mem_cons_of_mem _ hy))
        split_ifs
        · exact Nat.or_lt_two_pow hacc (nbrBitset_lt_two_pow 8 x (hls x List.mem_cons_self))
        · exact hacc
    exact hfold (List.range 256) 0 (fun m hm => List.mem_range.mp hm) (Nat.two_pow_pos _)
  -- Check `prefixNbrBits T k = nbr8OfBitset (finset256ToBits A) ||| (finset256ToBits A <<< 256)`!
  have hV_eq : prefixNbrBits T k = nbr8OfBitset (finset256ToBits A) ||| (finset256ToBits A <<< 256) := by
    -- First characterize `u ∈ N_9(P_k)` on low (`< 256`) and high (`≥ 256`) masks!
    have hnbr9_iff : ∀ u : Fin 512,
        (∃ m ∈ prefixSet T k, u ∈ nbr9 m) ↔
        if h : u.val < 256 then maskToSet 8 ⟨u.val, h⟩ ∈ closedNbr (A.image (maskToSet 8))
        else ⟨u.val - 256, by omega⟩ ∈ A := by
      intro u
      -- Helper: `u ∈ nbr9 m ↔ (u.val = m.val ∨ ∃ j < 9, u.val = m.val ^^^ (1 <<< j))` via `testBit_nbrBitset_iff 9`!
      have h9 : ∀ m : Fin 512, u ∈ nbr9 m ↔ Nat.testBit (nbrBitset 9 m.val) u.val = true := by
        intro m
        rw [testBit_nbrBitset_iff 9 m u]
        simp only [nbr9, mem_filter, mem_univ, true_and, maskSet, maskToSet]
      split_ifs with hu256
      · -- Low half (`u < 256`):
        constructor
        · rintro ⟨m, hmP, hum⟩
          by_cases hm256 : m.val < 256
          · -- Both `m < 256` and `u < 256`: `m ∈ A` and `u ∈ nbr8 m`!
            have hmA : (⟨m.val, hm256⟩ : Fin 256) ∈ A := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hmP).2⟩
            rw [mem_closedNbr_iff]
            by_cases heq : m = u
            · subst heq; exact Or.inl (mem_image_of_mem _ hmA)
            · right
              refine ⟨maskToSet 8 ⟨m.val, hm256⟩, mem_image_of_mem _ hmA, ?_⟩
              simp only [nbr9, mem_filter, mem_univ, true_and] at hum
              have hdist := hum.resolve_left (Ne.symm heq)
              have hlift : symmDiff (maskSet m) (maskSet u) =
                  (symmDiff (maskToSet 8 ⟨m.val, hm256⟩) (maskToSet 8 ⟨u.val, hu256⟩)).image Fin.castSucc := by
                ext j
                simp only [mem_symmDiff, maskSet, maskToSet, mem_filter, mem_univ, true_and, mem_image]
                by_cases hj8 : j = 8
                · subst hj8
                  have hm8 := Nat.testBit_lt_two_pow (by omega : m.val < 2 ^ 8)
                  have hu8 := Nat.testBit_lt_two_pow (by omega : u.val < 2 ^ 8)
                  have h8v : (8 : Fin 9).val = 8 := rfl
                  simp only [h8v, hm8, hu8, Bool.false_eq_true, not_false_eq_true, and_true, or_self, false_iff,
                    not_exists, not_and]
                  intro x _ h; have := congrArg Fin.val h; simp at this; omega
                · have hjlt : j.val < 8 := by have := j.isLt; have : j.val ≠ 8 := fun h => hj8 (Fin.ext h); omega
                  constructor
                  · intro h; exact ⟨⟨j.val, hjlt⟩, h, by ext; rfl⟩
                  · rintro ⟨x, hx, rfl⟩; exact hx
              rw [hlift, card_image_of_injective _ (Fin.castSucc_injective 8)] at hdist
              exact hdist
          · -- `m ≥ 256` and `u < 256`: bit 8 differs, so `m.val = u.val + 256`, hence `u ∈ C ⊆ A`!
            simp only [nbr9, mem_filter, mem_univ, true_and] at hum
            have hne : u ≠ m := fun h => hm256 (h ▸ hu256)
            have hdist := hum.resolve_left hne
            have h8m : (8 : Fin 9) ∈ maskSet m := by
              simp only [maskSet, mem_filter, mem_univ, true_and]
              have h8v : (8 : Fin 9).val = 8 := rfl
              rw [h8v, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
              have hq : m.val / 256 = 1 := by have := m.isLt; omega
              have h256 : 2 ^ 8 = 256 := by norm_num
              rw [h256]; simp [hq]
            have h8u : (8 : Fin 9) ∉ maskSet u := by
              simp only [maskSet, mem_filter, mem_univ, true_and]
              have h8v : (8 : Fin 9).val = 8 := rfl
              rw [h8v, Nat.testBit_lt_two_pow (by omega : u.val < 2 ^ 8)]; simp
            have h8sd : (8 : Fin 9) ∈ symmDiff (maskSet m) (maskSet u) := mem_symmDiff.mpr (Or.inl ⟨h8m, h8u⟩)
            rw [Finset.card_eq_one] at hdist
            obtain ⟨x, hx⟩ := hdist
            have hx8 : (8 : Fin 9) = x := mem_singleton.mp (hx ▸ h8sd)
            subst hx8
            have hm_eq : m.val = u.val + 256 := by
              apply Nat.eq_of_testBit_eq; intro j
              rw [testBit_add_256 u.val hu256 j]
              by_cases hj9 : j < 9
              · by_cases hj8 : j = 8
                · subst hj8; simpa [maskSet] using h8m
                · have hnot : (⟨j, hj9⟩ : Fin 9) ∉ symmDiff (maskSet m) (maskSet u) := by
                    rw [hx, mem_singleton]; intro h; exact hj8 (congrArg Fin.val h)
                  simp only [mem_symmDiff, maskSet, mem_filter, mem_univ, true_and] at hnot
                  simp only [hj8, decide_false, Bool.false_or]
                  cases hm' : Nat.testBit m.val j <;> cases hu' : Nat.testBit u.val j <;> simp_all
              · have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le m.isLt (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 9 ≤ j)))
                have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : u.val < 2 ^ 8) (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 8 ≤ j)))
                have hj8 : j ≠ 8 := by omega
                rw [h1, h2]; simp [hj8]
            have huC : (⟨u.val, hu256⟩ : Fin 256) ∈ C := by
              simp only [C, mem_filter, mem_univ, true_and]
              have hfin : (⟨u.val + 256, by omega⟩ : Fin 512) = m := Fin.ext hm_eq.symm
              rw [hfin]; exact (mem_filter.mp hmP).2
            exact mem_closedNbr_iff.mpr (Or.inl (mem_image_of_mem _ (hC_sub_A huC)))
        · -- Reverse direction for low half: `maskToSet 8 u ∈ closedNbr (A.image (maskToSet 8))`!
          intro hcl
          rw [mem_closedNbr_iff] at hcl
          rcases hcl with hUin | ⟨S, hSin, hdist⟩
          · obtain ⟨m, hmA, hmeq⟩ := mem_image.mp hUin
            have : m = ⟨u.val, hu256⟩ := maskToSet_injective 8 hmeq
            subst this
            exact ⟨u, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hmA).2⟩, mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩⟩
          · obtain ⟨m, hmA, rfl⟩ := mem_image.mp hSin
            refine ⟨⟨m.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hmA).2⟩,
              mem_filter.mpr ⟨mem_univ _, Or.inr ?_⟩⟩
            have hlift : symmDiff (maskSet ⟨m.val, by omega⟩) (maskSet u) =
                (symmDiff (maskToSet 8 m) (maskToSet 8 ⟨u.val, hu256⟩)).image Fin.castSucc := by
              ext j
              simp only [mem_symmDiff, maskSet, maskToSet, mem_filter, mem_univ, true_and, mem_image]
              by_cases hj8 : j = 8
              · subst hj8
                have hm8 := Nat.testBit_lt_two_pow m.isLt
                have hu8 := Nat.testBit_lt_two_pow (by omega : u.val < 2 ^ 8)
                have h8v : (8 : Fin 9).val = 8 := rfl
                simp only [h8v, hm8, hu8, Bool.false_eq_true, not_false_eq_true, and_true, or_self, false_iff,
                  not_exists, not_and]
                intro x _ h; have := congrArg Fin.val h; simp at this; omega
              · have hjlt : j.val < 8 := by have := j.isLt; have : j.val ≠ 8 := fun h => hj8 (Fin.ext h); omega
                constructor
                · intro h; exact ⟨⟨j.val, hjlt⟩, h, by ext; rfl⟩
                · rintro ⟨x, hx, rfl⟩; exact hx
            rw [hlift, card_image_of_injective _ (Fin.castSucc_injective 8), hdist]
      · -- High half (`u ≥ 256`): `u ∈ N_9(P_k) ↔ (u - 256) ∈ A`!
        set u' : Fin 256 := ⟨u.val - 256, by omega⟩
        constructor
        · rintro ⟨m, hmP, hum⟩
          by_cases hm256 : m.val < 256
          · -- `m < 256` and `u ≥ 256`, so bit 8 differs, hence `u = m + 256`, so `u' = m ∈ A`!
            simp only [nbr9, mem_filter, mem_univ, true_and] at hum
            have hne : u ≠ m := fun h => hu256 (h ▸ hm256)
            have hdist := hum.resolve_left hne
            have h8u : (8 : Fin 9) ∈ maskSet u := by
              simp only [maskSet, mem_filter, mem_univ, true_and]
              have h8v : (8 : Fin 9).val = 8 := rfl
              rw [h8v, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
              have hq : u.val / 256 = 1 := by have := u.isLt; omega
              have h256 : 2 ^ 8 = 256 := by norm_num
              rw [h256]; simp [hq]
            have h8m : (8 : Fin 9) ∉ maskSet m := by
              simp only [maskSet, mem_filter, mem_univ, true_and]
              have h8v : (8 : Fin 9).val = 8 := rfl
              rw [h8v, Nat.testBit_lt_two_pow (by omega : m.val < 2 ^ 8)]; simp
            have h8sd : (8 : Fin 9) ∈ symmDiff (maskSet m) (maskSet u) := mem_symmDiff.mpr (Or.inr ⟨h8u, h8m⟩)
            rw [Finset.card_eq_one] at hdist
            obtain ⟨x, hx⟩ := hdist
            have hx8 : (8 : Fin 9) = x := mem_singleton.mp (hx ▸ h8sd)
            subst hx8
            have hu_eq : u.val = m.val + 256 := by
              apply Nat.eq_of_testBit_eq; intro j
              rw [testBit_add_256 m.val hm256 j]
              by_cases hj9 : j < 9
              · by_cases hj8 : j = 8
                · subst hj8; simpa [maskSet] using h8u
                · have hnot : (⟨j, hj9⟩ : Fin 9) ∉ symmDiff (maskSet m) (maskSet u) := by
                    rw [hx, mem_singleton]; intro h; exact hj8 (congrArg Fin.val h)
                  simp only [mem_symmDiff, maskSet, mem_filter, mem_univ, true_and] at hnot
                  simp only [hj8, decide_false, Bool.false_or]
                  cases hm' : Nat.testBit m.val j <;> cases hu' : Nat.testBit u.val j <;> simp_all
              · have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le u.isLt (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 9 ≤ j)))
                have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : m.val < 2 ^ 8) (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 8 ≤ j)))
                have hj8 : j ≠ 8 := by omega
                rw [h1, h2]; simp [hj8]
            have hm_eq : u' = ⟨m.val, hm256⟩ := Fin.ext (by dsimp [u']; omega)
            rw [hm_eq]; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hmP).2⟩
          · -- Both `m ≥ 256` and `u ≥ 256`: `m' = m - 256 ∈ C`, and `u' ∈ nbr8 m'`, so `u' ∈ A` by `hnbr8_C_sub_A`!
            set m' : Fin 256 := ⟨m.val - 256, by omega⟩
            have hm'C : m' ∈ C := by
              simp only [C, mem_filter, mem_univ, true_and]
              have hfin : (⟨m'.val + 256, by omega⟩ : Fin 512) = m := Fin.ext (by dsimp [m']; omega)
              rw [hfin]; exact (mem_filter.mp hmP).2
            have hnbr8 : Nat.testBit (nbrBitset 8 m'.val) u'.val = true := by
              rw [testBit_nbrBitset_iff 8 m' u']
              simp only [nbr9, mem_filter, mem_univ, true_and] at hum
              rcases hum with rfl | hdist
              · exact Or.inl rfl
              · right
                have hlift : symmDiff (maskSet m) (maskSet u) =
                    (symmDiff (maskToSet 8 m') (maskToSet 8 u')).image Fin.castSucc := by
                  ext j
                  simp only [mem_symmDiff, maskSet, maskToSet, mem_filter, mem_univ, true_and, mem_image]
                  have hm_add : m.val = m'.val + 256 := by dsimp [m']; omega
                  have hu_add : u.val = u'.val + 256 := by dsimp [u']; omega
                  have htb_m : ∀ t, Nat.testBit m.val t = (decide (t = 8) || Nat.testBit m'.val t) := fun t => by
                    rw [hm_add]; exact testBit_add_256 m'.val m'.isLt t
                  have htb_u : ∀ t, Nat.testBit u.val t = (decide (t = 8) || Nat.testBit u'.val t) := fun t => by
                    rw [hu_add]; exact testBit_add_256 u'.val u'.isLt t
                  rw [htb_m j.val, htb_u j.val]
                  by_cases hj8 : j = 8
                  · subst hj8; have h8v : (8 : Fin 9).val = 8 := rfl
                    simp only [h8v, decide_true, Bool.true_or, not_true_eq_false, and_false, or_self, false_iff,
                      not_exists, not_and]
                    intro x _ h; have := congrArg Fin.val h; simp at this; omega
                  · have hjlt : j.val < 8 := by have := j.isLt; have : j.val ≠ 8 := fun h => hj8 (Fin.ext h); omega
                    have hne : j.val ≠ 8 := by omega
                    simp only [hne, decide_false, Bool.false_or]
                    constructor
                    · intro h; exact ⟨⟨j.val, hjlt⟩, h, by ext; rfl⟩
                    · rintro ⟨x, hx, rfl⟩; exact hx
                rw [hlift, card_image_of_injective _ (Fin.castSucc_injective 8)] at hdist
                exact hdist
            exact hnbr8_C_sub_A m' hm'C u' hnbr8
        · -- Reverse direction for high half: `u' ∈ A → u ∈ nbr9 u'`!
          intro hu'A
          refine ⟨⟨u'.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu'A).2⟩,
            mem_filter.mpr ⟨mem_univ _, Or.inr ?_⟩⟩
          have hsd : symmDiff (maskSet ⟨u'.val, by omega⟩) (maskSet u) = {8} := by
            ext j
            simp only [mem_symmDiff, maskSet, mem_filter, mem_univ, true_and, mem_singleton]
            have hu_add : u.val = u'.val + 256 := by dsimp [u']; omega
            rw [hu_add, testBit_add_256 u'.val u'.isLt j.val]
            by_cases hj8 : j = 8
            · subst hj8; have h8v : (8 : Fin 9).val = 8 := rfl
              simp [h8v, Nat.testBit_lt_two_pow (by omega : u'.val < 2 ^ 8)]
            · have hne : j.val ≠ 8 := fun h => hj8 (Fin.ext h)
              simp [hne, hj8]
          rw [hsd, card_singleton]
    -- Now compare bits of `prefixNbrBits T k` and `nbr8OfBitset (finset256ToBits A) ||| (finset256ToBits A <<< 256)`!
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hi : i < 512
    · unfold prefixNbrBits
      have h1 := testBit_finset512ToBits (Finset.univ.filter (fun u : Fin 512 => ∃ m ∈ prefixSet T k, u ∈ nbr9 m)) ⟨i, hi⟩
      simp only [Fin.val_mk, mem_filter, mem_univ, true_and] at h1; rw [h1]
      by_cases hi256 : i < 256
      · have hge : ¬ (256 ≤ i) := by omega
        simp only [hge, decide_false, Bool.false_and, Bool.or_false]
        rw [Bool.eq_iff_iff, decide_eq_true_eq, hnbr9_iff ⟨i, hi⟩, dif_pos hi256, hnbr8_bits ⟨i, hi256⟩]
      · have h0 := Nat.testBit_lt_two_pow (lt_of_lt_of_le hnbr8_lt (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 256 ≤ i)))
        have hge : 256 ≤ i := by omega
        simp only [h0, hge, decide_true, Bool.true_and, Bool.false_or]
        rw [Bool.eq_iff_iff, decide_eq_true_eq, hnbr9_iff ⟨i, hi⟩, dif_neg hi256]
        have hA := testBit_finset256ToBits A ⟨i - 256, by omega⟩
        simp only [Fin.val_mk] at hA; rw [hA, decide_eq_true_eq]
    · unfold prefixNbrBits
      have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le
        (finset512ToBits_lt (Finset.univ.filter (fun u : Fin 512 => ∃ m ∈ prefixSet T k, u ∈ nbr9 m)))
        (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 512 ≤ i)))
      have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le hnbr8_lt (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 256 ≤ i)))
      have h3 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (finset256ToBits_lt A) (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 256 ≤ i - 256)))
      rw [h1, h2, h3]; simp
  -- Extended Cutoff Lemma gives `∀ u ∈ N_9(P_k), rk T u ≤ k + 151`!
  have hcutoff := extended_cutoff hBM T k hk_lo hk_hi hB_lo hB_hi
  have hV_rk : ∀ u : Fin 512,
      Nat.testBit (nbr8OfBitset (finset256ToBits A) ||| (finset256ToBits A <<< 256)) u.val = true →
      rk T u ≤ k + 151 := by
    intro u hu
    rw [← hV_eq] at hu
    unfold prefixNbrBits at hu
    rw [testBit_finset512ToBits] at hu
    have hmem := of_decide_eq_true hu
    simp only [mem_filter, mem_univ, true_and] at hmem
    obtain ⟨m, hm, hum⟩ := hmem
    exact hcutoff m hm u hum
  -- Therefore `|N_8(A)| + |A| = |N_9(P_k)| ≤ k + 151`, so `|N_8(A)| ≤ C.card + 151`!
  have hnbrA_le : (closedNbr (A.image (maskToSet 8))).card ≤ C.card + 151 := by
    -- Inject `closedNbr (A.image (maskToSet 8))` (low half) + `A` (high half) into `prefixSet T (k + 151)`!
    have hlow_sub : (Finset.univ.filter (fun u : Fin 256 => maskToSet 8 u ∈ closedNbr (A.image (maskToSet 8)))).image
        (fun u : Fin 256 => (⟨u.val, by omega⟩ : Fin 512)) ⊆ prefixSet T (k + 151) := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      simp only [prefixSet, mem_filter, mem_univ, true_and] at hu ⊢
      apply hV_rk ⟨u.val, by omega⟩
      rw [Nat.testBit_or, (hnbr8_bits u).mpr hu]; simp
    have hhi_sub : A.image (fun u : Fin 256 => (⟨u.val + 256, by omega⟩ : Fin 512)) ⊆ prefixSet T (k + 151) := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      simp only [prefixSet, mem_filter, mem_univ, true_and]
      apply hV_rk ⟨u.val + 256, by omega⟩
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      have htb := testBit_finset256ToBits A u
      simp only [Nat.le_add_left, decide_true, Nat.add_sub_cancel, Bool.true_and, htb, hu, decide_true, Bool.or_true]
    have hdisj_lh : Disjoint
        ((Finset.univ.filter (fun u : Fin 256 => maskToSet 8 u ∈ closedNbr (A.image (maskToSet 8)))).image
          (fun u : Fin 256 => (⟨u.val, by omega⟩ : Fin 512)))
        (A.image (fun u : Fin 256 => (⟨u.val + 256, by omega⟩ : Fin 512))) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨u1, _, rfl⟩ := mem_image.mp hx1
      obtain ⟨u2, _, heq⟩ := mem_image.mp hx2
      have := congrArg Fin.val heq; simp at this; omega
    have hcard_un := card_le_card (union_subset hlow_sub hhi_sub)
    rw [card_union_of_disjoint hdisj_lh,
        card_image_of_injective _ (fun a b h => Fin.ext (by simpa using congrArg Fin.val h)),
        card_image_of_injective _ (fun a b h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega)),
        card_prefixSet T (k + 151) (by omega)] at hcard_un
    have hlow_card : (Finset.univ.filter (fun u : Fin 256 => maskToSet 8 u ∈ closedNbr (A.image (maskToSet 8)))).card =
        (closedNbr (A.image (maskToSet 8))).card := by
      refine Finset.card_bij (fun u _ => maskToSet 8 u) ?_ ?_ ?_
      · intro u hu; exact (mem_filter.mp hu).2
      · intro u1 _ u2 _ h; exact maskToSet_injective 8 h
      · intro B hB; obtain ⟨u, rfl⟩ := maskToSet_surjective 8 B
        exact ⟨u, mem_filter.mpr ⟨mem_univ _, hB⟩, rfl⟩
    omega
  have hharper_A : harper8Table[A.card]! ≤ C.card + 151 := by
    have hAle : A.card ≤ 256 := le_trans (card_le_univ A) (by simp)
    rw [harper8Table_eq A.card hAle]
    have hH := harper 8 (A.image (maskToSet 8))
    rw [card_image_of_injective A (maskToSet_injective 8)] at hH
    exact le_trans hH hnbrA_le
  have hA_cost : (∑ m ∈ A.erase 0, cost8 m.val) ≤ C.card + 151 - 9 := by
    have hform := ideal_nbr8_card A hA_ne hA_ideal
    omega
  have hC_nbr_bits : ∀ m ∈ C, (nbrBitset 8 m.val &&& finset256ToBits A) = nbrBitset 8 m.val := by
    intro m hm
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    by_cases hi : i < 256
    · cases hnb : Nat.testBit (nbrBitset 8 m.val) i
      · simp
      · have huA := hnbr8_C_sub_A m hm ⟨i, hi⟩ hnb
        have htb := testBit_finset256ToBits A ⟨i, hi⟩
        simp only [Fin.val_mk] at htb; rw [htb]; simp [huA]
    · have h0 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (nbrBitset_lt_two_pow 8 m.val m.isLt) (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 256 ≤ i)))
      rw [h0]; simp
  exact ⟨A, C, hA_ideal, hC_ideal, hA_ne, hC_sub_A, hcard_sum, hC_le_half,
         hharper_C, hharper_A, hA_cost, hC_nbr_bits, hC_cost, ⟨hJ_eq, hV_eq, hV_rk⟩⟩

end SubsetSums153
