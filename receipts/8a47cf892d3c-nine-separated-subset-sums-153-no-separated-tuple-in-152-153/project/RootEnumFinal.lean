import RootEnumC0
import RootEnumC1
import RootEnumC2
import RootEnumC3

open Finset BigOperators

namespace SubsetSums153

/-! ### Assembly of root state enumeration across all 16 critical cuts -/

private lemma allowedForA_eq_bits (A : Finset (Fin 256)) :
    allowedForA (finset256ToBits A) =
    finset256ToBits (A.filter (fun m => (nbrBitset 8 m.val &&& finset256ToBits A) = nbrBitset 8 m.val)) := by
  have hfold : ∀ (ls : List Nat) (acc : Nat) (m : Fin 256), (∀ x ∈ ls, x < 256) →
      (Nat.testBit (ls.foldl (fun a x =>
        if Nat.testBit (finset256ToBits A) x && (nbr8Lit[x]! &&& finset256ToBits A) == nbr8Lit[x]!
        then a ||| (1 <<< x) else a) acc) m.val = true ↔
      Nat.testBit acc m.val = true ∨
      (m.val ∈ ls ∧ m ∈ A ∧ (nbrBitset 8 m.val &&& finset256ToBits A) = nbrBitset 8 m.val)) := by
    intro ls
    induction ls with
    | nil => intro acc m _; simp
    | cons x rest ih =>
      intro acc m hlt
      have hx256 : x < 256 := hlt x (List.Mem.head _)
      simp only [List.foldl_cons, ih _ m (fun y hy => hlt y (List.Mem.tail _ hy)), List.mem_cons]
      rw [nbr8Lit_eq ⟨x, hx256⟩]
      by_cases hx : (⟨x, hx256⟩ : Fin 256) ∈ A ∧ (nbrBitset 8 x &&& finset256ToBits A) = nbrBitset 8 x
      · have htbA : Nat.testBit (finset256ToBits A) x = true := by
          have := testBit_finset256ToBits A ⟨x, hx256⟩; simpa [hx.1] using this
        have hc : (Nat.testBit (finset256ToBits A) x && (nbrBitset 8 x &&& finset256ToBits A) == nbrBitset 8 x) = true := by
          simp [htbA, hx.2]
        rw [if_pos hc, Nat.testBit_or, Bool.or_eq_true]
        have hsh : Nat.testBit (1 <<< x) m.val = true ↔ m.val = x := by
          rw [Nat.testBit_shiftLeft]
          by_cases h : m.val = x
          · rw [h]; simp
          · by_cases hle : x ≤ m.val
            · cases hk : m.val - x with
              | zero => omega
              | succ k => simp [hle, Nat.testBit_succ, h]
            · simp [hle, h]
        rw [hsh]
        constructor
        · rintro ((hacc | hmx) | ⟨hm, hmA, hnbr⟩)
          · exact Or.inl hacc
          · have hmeq : m = ⟨x, hx256⟩ := Fin.ext hmx
            subst hmeq; exact Or.inr ⟨Or.inl rfl, hx.1, hx.2⟩
          · exact Or.inr ⟨Or.inr hm, hmA, hnbr⟩
        · rintro (hacc | ⟨hmx | hm, hmA, hnbr⟩)
          · exact Or.inl (Or.inl hacc)
          · exact Or.inl (Or.inr hmx)
          · exact Or.inr ⟨hm, hmA, hnbr⟩
      · have hc : (Nat.testBit (finset256ToBits A) x && (nbrBitset 8 x &&& finset256ToBits A) == nbrBitset 8 x) = false := by
          by_cases h1 : (⟨x, hx256⟩ : Fin 256) ∈ A
          · have h2 : (nbrBitset 8 x &&& finset256ToBits A) ≠ nbrBitset 8 x := fun h => hx ⟨h1, h⟩
            simp [h2]
          · have htbA : Nat.testBit (finset256ToBits A) x = false := by
              have := testBit_finset256ToBits A ⟨x, hx256⟩; simpa [h1] using this
            simp [htbA]
        rw [if_neg (by simp [hc])]
        constructor
        · rintro (hacc | ⟨hm, hmA, hnbr⟩)
          · exact Or.inl hacc
          · exact Or.inr ⟨Or.inr hm, hmA, hnbr⟩
        · rintro (hacc | ⟨hmx | hm, hmA, hnbr⟩)
          · exact Or.inl hacc
          · have hmeq : m = ⟨x, hx256⟩ := Fin.ext hmx
            subst hmeq; exact (hx ⟨hmA, hnbr⟩).elim
          · exact Or.inr ⟨hm, hmA, hnbr⟩
  have hlt_all : allowedForA (finset256ToBits A) < 2 ^ 256 := by
    unfold allowedForA
    have h : ∀ (ls : List Nat) (acc : Nat), acc < 2 ^ 256 → (∀ x ∈ ls, x < 256) →
        ls.foldl (fun a x =>
          if Nat.testBit (finset256ToBits A) x && (nbr8Lit[x]! &&& finset256ToBits A) == nbr8Lit[x]!
          then a ||| (1 <<< x) else a) acc < 2 ^ 256 := by
      intro ls
      induction ls with
      | nil => intro acc hacc _; exact hacc
      | cons x rest ih =>
        intro acc hacc hlt
        simp only [List.foldl_cons]
        apply ih _ _ (fun y hy => hlt y (List.Mem.tail _ hy))
        split_ifs
        · apply Nat.or_lt_two_pow hacc
          rw [Nat.shiftLeft_eq, one_mul]
          exact Nat.pow_lt_pow_right (by omega : 1 < 2) (hlt x (List.Mem.head _))
        · exact hacc
    exact h (List.range 256) 0 (Nat.two_pow_pos 256) (fun x hx => List.mem_range.mp hx)
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < 256
  · apply Bool.eq_iff_iff.mpr
    have h1 := hfold (List.range 256) 0 ⟨i, hi⟩ (fun x hx => List.mem_range.mp hx)
    have h2 := testBit_finset256ToBits (A.filter (fun m => (nbrBitset 8 m.val &&& finset256ToBits A) = nbrBitset 8 m.val)) ⟨i, hi⟩
    simp only [Fin.val_mk, Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range, hi, true_and] at h1 h2
    unfold allowedForA; rw [h1, h2]
    simp [mem_filter]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt_all (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 256 ≤ i))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (finset256ToBits_lt _) (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 256 ≤ i)))]

private lemma allowedForA_1_eq : allowedForA_1 = allowedForA := rfl
private lemma allowedForA_2_eq : allowedForA_2 = allowedForA := rfl
private lemma allowedForA_3_eq : allowedForA_3 = allowedForA := rfl

private lemma finset256ToBits_univ_erase0 :
    finset256ToBits ((Finset.univ : Finset (Fin 256)).erase 0) = ((1 <<< 256) - 1) ^^^ 1 := by
  have hlt2 : ((1 <<< 256) - 1) ^^^ 1 < 2 ^ 256 := by
    apply Nat.xor_lt_two_pow _ (by omega)
    rw [Nat.shiftLeft_eq, one_mul]; have : 1 ≤ 2 ^ 256 := Nat.one_le_two_pow; omega
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < 256
  · have h1 := testBit_finset256ToBits ((Finset.univ : Finset (Fin 256)).erase 0) ⟨i, hi⟩
    simp only [Fin.val_mk, mem_erase, mem_univ, and_true] at h1
    rw [h1, Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true hi]
    by_cases h0 : i = 0
    · subst h0; simp [Fin.ext_iff]
    · have hne : (⟨i, hi⟩ : Fin 256) ≠ 0 := fun h => h0 (congrArg Fin.val h)
      have hb : Nat.testBit 1 i = false := by
        cases i with
        | zero => exact (h0 rfl).elim
        | succ k => simp [Nat.testBit_succ]
      simp [hne, hb]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (finset256ToBits_lt _) (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 256 ≤ i))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 256 ≤ i)))]

private lemma finset256ToBits_singleton0 : finset256ToBits ({0} : Finset (Fin 256)) = 1 := by
  simp [finset256ToBits]

/-- Helper: any valid 8-cube ideal `A` of size `a` with `cost(A) ≤ cap` is in `out` when `checkIdealTree` passes. -/
private lemma idealA_mem_of_check {a cap : Nat} {out : List Nat} {tree : IdealTree}
    (A : Finset (Fin 256)) (hne : A.Nonempty) (hcard : A.card = a)
    (hcost : (∑ m ∈ A.erase 0, cost8 m.val) ≤ cap)
    (hideal : ∀ x y : Fin 256, domLE8 x.val y.val = true → y ∈ A → x ∈ A)
    (hchk : checkIdealTree 1 (((1 <<< 256) - 1) ^^^ 1) (a - 1) 0 cap out tree = true) :
    finset256ToBits A ∈ out := by
  have h0A : (0 : Fin 256) ∈ A := by
    obtain ⟨b, hb⟩ := hne
    apply hideal 0 b _ hb
    rw [domLE8_iff]; intro j
    have : suffixCount8 0 j.val = 0 := by unfold suffixCount8; rw [card_eq_zero, filter_eq_empty_iff]; intro k _; simp
    change suffixCount8 0 j.val ≤ suffixCount8 b.val j.val; rw [this]; exact Nat.zero_le _
  have hchk' : checkIdealTree (finset256ToBits ({0} : Finset (Fin 256)))
      (finset256ToBits ((Finset.univ : Finset (Fin 256)).erase 0)) (a - 1) 0 cap out tree = true := by
    rw [finset256ToBits_singleton0, finset256ToBits_univ_erase0]; exact hchk
  refine checkIdealTree_sound tree {0} ((Finset.univ : Finset (Fin 256)).erase 0) A (a - 1) 0 cap out
    (by simp) (by simp) (by simpa using h0A)
    (by intro x _; by_cases hx : x = 0; simp [hx]; simp [hx])
    (by simp; have := card_pos.mpr hne; omega)
    (by simp) hcost hideal hchk'

/-- Generic soundness of `verifyCut_ci` for a single cut `k` and state array `stArr`. -/
private lemma cut_realized_of_verify
    (hBM : ∀ a : Fin 9 → ℕ, (∀ i, 0 < a i) → (∀ i, a i ≤ 152) →
      ∃ S T : Finset (Fin 9), S ≠ T ∧ S.sum a = T.sum a)
    (T : SepTuple) (k : Nat) (hk_lo : 1 ≤ k) (hk_hi : k + 152 ≤ 512)
    (hB_lo : 17 ≤ Int.natAbs ((2 * k : Int) - 361))
    (hB_hi : Int.natAbs ((2 * k : Int) - 361) ≤ 53)
    (stArr : Array (Nat × Nat))
    (data : List (Nat × Nat × List (Nat × Nat × List Nat × IdealTree)))
    (idealsAFn : Nat → List Nat)
    (hA_ok : ∀ (c a : Nat) (A : Finset (Fin 256)),
      (c, a) ∈ data.map (fun d => (d.1, d.2.1)) →
      A.Nonempty → A.card = a → (∑ m ∈ A.erase 0, cost8 m.val) ≤ c + 151 - 9 →
      (∀ x y : Fin 256, domLE8 x.val y.val = true → y ∈ A → x ∈ A) →
      finset256ToBits A ∈ idealsAFn a)
    (hchk1 : (List.range (k / 2 + 1)).all (fun c =>
      let a := k - c
      if harper8Lit[c]! ≤ a && harper8Lit[a]! ≤ c + 151 then
        data.any (fun d => d.1 == c && d.2.1 == a)
      else true) = true)
    (hchk2 : data.all (fun (c, a, subs) =>
      let capA := c + 151 - 9
      (idealsAFn a).all (fun A => if idealCostFast A ≤ capA then subs.any (fun s => s.1 == A) else true) &&
      subs.all (fun (A, allowed, outC, tC) =>
        allowed == allowedForA A &&
        (if c == 0 then outC.contains 0
         else if !(Nat.testBit allowed 0) || popBits 32 allowed < c then true
         else checkIdealTree 1 (allowed ^^^ 1) (c - 1) 0 (a - 9) outC tC) &&
        let nbrA := nbr8OfBitsetFast A
        outC.all (fun C => stArr.toList.contains (A ||| (C <<< 256), nbrA ||| (A <<< 256))))) = true) :
    ∃ idx < stArr.size, realizes T k (stArr[idx]!).1 (stArr[idx]!).2 := by
  obtain ⟨A, C, hA_id, hC_id, hA_ne, hCA, hsum, hCle, hH1, hH2, hcostA, hCnbr, hcostC, hreal⟩ :=
    prefix_sections_valid hBM T k hk_lo hk_hi hB_lo hB_hi
  set c := C.card
  set a := A.card
  have ha_eq : a = k - c := by omega
  have h1 := List.all_eq_true.mp hchk1 c (List.mem_range.mpr (by omega))
  dsimp only at h1
  rw [← ha_eq, harper8Lit_eq c, harper8Lit_eq a] at h1
  have hHcond : (harper8Table[c]! ≤ a && harper8Table[a]! ≤ c + 151) = true := by simp [hH1, hH2]
  rw [if_pos hHcond, List.any_eq_true] at h1
  obtain ⟨⟨c', a', subs⟩, hd_mem, hd_eq⟩ := h1
  simp only [Bool.and_eq_true, beq_iff_eq] at hd_eq
  rcases hd_eq with ⟨rfl, rfl⟩
  have h2 := List.all_eq_true.mp hchk2 (c, a, subs) hd_mem
  dsimp only at h2
  rw [Bool.and_eq_true] at h2
  rcases h2 with ⟨h2A, h2subs⟩
  have hA_in : finset256ToBits A ∈ idealsAFn a :=
    hA_ok c a A (List.mem_map.mpr ⟨(c, a, subs), hd_mem, rfl⟩) hA_ne rfl hcostA hA_id
  have hA_sub := List.all_eq_true.mp h2A (finset256ToBits A) hA_in
  rw [idealCostFast_eq_sum A] at hA_sub
  rw [if_pos hcostA, List.any_eq_true] at hA_sub
  obtain ⟨⟨A', allowed, outC, tC⟩, hs_mem, hA_eq⟩ := hA_sub
  have hAeq : A' = finset256ToBits A := beq_iff_eq.mp hA_eq
  subst hAeq
  have hs := List.all_eq_true.mp h2subs (finset256ToBits A, allowed, outC, tC) hs_mem
  dsimp only at hs
  rw [Bool.and_eq_true, Bool.and_eq_true] at hs
  rcases hs with ⟨⟨hallow_eq, hC_chk⟩, hOut_chk⟩
  have hallow : allowed = allowedForA (finset256ToBits A) := beq_iff_eq.mp hallow_eq
  subst hallow
  set Uset : Finset (Fin 256) := A.filter (fun m => (nbrBitset 8 m.val &&& finset256ToBits A) = nbrBitset 8 m.val)
  have hallow_bits : allowedForA (finset256ToBits A) = finset256ToBits Uset := allowedForA_eq_bits A
  have hC_sub_U : C ⊆ Uset := fun m hm => mem_filter.mpr ⟨hCA hm, hCnbr m hm⟩
  have hC_in_out : finset256ToBits C ∈ outC := by
    by_cases hc0 : c = 0
    · have hCe : C = ∅ := card_eq_zero.mp hc0
      have hc0b : (c == 0) = true := beq_iff_eq.mpr hc0
      rw [if_pos hc0b, List.contains_eq_mem] at hC_chk
      rw [hCe]; simpa [finset256ToBits] using hC_chk
    · have hc0b : (c == 0) = false := beq_false_of_ne hc0
      rw [if_neg (by simp [hc0b])] at hC_chk
      have hC_ne : C.Nonempty := card_pos.mp (by omega)
      have h0C : (0 : Fin 256) ∈ C := by
        obtain ⟨b, hb⟩ := hC_ne
        apply hC_id 0 b _ hb
        rw [domLE8_iff]; intro j
        have : suffixCount8 0 j.val = 0 := by unfold suffixCount8; rw [card_eq_zero, filter_eq_empty_iff]; intro k _; simp
        change suffixCount8 0 j.val ≤ suffixCount8 b.val j.val; rw [this]; exact Nat.zero_le _
      have h0U : (0 : Fin 256) ∈ Uset := hC_sub_U h0C
      have htb0 : Nat.testBit (finset256ToBits Uset) 0 = true := by
        have := testBit_finset256ToBits Uset 0; simpa [h0U] using this
      have hUge : c ≤ Uset.card := card_le_card hC_sub_U
      have hpop : popBits 32 (finset256ToBits Uset) = Uset.card := popBits_finset256ToBits Uset
      rw [hallow_bits] at hC_chk
      have hcond2 : (!(Nat.testBit (finset256ToBits Uset) 0) || decide (popBits 32 (finset256ToBits Uset) < c)) = false := by
        rw [htb0, hpop, decide_eq_false (by omega)]; rfl
      rw [hcond2] at hC_chk
      simp only [Bool.false_eq_true, ↓reduceIte] at hC_chk
      have hxor : finset256ToBits Uset ^^^ 1 = finset256ToBits (Uset.erase 0) := by
        rw [← finset256ToBits_singleton0, ← finset256ToBits_sdiff_of_subset (by simpa using h0U),
            Finset.sdiff_singleton_eq_erase]
      rw [hxor, ← finset256ToBits_singleton0] at hC_chk
      exact checkIdealTree_sound tC {0} (Uset.erase 0) C (c - 1) 0 (a - 9) outC
        (by simp) (by simp) (by simpa using h0C)
        (by intro x hx; by_cases hx0 : x = 0; simp [hx0]; simp [hx0, hC_sub_U hx])
        (by simp; omega) (by simp) (hcostC hC_ne) hC_id hC_chk
  have hmem_st := List.all_eq_true.mp hOut_chk (finset256ToBits C) hC_in_out
  rw [List.contains_eq_mem, decide_eq_true_eq, nbr8OfBitsetFast_eq] at hmem_st
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem_st
  have hsz : idx < stArr.size := by simpa using hidx_lt
  refine ⟨idx, hsz, ?_⟩
  have hget : stArr[idx]! = (finset256ToBits A ||| (finset256ToBits C <<< 256),
      nbr8OfBitset (finset256ToBits A) ||| (finset256ToBits A <<< 256)) := by
    rw [Array.getElem!_eq_getD, Array.getD, dif_pos hsz]
    simpa using hidx_eq
  rw [hget]
  exact hreal


/-- Master root-enumeration theorem: for any `SepTuple` `T` (assuming Borwein–Mossinghoff),
    every one of the 16 critical cuts `c : Fin 16` realizes some state in `rootStates[c]`. -/
theorem root_cut_realized
    (hBM : ∀ a : Fin 9 → ℕ, (∀ i, 0 < a i) → (∀ i, a i ≤ 152) →
      ∃ S T : Finset (Fin 9), S ≠ T ∧ S.sum a = T.sum a)
    (T : SepTuple) (c : Fin 16) :
    ∃ idx < (rootStates[c.val]!).size,
      realizes T Kcuts[c.val]! ((rootStates[c.val]!)[idx]!).1 ((rootStates[c.val]!)[idx]!).2 := by
  fin_cases c
  · have hchk := verifyCut_0_ok; unfold verifyCut_0 at hchk; rw [Bool.and_eq_true] at hchk
    refine cut_realized_of_verify hBM T 158 (by omega) (by omega) (by omega) (by omega)
      rootStates_0 cutCheckData_0
      (fun a => match a with | 114 => idealsA_114 | 115 => idealsA_115 | 116 => idealsA_116 | _ => []) ?_ hchk.1 hchk.2
    intro c a A hmem hne hcard hcost hid
    have hca : (cutCheckData_0.map (fun d => (d.1, d.2.1))).all (fun p => (p.1 == 42 && p.2 == 116) || (p.1 == 43 && p.2 == 115) || (p.1 == 44 && p.2 == 114)) = true := by decide
    have hpair := List.all_eq_true.mp hca (c, a) hmem
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpair
    rcases hpair with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_116
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_115
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_114
  · have hchk := verifyCut_1_ok; unfold verifyCut_1 at hchk; rw [Bool.and_eq_true] at hchk
    refine cut_realized_of_verify hBM T 159 (by omega) (by omega) (by omega) (by omega)
      rootStates_1 cutCheckData_1
      (fun a => match a with | 115 => idealsA_115 | 116 => idealsA_116 | 117 => idealsA_117 | _ => []) ?_ hchk.1 hchk.2
    intro c a A hmem hne hcard hcost hid
    have hca : (cutCheckData_1.map (fun d => (d.1, d.2.1))).all (fun p => (p.1 == 42 && p.2 == 117) || (p.1 == 43 && p.2 == 116) || (p.1 == 44 && p.2 == 115)) = true := by decide
    have hpair := List.all_eq_true.mp hca (c, a) hmem
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpair
    rcases hpair with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_117
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_116
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_115
  · have hchk := verifyCut_2_ok; unfold verifyCut_2 at hchk; rw [Bool.and_eq_true] at hchk
    refine cut_realized_of_verify hBM T 161 (by omega) (by omega) (by omega) (by omega)
      rootStates_2 cutCheckData_2
      (fun a => match a with | 116 => idealsA_116 | 117 => idealsA_117 | 118 => idealsA_118 | _ => []) ?_ hchk.1 hchk.2
    intro c a A hmem hne hcard hcost hid
    have hca : (cutCheckData_2.map (fun d => (d.1, d.2.1))).all (fun p => (p.1 == 43 && p.2 == 118) || (p.1 == 44 && p.2 == 117) || (p.1 == 45 && p.2 == 116)) = true := by decide
    have hpair := List.all_eq_true.mp hca (c, a) hmem
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpair
    rcases hpair with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_118
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_117
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_116
  · have hchk := verifyCut_3_ok; unfold verifyCut_3 at hchk; rw [Bool.and_eq_true] at hchk
    refine cut_realized_of_verify hBM T 162 (by omega) (by omega) (by omega) (by omega)
      rootStates_3 cutCheckData_3
      (fun a => match a with | 117 => idealsA_117 | 118 => idealsA_118 | _ => []) ?_ hchk.1 hchk.2
    intro c a A hmem hne hcard hcost hid
    have hca : (cutCheckData_3.map (fun d => (d.1, d.2.1))).all (fun p => (p.1 == 44 && p.2 == 118) || (p.1 == 45 && p.2 == 117)) = true := by decide
    have hpair := List.all_eq_true.mp hca (c, a) hmem
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpair
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_118
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_117
  · have hchk := verifyCut_4_ok; unfold verifyCut_4 at hchk; rw [allowedForA_1_eq, Bool.and_eq_true] at hchk
    refine cut_realized_of_verify hBM T 168 (by omega) (by omega) (by omega) (by omega)
      rootStates_4 cutCheckData_4
      (fun a => match a with | 120 => idealsA_120 | 121 => idealsA_121 | 122 => idealsA_122 | _ => []) ?_ hchk.1 hchk.2
    intro c a A hmem hne hcard hcost hid
    have hca : (cutCheckData_4.map (fun d => (d.1, d.2.1))).all (fun p => (p.1 == 46 && p.2 == 122) || (p.1 == 47 && p.2 == 121) || (p.1 == 48 && p.2 == 120)) = true := by decide
    have hpair := List.all_eq_true.mp hca (c, a) hmem
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpair
    rcases hpair with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_122
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_121
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_120
  · have hchk := verifyCut_5_ok; unfold verifyCut_5 at hchk; rw [allowedForA_1_eq, Bool.and_eq_true] at hchk
    refine cut_realized_of_verify hBM T 169 (by omega) (by omega) (by omega) (by omega)
      rootStates_5 cutCheckData_5
      (fun a => match a with | 121 => idealsA_121 | 122 => idealsA_122 | 123 => idealsA_123 | _ => []) ?_ hchk.1 hchk.2
    intro c a A hmem hne hcard hcost hid
    have hca : (cutCheckData_5.map (fun d => (d.1, d.2.1))).all (fun p => (p.1 == 46 && p.2 == 123) || (p.1 == 47 && p.2 == 122) || (p.1 == 48 && p.2 == 121)) = true := by decide
    have hpair := List.all_eq_true.mp hca (c, a) hmem
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpair
    rcases hpair with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_123
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_122
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_121
  · have hchk := verifyCut_6_ok; unfold verifyCut_6 at hchk; rw [allowedForA_1_eq, Bool.and_eq_true] at hchk
    refine cut_realized_of_verify hBM T 171 (by omega) (by omega) (by omega) (by omega)
      rootStates_6 cutCheckData_6
      (fun a => match a with | 122 => idealsA_122 | 123 => idealsA_123 | 124 => idealsA_124 | _ => []) ?_ hchk.1 hchk.2
    intro c a A hmem hne hcard hcost hid
    have hca : (cutCheckData_6.map (fun d => (d.1, d.2.1))).all (fun p => (p.1 == 47 && p.2 == 124) || (p.1 == 48 && p.2 == 123) || (p.1 == 49 && p.2 == 122)) = true := by decide
    have hpair := List.all_eq_true.mp hca (c, a) hmem
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpair
    rcases hpair with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_124
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_123
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_122
  · have hchk := verifyCut_7_ok; unfold verifyCut_7 at hchk; rw [allowedForA_1_eq, Bool.and_eq_true] at hchk
    refine cut_realized_of_verify hBM T 172 (by omega) (by omega) (by omega) (by omega)
      rootStates_7 cutCheckData_7
      (fun a => match a with | 123 => idealsA_123 | 124 => idealsA_124 | 125 => idealsA_125 | _ => []) ?_ hchk.1 hchk.2
    intro c a A hmem hne hcard hcost hid
    have hca : (cutCheckData_7.map (fun d => (d.1, d.2.1))).all (fun p => (p.1 == 47 && p.2 == 125) || (p.1 == 48 && p.2 == 124) || (p.1 == 49 && p.2 == 123)) = true := by decide
    have hpair := List.all_eq_true.mp hca (c, a) hmem
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpair
    rcases hpair with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_125
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_124
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_123
  · have hchk := verifyCut_8_ok; unfold verifyCut_8 at hchk; rw [allowedForA_2_eq, Bool.and_eq_true] at hchk
    refine cut_realized_of_verify hBM T 193 (by omega) (by omega) (by omega) (by omega)
      rootStates_8 cutCheckData_8
      (fun a => match a with | 134 => idealsA_134 | 135 => idealsA_135 | 136 => idealsA_136 | _ => []) ?_ hchk.1 hchk.2
    intro c a A hmem hne hcard hcost hid
    have hca : (cutCheckData_8.map (fun d => (d.1, d.2.1))).all (fun p => (p.1 == 57 && p.2 == 136) || (p.1 == 58 && p.2 == 135) || (p.1 == 59 && p.2 == 134)) = true := by decide
    have hpair := List.all_eq_true.mp hca (c, a) hmem
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpair
    rcases hpair with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_136
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_135
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_134
  · have hchk := verifyCut_9_ok; unfold verifyCut_9 at hchk; rw [allowedForA_2_eq, Bool.and_eq_true] at hchk
    refine cut_realized_of_verify hBM T 194 (by omega) (by omega) (by omega) (by omega)
      rootStates_9 cutCheckData_9
      (fun a => match a with | 135 => idealsA_135 | 136 => idealsA_136 | 137 => idealsA_137 | _ => []) ?_ hchk.1 hchk.2
    intro c a A hmem hne hcard hcost hid
    have hca : (cutCheckData_9.map (fun d => (d.1, d.2.1))).all (fun p => (p.1 == 57 && p.2 == 137) || (p.1 == 58 && p.2 == 136) || (p.1 == 59 && p.2 == 135)) = true := by decide
    have hpair := List.all_eq_true.mp hca (c, a) hmem
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpair
    rcases hpair with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_137
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_136
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_135
  · have hchk := verifyCut_10_ok; unfold verifyCut_10 at hchk; rw [allowedForA_2_eq, Bool.and_eq_true] at hchk
    refine cut_realized_of_verify hBM T 196 (by omega) (by omega) (by omega) (by omega)
      rootStates_10 cutCheckData_10
      (fun a => match a with | 136 => idealsA_136 | 137 => idealsA_137 | 138 => idealsA_138 | _ => []) ?_ hchk.1 hchk.2
    intro c a A hmem hne hcard hcost hid
    have hca : (cutCheckData_10.map (fun d => (d.1, d.2.1))).all (fun p => (p.1 == 58 && p.2 == 138) || (p.1 == 59 && p.2 == 137) || (p.1 == 60 && p.2 == 136)) = true := by decide
    have hpair := List.all_eq_true.mp hca (c, a) hmem
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpair
    rcases hpair with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_138
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_137
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_136
  · have hchk := verifyCut_11_ok; unfold verifyCut_11 at hchk; rw [allowedForA_2_eq, Bool.and_eq_true] at hchk
    refine cut_realized_of_verify hBM T 197 (by omega) (by omega) (by omega) (by omega)
      rootStates_11 cutCheckData_11
      (fun a => match a with | 137 => idealsA_137 | 138 => idealsA_138 | _ => []) ?_ hchk.1 hchk.2
    intro c a A hmem hne hcard hcost hid
    have hca : (cutCheckData_11.map (fun d => (d.1, d.2.1))).all (fun p => (p.1 == 59 && p.2 == 138) || (p.1 == 60 && p.2 == 137)) = true := by decide
    have hpair := List.all_eq_true.mp hca (c, a) hmem
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpair
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_138
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_137
  · have hchk := verifyCut_12_ok; unfold verifyCut_12 at hchk; rw [allowedForA_3_eq, Bool.and_eq_true] at hchk
    refine cut_realized_of_verify hBM T 203 (by omega) (by omega) (by omega) (by omega)
      rootStates_12 cutCheckData_12
      (fun a => match a with | 140 => idealsA_140 | 141 => idealsA_141 | 142 => idealsA_142 | _ => []) ?_ hchk.1 hchk.2
    intro c a A hmem hne hcard hcost hid
    have hca : (cutCheckData_12.map (fun d => (d.1, d.2.1))).all (fun p => (p.1 == 61 && p.2 == 142) || (p.1 == 62 && p.2 == 141) || (p.1 == 63 && p.2 == 140)) = true := by decide
    have hpair := List.all_eq_true.mp hca (c, a) hmem
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpair
    rcases hpair with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_142
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_141
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_140
  · have hchk := verifyCut_13_ok; unfold verifyCut_13 at hchk; rw [allowedForA_3_eq, Bool.and_eq_true] at hchk
    refine cut_realized_of_verify hBM T 204 (by omega) (by omega) (by omega) (by omega)
      rootStates_13 cutCheckData_13
      (fun a => match a with | 141 => idealsA_141 | 142 => idealsA_142 | 143 => idealsA_143 | _ => []) ?_ hchk.1 hchk.2
    intro c a A hmem hne hcard hcost hid
    have hca : (cutCheckData_13.map (fun d => (d.1, d.2.1))).all (fun p => (p.1 == 61 && p.2 == 143) || (p.1 == 62 && p.2 == 142) || (p.1 == 63 && p.2 == 141)) = true := by decide
    have hpair := List.all_eq_true.mp hca (c, a) hmem
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpair
    rcases hpair with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_143
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_142
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_141
  · have hchk := verifyCut_14_ok; unfold verifyCut_14 at hchk; rw [allowedForA_3_eq, Bool.and_eq_true] at hchk
    refine cut_realized_of_verify hBM T 206 (by omega) (by omega) (by omega) (by omega)
      rootStates_14 cutCheckData_14
      (fun a => match a with | 142 => idealsA_142 | 143 => idealsA_143 | 144 => idealsA_144 | _ => []) ?_ hchk.1 hchk.2
    intro c a A hmem hne hcard hcost hid
    have hca : (cutCheckData_14.map (fun d => (d.1, d.2.1))).all (fun p => (p.1 == 62 && p.2 == 144) || (p.1 == 63 && p.2 == 143) || (p.1 == 64 && p.2 == 142)) = true := by decide
    have hpair := List.all_eq_true.mp hca (c, a) hmem
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpair
    rcases hpair with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_144
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_143
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_142
  · have hchk := verifyCut_15_ok; unfold verifyCut_15 at hchk; rw [allowedForA_3_eq, Bool.and_eq_true] at hchk
    refine cut_realized_of_verify hBM T 207 (by omega) (by omega) (by omega) (by omega)
      rootStates_15 cutCheckData_15
      (fun a => match a with | 143 => idealsA_143 | 144 => idealsA_144 | 145 => idealsA_145 | _ => []) ?_ hchk.1 hchk.2
    intro c a A hmem hne hcard hcost hid
    have hca : (cutCheckData_15.map (fun d => (d.1, d.2.1))).all (fun p => (p.1 == 62 && p.2 == 145) || (p.1 == 63 && p.2 == 144) || (p.1 == 64 && p.2 == 143)) = true := by decide
    have hpair := List.all_eq_true.mp hca (c, a) hmem
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpair
    rcases hpair with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_145
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_144
    · exact idealA_mem_of_check A hne hcard (by omega) hid checkA_143

end SubsetSums153
