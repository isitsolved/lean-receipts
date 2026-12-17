import MergeNodup
open Finset
namespace H17Proof

inductive Tree17 where
  | small
  | pure6 (a b c d e f : Class)
  | split (v : Class) (yes no : Tree17)

def checkTree17 : List Class → List Class → Tree17 → Bool
  | fixed, avail, .small => decide (fixed.length + avail.length < 17)
  | fixed, _, .pure6 a b c d e f =>
    fixed.contains a && fixed.contains b && fixed.contains c &&
    fixed.contains d && fixed.contains e && fixed.contains f &&
    fastPure6 a b c d e f
  | fixed, avail, .split v yes no =>
    avail.contains v &&
    checkTree17 (v :: fixed) (avail.erase v) yes &&
    checkTree17 fixed (avail.erase v) no

theorem checkTree17_sound (t : Tree17) (fixed avail : List Class)
    (ok : checkTree17 fixed avail t = true)
    (A : Finset ℕ) (u : ℤ)
    (hcard : 17 ≤ (occupied (multiplicity A u)).card)
    (hfix : ∀ i ∈ fixed, i ∈ occupied (multiplicity A u))
    (hcov : ∀ i ∈ occupied (multiplicity A u), i ∈ fixed ∨ i ∈ avail) : Goal A := by
  induction t generalizing fixed avail with
  | small =>
    have hlt : fixed.length + avail.length < 17 := of_decide_eq_true ok
    have hsub : occupied (multiplicity A u) ⊆ fixed.toFinset ∪ avail.toFinset := by
      intro i hi
      rcases hcov i hi with hf | ha
      · exact mem_union_left _ (List.mem_toFinset.mpr hf)
      · exact mem_union_right _ (List.mem_toFinset.mpr ha)
    have hb : (occupied (multiplicity A u)).card ≤ fixed.length + avail.length :=
      (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add (List.toFinset_card_le fixed) (List.toFinset_card_le avail)))
    omega
  | pure6 a b c d e f =>
    simp only [checkTree17, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩, hf⟩, hfast⟩ := ok
    exact applyPure6 (mem_filter.mp (hfix a ha)).2 (mem_filter.mp (hfix b hb)).2
      (mem_filter.mp (hfix c hc)).2 (mem_filter.mp (hfix d hd)).2
      (mem_filter.mp (hfix e he)).2 (mem_filter.mp (hfix f hf)).2 hfast
  | split v yes no ihy ihn =>
    simp only [checkTree17, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at ok
    obtain ⟨⟨hv, hy⟩, hn⟩ := ok
    by_cases hvs : v ∈ occupied (multiplicity A u)
    · apply ihy (v :: fixed) (avail.erase v) hy
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi'
        · exact hvs
        · exact hfix i hi'
      · intro i hi
        by_cases e : i = v
        · exact Or.inl (e ▸ List.mem_cons_self)
        · rcases hcov i hi with hf | ha
          · exact Or.inl (List.mem_cons_of_mem _ hf)
          · exact Or.inr (List.mem_erase_of_ne e |>.mpr ha)
    · apply ihn fixed (avail.erase v) hn hfix
      intro i hi
      rcases hcov i hi with hf | ha
      · exact Or.inl hf
      · have ne : i ≠ v := fun e => hvs (e ▸ hi)
        exact Or.inr (List.mem_erase_of_ne ne |>.mpr ha)

def mul5 (i : Class) : Class :=
  let x := (5 * (2 * i.val + 1)) % 128
  if h : x < 64 then ⟨(x - 1) / 2, by omega⟩
  else ⟨(127 - x) / 2, by omega⟩

def orb5 : ℕ → Class
  | 0 => 0
  | n + 1 => mul5 (orb5 n)

lemma orb5_surj : ∀ c : Class, ∃ k : Fin 32, orb5 k.val = c := by
  decide +kernel

lemma mul5_rep (i : Class) :
    (5 * representative i) % 128 = representative (mul5 i) ∨
    (5 * representative i) % 128 = 128 - representative (mul5 i) := by
  revert i
  decide +kernel

lemma exists_pair_mul5 (S : Finset Class) (h : 17 ≤ S.card) :
    ∃ i ∈ S, mul5 i ∈ S := by
  by_contra hno
  push_neg at hno
  -- Partition Fin 32 into 16 pairs {orb5 (2*j), orb5 (2*j+1)}
  let pairs : Finset (Fin 16) := univ
  have hcard_le : S.card ≤ ∑ j ∈ pairs, (S.filter (fun c => c = orb5 (2 * j.val) ∨ c = orb5 (2 * j.val + 1))).card := by
    have hcov : S ⊆ pairs.biUnion (fun j => S.filter (fun c => c = orb5 (2 * j.val) ∨ c = orb5 (2 * j.val + 1))) := by
      intro c hc
      obtain ⟨k, rfl⟩ := orb5_surj c
      refine mem_biUnion.mpr ⟨⟨k.val / 2, by omega⟩, mem_univ _, mem_filter.mpr ⟨hc, ?_⟩⟩
      by_cases he : k.val % 2 = 0
      · left; congr 1; dsimp; omega
      · right; congr 1; dsimp; omega
    exact (card_le_card hcov).trans card_biUnion_le
  have hle1 : ∀ j ∈ pairs, (S.filter (fun c => c = orb5 (2 * j.val) ∨ c = orb5 (2 * j.val + 1))).card ≤ 1 := by
    intro j _
    by_contra hgt
    have h2 : 1 < (S.filter (fun c => c = orb5 (2 * j.val) ∨ c = orb5 (2 * j.val + 1))).card := Nat.lt_of_not_le hgt
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp h2
    obtain ⟨hxS, hx1 | hx2⟩ := mem_filter.mp hx <;> obtain ⟨hyS, hy1 | hy2⟩ := mem_filter.mp hy
    · exact hxy (hx1.trans hy1.symm)
    · rw [hy2] at hyS; exact hno _ (hx1 ▸ hxS) hyS
    · rw [hx2] at hxS; exact hno _ (hy1 ▸ hyS) hxS
    · exact hxy (hx2.trans hy2.symm)
  have hsum : (∑ j ∈ pairs, (S.filter (fun c => c = orb5 (2 * j.val) ∨ c = orb5 (2 * j.val + 1))).card) ≤ 16 := by
    calc _ ≤ ∑ _j ∈ pairs, 1 := sum_le_sum hle1
      _ = 16 := by simp [pairs]
  omega

theorem normalize_mul5 (A : Finset ℕ) (odd : ∀ a ∈ A, 0 < a ∧ a % 2 = 1)
    (h17 : 17 ≤ (support A 1).card) :
    ∃ u : ℤ, 0 ∈ occupied (multiplicity A u) ∧ 2 ∈ occupied (multiplicity A u) ∧
      17 ≤ (occupied (multiplicity A u)).card := by
  -- First get occupied (multiplicity A 1).card ≥ 17
  have hrange1 : ∀ r ∈ support A 1, 1 ≤ r ∧ r ≤ 63 ∧ r % 2 = 1 := by
    intro r hr
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hr
    have ho := (odd a ha).2
    unfold residue liftOdd
    split <;> omega
  have him1 : (occupied (multiplicity A 1)).image representative = support A 1 := by
    ext r
    constructor
    · intro hr
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hr
      exact (positive_iff_support i).mp (mem_filter.mp hi).2
    · intro hr
      obtain ⟨l, b, o⟩ := hrange1 r hr
      obtain ⟨i, rfl⟩ := rep_exists r l b o
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, (positive_iff_support i).mpr hr⟩, rfl⟩
  have hc1 : (occupied (multiplicity A 1)).card = (support A 1).card := by
    rw [← him1, card_image_of_injective _ rep_injective]
  obtain ⟨i, hi, h5i⟩ := exists_pair_mul5 (occupied (multiplicity A 1)) (by omega)
  have hri : representative i ∈ support A 1 := (positive_iff_support i).mp (mem_filter.mp hi).2
  have hr5 : representative (mul5 i) ∈ support A 1 := (positive_iff_support (mul5 i)).mp (mem_filter.mp h5i).2
  obtain ⟨a, ha, ea⟩ := mem_image.mp hri
  obtain ⟨b, hb, eb⟩ := mem_image.mp hr5
  obtain ⟨u, hu, eua, _, hrng⟩ := normalize A (fun x hx => (odd x hx).2) a ha
  refine ⟨u, ?_, ?_, ?_⟩
  · exact mem_filter.mpr ⟨mem_univ _, (positive_iff_support 0).mpr (mem_image.mpr ⟨a, ha, eua⟩)⟩
  · -- Show residue u b = 5 = representative 2
    have hres_b : residue u b = 5 := by
      have ha_mod : (a : ℤ) % 128 = representative i ∨ (a : ℤ) % 128 = 128 - representative i := by
        unfold residue liftOdd at ea
        split at ea <;> omega
      have hb_mod : (b : ℤ) % 128 = representative (mul5 i) ∨ (b : ℤ) % 128 = 128 - representative (mul5 i) := by
        unfold residue liftOdd at eb
        split at eb <;> omega
      have mul_mod_r (x y : ℤ) : (x * (y % 128)) % 128 = (x * y) % 128 := by
        rw [Int.mul_emod x (y % 128), Int.emod_emod, ← Int.mul_emod]
      have h5 := mul5_rep i
      have hba : (b : ℤ) % 128 = (5 * (a : ℤ)) % 128 ∨ (b : ℤ) % 128 = (-(5 * (a : ℤ))) % 128 := by
        have h5a : (5 * (a : ℤ)) % 128 = (5 * ((a : ℤ) % 128)) % 128 := (mul_mod_r 5 a).symm
        rcases ha_mod with h1 | h1 <;> rcases hb_mod with h2 | h2 <;> rcases h5 with h3 | h3 <;> omega
      have hua : (u * (a : ℤ)) % 128 = 1 ∨ (u * (a : ℤ)) % 128 = 127 := by
        unfold liftOdd at eua
        split at eua <;> omega
      have hub : (u * (b : ℤ)) % 128 = 5 ∨ (u * (b : ℤ)) % 128 = 123 := by
        rw [← mul_mod_r u b]
        rcases hba with h1 | h1
        · rw [h1, mul_mod_r]
          have : u * (5 * (a : ℤ)) = 5 * (u * (a : ℤ)) := by ring
          rw [this, ← mul_mod_r 5 (u * a)]
          rcases hua with h2 | h2 <;> rw [h2] <;> decide
        · rw [h1, mul_mod_r]
          have : u * (-(5 * (a : ℤ))) = (-5) * (u * (a : ℤ)) := by ring
          rw [this, ← mul_mod_r (-5) (u * a)]
          rcases hua with h2 | h2 <;> rw [h2] <;> decide
      unfold residue liftOdd
      split <;> rcases hub with h1 | h1 <;> omega
    exact mem_filter.mpr ⟨mem_univ _, (positive_iff_support 2).mpr (mem_image.mpr ⟨b, hb, hres_b⟩)⟩
  · have hrangeu : ∀ r ∈ support A u, 1 ≤ r ∧ r ≤ 63 ∧ r % 2 = 1 := by
      intro r hr
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
      have := hrng x hx
      unfold residue
      omega
    have himu : (occupied (multiplicity A u)).image representative = support A u := by
      ext r
      constructor
      · intro hr
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hr
        exact (positive_iff_support j).mp (mem_filter.mp hj).2
      · intro hr
        obtain ⟨l, b, o⟩ := hrangeu r hr
        obtain ⟨j, rfl⟩ := rep_exists r l b o
        exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, (positive_iff_support j).mpr hr⟩, rfl⟩
    have hcu : (occupied (multiplicity A u)).card = (support A u).card := by
      rw [← himu, card_image_of_injective _ rep_injective]
    rw [hcu, support_card A u hu]
    exact h17

def initAvail17 : List Class := (List.finRange 32).filter (fun c => c != 0 && c != 2)

theorem H17_of_tree17 (t : Tree17) (ok : checkTree17 [0, 2] initAvail17 t = true)
    (A : Finset ℕ) (odd : ∀ a ∈ A, 0 < a ∧ a % 2 = 1)
    (h17 : 17 ≤ (support A 1).card) : Goal A := by
  obtain ⟨u, h0, h2, hcard⟩ := normalize_mul5 A odd h17
  apply checkTree17_sound t [0, 2] initAvail17 ok A u hcard
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact h0
    · exact h2
  · intro i _
    by_cases h0' : i = 0
    · exact Or.inl (by simp [h0'])
    · by_cases h2' : i = 2
      · exact Or.inl (by simp [h2'])
      · right
        simp [initAvail17, h0', h2']

#print axioms H17_of_tree17
end H17Proof
