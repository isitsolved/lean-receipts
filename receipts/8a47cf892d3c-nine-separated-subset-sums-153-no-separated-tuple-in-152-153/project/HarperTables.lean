import SubsetSumCore
import Harper

open Finset BigOperators

namespace SubsetSums153

/-! ### Bitmask-level Harper tables for Q_8 and Q_9 -/

/-- Popcount of a `Nat` up to 9 bits. -/
def pop9 (x : Nat) : Nat :=
  (x &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1) + ((x >>> 3) &&& 1) +
  ((x >>> 4) &&& 1) + ((x >>> 5) &&& 1) + ((x >>> 6) &&& 1) + ((x >>> 7) &&& 1) +
  ((x >>> 8) &&& 1)

/-- Popcount of an arbitrary `Nat` bitset (up to `8 * fuel` bits). -/
def popBits : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    if n == 0 then 0
    else
      let b := n &&& 255
      ((b &&& 1) + ((b >>> 1) &&& 1) + ((b >>> 2) &&& 1) + ((b >>> 3) &&& 1) +
       ((b >>> 4) &&& 1) + ((b >>> 5) &&& 1) + ((b >>> 6) &&& 1) + ((b >>> 7) &&& 1)) +
      popBits fuel (n >>> 8)

/-- Closed Hamming-1 neighborhood of a mask `m < 2^n` as a bitset `Nat`. -/
def nbrBitset (n : Nat) (m : Nat) : Nat :=
  (List.range n).foldl (fun acc i => acc ||| (1 <<< (m ^^^ (1 <<< i)))) (1 <<< m)

/-- Simplicial-lex key of a mask `m < 2^n`: smaller `(popcount, revCompl)` comes first! -/
def revBits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, m => ((m &&& 1) <<< n) ||| revBits n (m >>> 1)

def simpKey (n m : Nat) : Nat :=
  pop9 m * (1 <<< n) + ((1 <<< n) - 1 - revBits n m)

/-- Mask-to-Finset bijection for arbitrary `n`. -/
def maskToSet (n : Nat) (m : Fin (2 ^ n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => Nat.testBit m.val i.val)

lemma maskToSet_injective (n : Nat) : Function.Injective (maskToSet n) := by
  intro a b hab
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have hmem : (⟨i, hi⟩ : Fin n) ∈ maskToSet n a ↔ (⟨i, hi⟩ : Fin n) ∈ maskToSet n b := by rw [hab]
    simpa [maskToSet] using hmem
  · have ha := Nat.testBit_lt_two_pow (lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : n ≤ i)))
    have hb := Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : n ≤ i)))
    rw [ha, hb]

lemma maskToSet_surjective (n : Nat) : Function.Surjective (maskToSet n) := by
  intro S
  have hlt : ∑ i ∈ S, 2 ^ i.val < 2 ^ n := by
    have hsum_all : ∀ k : Nat, ∑ i : Fin k, 2 ^ i.val = 2 ^ k - 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Fin.sum_univ_castSucc]
        have h1 : ∑ i : Fin k, 2 ^ i.castSucc.val = 2 ^ k - 1 := ih
        rw [h1]
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        simp only [Fin.val_last]; omega
    have hle : ∑ i ∈ S, 2 ^ i.val ≤ ∑ i : Fin n, 2 ^ i.val :=
      Finset.sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => Nat.zero_le _)
    have hsum := hsum_all n
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  refine ⟨⟨∑ i ∈ S, 2 ^ i.val, hlt⟩, ?_⟩
  ext j
  simp only [maskToSet, mem_filter, mem_univ, true_and]
  have htb : ∀ (U : Finset (Fin n)) (j : Fin n),
      Nat.testBit (∑ i ∈ U, 2 ^ i.val) j.val = decide (j ∈ U) := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro j; simp
    | @insert a s ha ih =>
      intro j
      rw [sum_insert ha, add_comm]
      have hfalse : Nat.testBit (∑ i ∈ s, 2 ^ i.val) a.val = false := by rw [ih a]; simp [ha]
      rw [testBit_add_two_pow_of_false _ a.val j.val hfalse, ih j]
      by_cases hja : j = a
      · subst hja; simp
      · have hne : j.val ≠ a.val := fun h => hja (Fin.ext h)
        simp [hja, hne]
  rw [htb S j]; simp

def insertBy (le : Nat → Nat → Bool) (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insertBy le x ys

def sortBy (le : Nat → Nat → Bool) : List Nat → List Nat
  | [] => []
  | x :: xs => insertBy le x (sortBy le xs)

/-- Compute the closed neighborhood cardinality of `initSeg n k` for all `k = 0..2^n` via sorted mask list. -/
def harperOrder (n : Nat) : List Nat :=
  sortBy (fun a b => decide (simpKey n a ≤ simpKey n b)) (List.range (1 <<< n))

def harperNbrSizes (n : Nat) : Array Nat :=
  let ord := harperOrder n
  let rec go (xs : List Nat) (acc : Nat) (out : Array Nat) : Array Nat :=
    match xs with
    | [] => out
    | m :: rest =>
      let acc' := acc ||| nbrBitset n m
      go rest acc' (out.push (popBits (1 <<< (n - 3)) acc'))
  go ord 0 #[0]

/-- Exact Harper lower bound table for `Q_8` (indices `0..256`). -/
def harper8Table : Array Nat := harperNbrSizes 8

/-- Exact Harper lower bound table for `Q_9` (indices `0..512`). -/
def harper9Table : Array Nat := harperNbrSizes 9

lemma testBit_revBits : ∀ (n m i : Nat), i < n →
    Nat.testBit (revBits n m) i = Nat.testBit m (n - 1 - i)
  | 0, _, _, hi => by omega
  | n + 1, m, i, hi => by
    unfold revBits
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hin : i = n
    · rw [hin]
      have hsub : n + 1 - 1 - n = 0 := by omega
      have hhi : revBits n (m >>> 1) < 2 ^ n := by
        have hlt : ∀ k x, revBits k x < 2 ^ k := by
          intro k
          induction k with
          | zero => intro x; simp [revBits]
          | succ k ih =>
            intro x; unfold revBits
            have h1 : (x &&& 1) <<< k < 2 ^ (k + 1) := by
              rw [Nat.shiftLeft_eq]
              have : x &&& 1 ≤ 1 := by rw [Nat.and_one_is_mod]; omega
              have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
              have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
              nlinarith
            have h2 := ih (x >>> 1)
            exact Nat.or_lt_two_pow h1 (lt_trans h2 (Nat.pow_lt_pow_right (by omega) (by omega)))
        exact hlt n (m >>> 1)
      have hfalse : Nat.testBit (revBits n (m >>> 1)) n = false := Nat.testBit_lt_two_pow hhi
      simp only [le_refl, decide_true, Nat.sub_self, hfalse, Bool.or_false, hsub, Bool.true_and]
      rw [Nat.testBit_zero, Nat.testBit_zero, Nat.and_one_is_mod]
      simp
    · have hlt : i < n := by omega
      have hge : ¬ (n ≤ i) := by omega
      simp only [hge, decide_false, Bool.false_and, Bool.false_or]
      rw [testBit_revBits n (m >>> 1) i hlt, Nat.testBit_shiftRight]
      congr 1; omega

lemma revBits_lt_two_pow : ∀ (n m : Nat), revBits n m < 2 ^ n
  | 0, _ => by simp [revBits]
  | n + 1, m => by
    unfold revBits
    have h1 : (m &&& 1) <<< n < 2 ^ (n + 1) := by
      rw [Nat.shiftLeft_eq]
      have : m &&& 1 ≤ 1 := by rw [Nat.and_one_is_mod]; omega
      have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      nlinarith
    have h2 := revBits_lt_two_pow n (m >>> 1)
    exact Nat.or_lt_two_pow h1 (lt_trans h2 (Nat.pow_lt_pow_right (by omega) (by omega)))

lemma pop9_eq_card (n : Nat) (hn : n ≤ 9) (m : Fin (2 ^ n)) :
    pop9 m.val = (maskToSet n m).card := by
  have hm_lt : m.val < 2 ^ 9 := lt_of_lt_of_le m.isLt (Nat.pow_le_pow_right (by omega) hn)
  have hbit : ∀ i : Nat, ((m.val >>> i) &&& 1) = if Nat.testBit m.val i then 1 else 0 := by
    intro i
    rw [Nat.testBit, Nat.and_one_is_mod]
    have : (m.val >>> i) % 2 = 0 ∨ (m.val >>> i) % 2 = 1 := by omega
    rcases this with h | h <;> simp [h]
  have hpop : pop9 m.val = ∑ i : Fin 9, if Nat.testBit m.val i.val then 1 else 0 := by
    unfold pop9
    rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
    simp only [Fin.val_zero, Fin.val_succ]
    have h0 : (m.val &&& 1) = (m.val >>> 0) &&& 1 := by simp
    rw [h0, hbit 0, hbit 1, hbit 2, hbit 3, hbit 4, hbit 5, hbit 6, hbit 7, hbit 8]
    have v1 : (1 : Fin 8).val + 1 = 2 := rfl
    have v2 : (2 : Fin 8).val + 1 = 3 := rfl
    have v3 : (3 : Fin 8).val + 1 = 4 := rfl
    have v4 : (4 : Fin 8).val + 1 = 5 := rfl
    have v5 : (5 : Fin 8).val + 1 = 6 := rfl
    have v6 : (6 : Fin 8).val + 1 = 7 := rfl
    have v7 : (7 : Fin 8).val + 1 = 8 := rfl
    simp only [Nat.zero_add, v1, v2, v3, v4, v5, v6, v7]
    omega
  rw [hpop]
  have hcard : (maskToSet n m).card = ∑ i : Fin n, if Nat.testBit m.val i.val then 1 else 0 := by
    unfold maskToSet
    rw [Finset.card_filter]
  rw [hcard]
  have hzero : ∀ i : Fin 9, n ≤ i.val → Nat.testBit m.val i.val = false := by
    intro i hi
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le m.isLt (Nat.pow_le_pow_right (by omega) hi))
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 9 => i.val < n)]
  have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin 9 => ¬ i.val < n),
      (if Nat.testBit m.val i.val then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hge : n ≤ i.val := by have := (mem_filter.mp hi).2; omega
    simp [hzero i hge]
  rw [h2, add_zero]
  refine Finset.sum_bij (fun i hi => ⟨i.val, (mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j _
    exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hn⟩, mem_filter.mpr ⟨mem_univ _, j.isLt⟩, by ext; rfl⟩
  · intro _ _; rfl

lemma lexLt_iff_revBits_gt (n : Nat) (a b : Fin (2 ^ n)) :
    lexLt (maskToSet n a) (maskToSet n b) ↔ revBits n b.val < revBits n a.val := by
  have hlt_iff : ∀ x y : Nat, x < 2 ^ n → y < 2 ^ n →
      (x < y ↔ ∃ k < n, Nat.testBit y k = true ∧ Nat.testBit x k = false ∧
        ∀ j, k < j → j < n → Nat.testBit x j = Nat.testBit y j) := by
    clear a b
    induction n with
    | zero => intro x y hx hy; simp at hx hy; subst hx; subst hy; simp
    | succ m ih =>
      intro x y hx hy
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      -- Compare highest bit `m` first: `x / 2^m` vs `y / 2^m`!
      have hxbit : Nat.testBit x m = decide (2 ^ m ≤ x) := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
        have hq : x / 2 ^ m < 2 :=
          (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m)).mpr (by linarith : x < 2 * 2 ^ m)
        by_cases hle : 2 ^ m ≤ x
        · have : x / 2 ^ m = 1 := by
            have hge : 1 ≤ x / 2 ^ m := Nat.div_pos hle (Nat.two_pow_pos m)
            omega
          simp [this, hle]
        · have : x / 2 ^ m = 0 := Nat.div_eq_of_lt (by omega)
          simp [this, hle]
      have hybit : Nat.testBit y m = decide (2 ^ m ≤ y) := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
        have hq : y / 2 ^ m < 2 :=
          (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m)).mpr (by linarith : y < 2 * 2 ^ m)
        by_cases hle : 2 ^ m ≤ y
        · have : y / 2 ^ m = 1 := by
            have hge : 1 ≤ y / 2 ^ m := Nat.div_pos hle (Nat.two_pow_pos m)
            omega
          simp [this, hle]
        · have : y / 2 ^ m = 0 := Nat.div_eq_of_lt (by omega)
          simp [this, hle]
      have hmod_tb : ∀ z j, j < m → Nat.testBit (z % 2 ^ m) j = Nat.testBit z j := by
        intro z j hj; rw [Nat.testBit_mod_two_pow]; simp [hj]
      by_cases hxhi : 2 ^ m ≤ x <;> by_cases hyhi : 2 ^ m ≤ y
      · -- Both have bit m = 1: compare x % 2^m and y % 2^m
        have hxeq : x = 2 ^ m + x % 2 ^ m := by
          have := Nat.div_add_mod x (2 ^ m)
          have hq : x / 2 ^ m = 1 := by
            have h1 := Nat.div_pos hxhi (Nat.two_pow_pos m)
            have h2 := Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m) |>.mpr (by linarith : x < 2 * 2 ^ m)
            omega
          rw [hq, mul_one] at this; exact this.symm
        have hyeq : y = 2 ^ m + y % 2 ^ m := by
          have := Nat.div_add_mod y (2 ^ m)
          have hq : y / 2 ^ m = 1 := by
            have h1 := Nat.div_pos hyhi (Nat.two_pow_pos m)
            have h2 := Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m) |>.mpr (by linarith : y < 2 * 2 ^ m)
            omega
          rw [hq, mul_one] at this; exact this.symm
        have hrec := ih (x % 2 ^ m) (y % 2 ^ m) (Nat.mod_lt x (Nat.two_pow_pos m)) (Nat.mod_lt y (Nat.two_pow_pos m))
        constructor
        · intro hxy
          have hltm : x % 2 ^ m < y % 2 ^ m := by omega
          obtain ⟨k, hkm, hyk, hxk, hhi⟩ := hrec.mp hltm
          refine ⟨k, by omega, by rwa [← hmod_tb y k hkm], by rwa [← hmod_tb x k hkm], ?_⟩
          intro j hkj hjm
          by_cases hj : j = m
          · subst hj; rw [hxbit, hybit]; simp [hxhi, hyhi]
          · rw [← hmod_tb x j (by omega), ← hmod_tb y j (by omega)]
            exact hhi j hkj (by omega)
        · rintro ⟨k, hkm, hyk, hxk, hhi⟩
          have hkne : k ≠ m := by
            intro h; subst h; rw [hxbit] at hxk; simp [hxhi] at hxk
          have hklt : k < m := by omega
          have hltm : x % 2 ^ m < y % 2 ^ m := hrec.mpr ⟨k, hklt,
            by rwa [hmod_tb y k hklt], by rwa [hmod_tb x k hklt],
            fun j hkj hjm => by rw [hmod_tb x j hjm, hmod_tb y j hjm]; exact hhi j hkj (by omega)⟩
          omega
      · -- x ≥ 2^m, y < 2^m: x < y is false, and RHS is false (at j = m, bit x = true, bit y = false)
        constructor
        · intro hxy; omega
        · rintro ⟨k, hkm, hyk, hxk, hhi⟩
          by_cases hkeq : k = m
          · subst hkeq; rw [hybit] at hyk; simp [hyhi] at hyk
          · have := hhi m (by omega) (by omega)
            rw [hxbit, hybit] at this; simp [hxhi, hyhi] at this
      · -- x < 2^m, y ≥ 2^m: x < y is true, and k = m witnesses RHS!
        constructor
        · intro _
          refine ⟨m, by omega, ?_, ?_, fun j hj1 hj2 => by omega⟩
          · rw [hybit]; simp [hyhi]
          · rw [hxbit]; simp [hxhi]
        · intro _; omega
      · -- Both < 2^m: recurse directly!
        have hrec := ih x y (by omega) (by omega)
        constructor
        · intro hxy
          obtain ⟨k, hkm, hyk, hxk, hhi⟩ := hrec.mp hxy
          refine ⟨k, by omega, hyk, hxk, ?_⟩
          intro j hkj hjm
          by_cases hj : j = m
          · subst hj; rw [hxbit, hybit]; simp [hxhi, hyhi]
          · exact hhi j hkj (by omega)
        · rintro ⟨k, hkm, hyk, hxk, hhi⟩
          have hkne : k ≠ m := by
            intro h; subst h; rw [hybit] at hyk; simp [hyhi] at hyk
          exact hrec.mpr ⟨k, by omega, hyk, hxk, fun j hkj hjm => hhi j hkj (by omega)⟩
  rw [hlt_iff (revBits n b.val) (revBits n a.val) (revBits_lt_two_pow n b.val) (revBits_lt_two_pow n a.val)]
  unfold lexLt maskToSet
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i, hiA, hiB, hlo⟩
    refine ⟨n - 1 - i.val, by omega, ?_, ?_, ?_⟩
    · rw [testBit_revBits n a.val (n - 1 - i.val) (by omega)]
      have : n - 1 - (n - 1 - i.val) = i.val := by omega
      rw [this]; exact hiA
    · rw [testBit_revBits n b.val (n - 1 - i.val) (by omega)]
      have : n - 1 - (n - 1 - i.val) = i.val := by omega
      rw [this]; exact Bool.eq_false_iff.mpr hiB
    · intro j hj1 hj2
      rw [testBit_revBits n b.val j hj2, testBit_revBits n a.val j hj2]
      have hiff := hlo ⟨n - 1 - j, by omega⟩ (by simp [Fin.lt_def]; omega)
      cases hb : Nat.testBit b.val (n - 1 - j) <;> cases ha : Nat.testBit a.val (n - 1 - j) <;> simp_all
  · rintro ⟨k, hkn, ha, hb, hhi⟩
    refine ⟨⟨n - 1 - k, by omega⟩, ?_, ?_, ?_⟩
    · rw [testBit_revBits n a.val k hkn] at ha; exact ha
    · rw [testBit_revBits n b.val k hkn] at hb; simp [hb]
    · intro j hj
      have hj' : k < n - 1 - j.val := by simp [Fin.lt_def] at hj; omega
      have heq := hhi (n - 1 - j.val) hj' (by omega)
      rw [testBit_revBits n b.val (n - 1 - j.val) (by omega),
          testBit_revBits n a.val (n - 1 - j.val) (by omega)] at heq
      have hsub : n - 1 - (n - 1 - j.val) = j.val := by omega
      rw [hsub] at heq
      simp [heq]

lemma simpLt_iff_simpKey_lt (n : Nat) (hn : n ≤ 9) (a b : Fin (2 ^ n)) :
    simpLt (maskToSet n a) (maskToSet n b) ↔ simpKey n a.val < simpKey n b.val := by
  unfold simpLt simpKey
  rw [← pop9_eq_card n hn a, ← pop9_eq_card n hn b, lexLt_iff_revBits_gt n a b]
  have h1 : 1 <<< n = 2 ^ n := by rw [Nat.shiftLeft_eq, one_mul]
  rw [h1]
  have hra := revBits_lt_two_pow n a.val
  have hrb := revBits_lt_two_pow n b.val
  constructor
  · rintro (h | ⟨heq, hgt⟩)
    · have hle : pop9 a.val + 1 ≤ pop9 b.val := h
      have hmul : (pop9 a.val + 1) * 2 ^ n ≤ pop9 b.val * 2 ^ n := Nat.mul_le_mul_right _ hle
      have : (pop9 a.val + 1) * 2 ^ n = pop9 a.val * 2 ^ n + 2 ^ n := by ring
      omega
    · rw [heq]; omega
  · intro hlt
    by_cases hpc : pop9 a.val = pop9 b.val
    · rw [hpc] at hlt; exact Or.inr ⟨hpc, by omega⟩
    · by_cases hlt' : pop9 a.val < pop9 b.val
      · exact Or.inl hlt'
      · have hgt : pop9 b.val + 1 ≤ pop9 a.val := by omega
        have hmul : (pop9 b.val + 1) * 2 ^ n ≤ pop9 a.val * 2 ^ n := Nat.mul_le_mul_right _ hgt
        have : (pop9 b.val + 1) * 2 ^ n = pop9 b.val * 2 ^ n + 2 ^ n := by ring
        omega

/-- Helper: verify `popBits fuel bs = (Finset.univ.filter (fun m : Fin (2^n) => Nat.testBit bs m.val)).card`. -/
lemma popBits_eq_card (n fuel : Nat) (hfuel : 2 ^ n ≤ 8 * fuel) (bs : Nat) (hbs : bs < 2 ^ (2 ^ n)) :
    popBits fuel bs = (Finset.univ.filter (fun m : Fin (2 ^ n) => Nat.testBit bs m.val)).card := by
  -- Prove for general `M = 8 * fuel` by induction on `fuel`!
  have hgen : ∀ (f x : Nat), x < 2 ^ (8 * f) →
      popBits f x = ((Finset.range (8 * f)).filter (fun i => Nat.testBit x i)).card := by
    intro f
    induction f with
    | zero =>
      intro x hx; simp at hx; subst hx; simp [popBits]
    | succ f ih =>
      intro x hx
      unfold popBits
      by_cases hx0 : x = 0
      · subst hx0; simp
      · simp only [beq_iff_eq, hx0, ↓reduceIte]
        have hxdiv : x >>> 8 < 2 ^ (8 * f) := by
          rw [Nat.shiftRight_eq_div_pow]
          have hpow : 2 ^ (8 * (f + 1)) = 2 ^ (8 * f) * 2 ^ 8 := by rw [← Nat.pow_add]; ring_nf
          exact Nat.div_lt_of_lt_mul (by linarith)
        rw [ih (x >>> 8) hxdiv]
        -- Split `range (8 * (f + 1))` into `range 8` and `[8, 8*(f+1))`!
        have hsplit : (Finset.range (8 * (f + 1))).filter (fun i => Nat.testBit x i) =
            (Finset.range 8).filter (fun i => Nat.testBit x i) ∪
            ((Finset.range (8 * f)).filter (fun i => Nat.testBit (x >>> 8) i)).image (· + 8) := by
          ext i
          simp only [mem_filter, mem_range, mem_union, mem_image]
          constructor
          · rintro ⟨hilt, htb⟩
            by_cases hi8 : i < 8
            · exact Or.inl ⟨hi8, htb⟩
            · refine Or.inr ⟨i - 8, ⟨by omega, ?_⟩, by omega⟩
              rw [Nat.testBit_shiftRight]
              have : 8 + (i - 8) = i := by omega
              rw [this]; exact htb
          · rintro (⟨hi8, htb⟩ | ⟨j, ⟨hj, htb⟩, rfl⟩)
            · exact ⟨by omega, htb⟩
            · refine ⟨by omega, ?_⟩
              rw [Nat.testBit_shiftRight, Nat.add_comm] at htb
              exact htb
        rw [hsplit, card_union_of_disjoint, card_image_of_injective _ (fun a b h => by omega)]
        · congr 1
          -- Show the 8-bit popcount equals `(range 8).filter (testBit x) |>.card`!
          have hbit : ∀ j < 8, (((x &&& 255) >>> j) &&& 1) = if Nat.testBit x j then 1 else 0 := by
            intro j hj
            have hmod : x &&& 255 = x % 2 ^ 8 := by
              have : 255 = 2 ^ 8 - 1 := by norm_num
              rw [this, Nat.and_two_pow_sub_one_eq_mod]
            rw [hmod]
            have htb : Nat.testBit (x % 2 ^ 8) j = Nat.testBit x j := by
              rw [Nat.testBit_mod_two_pow]; simp [hj]
            rw [← htb, Nat.testBit, Nat.and_one_is_mod]
            have : ((x % 256) >>> j) % 2 = 0 ∨ ((x % 256) >>> j) % 2 = 1 := by omega
            have h256 : 2 ^ 8 = 256 := by norm_num
            rw [h256]
            rcases this with h | h <;> simp [h]
          have h0 : (x &&& 255) &&& 1 = ((x &&& 255) >>> 0) &&& 1 := by simp
          rw [h0, hbit 0 (by omega), hbit 1 (by omega), hbit 2 (by omega), hbit 3 (by omega),
              hbit 4 (by omega), hbit 5 (by omega), hbit 6 (by omega), hbit 7 (by omega)]
          rw [Finset.card_filter]
          have hsum8 : ∀ g : Nat → Nat, ∑ i ∈ Finset.range 8, g i =
              g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 := by
            intro g; simp [Finset.sum_range_succ]
          rw [hsum8]
        · rw [Finset.disjoint_left]
          intro i hi1 hi2
          have := (mem_filter.mp hi1).1; rw [mem_range] at this
          obtain ⟨j, _, rfl⟩ := mem_image.mp hi2
          omega
  rw [hgen fuel bs (lt_of_lt_of_le hbs (Nat.pow_le_pow_right (by omega) hfuel))]
  refine Finset.card_bij (fun i hi => ⟨i, by
    have htb := (mem_filter.mp hi).2
    by_cases hlt : i < 2 ^ n
    · exact hlt
    · exfalso
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hbs (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 ^ n ≤ i)))
      rw [this] at htb; exact Bool.false_ne_true htb⟩) ?_ ?_ ?_
  · intro i hi; simp only [mem_filter, mem_univ, true_and]; exact (mem_filter.mp hi).2
  · intro i₁ _ i₂ _ heq; exact congrArg Fin.val heq
  · intro m hm
    refine ⟨m.val, mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le m.isLt hfuel), (mem_filter.mp hm).2⟩, by ext; rfl⟩

/-- Helper: `testBit (nbrBitset n m) u = true ↔ u = m ∨ (symmDiff (maskToSet n m) (maskToSet n u)).card = 1`. -/
lemma testBit_nbrBitset_iff (n : Nat) (m u : Fin (2 ^ n)) :
    Nat.testBit (nbrBitset n m.val) u.val = true ↔
      u = m ∨ (symmDiff (maskToSet n m) (maskToSet n u)).card = 1 := by
  have hfold : ∀ (ls : List Nat) (acc : Nat),
      Nat.testBit (ls.foldl (fun a i => a ||| (1 <<< (m.val ^^^ (1 <<< i)))) acc) u.val = true ↔
        Nat.testBit acc u.val = true ∨ ∃ i ∈ ls, u.val = m.val ^^^ (1 <<< i) := by
    intro ls
    induction ls with
    | nil => intro acc; simp
    | cons i rest ih =>
      intro acc
      simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
      have htb1 : Nat.testBit (1 <<< (m.val ^^^ (1 <<< i))) u.val = true ↔ u.val = m.val ^^^ (1 <<< i) := by
        rw [Nat.testBit_shiftLeft]
        by_cases heq : u.val = m.val ^^^ (1 <<< i)
        · rw [heq]; simp
        · by_cases hle : m.val ^^^ (1 <<< i) ≤ u.val
          · cases h : u.val - (m.val ^^^ (1 <<< i)) with
            | zero => omega
            | succ k => simp [hle, Nat.testBit_succ, heq]
          · simp [hle, heq]
      rw [htb1]
      constructor
      · rintro ((hacc | hm) | ⟨w, hw, huw⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨i, Or.inl rfl, hm⟩
        · exact Or.inr ⟨w, Or.inr hw, huw⟩
      · rintro (hacc | ⟨w, rfl | hw, huw⟩)
        · exact Or.inl (Or.inl hacc)
        · exact Or.inl (Or.inr huw)
        · exact Or.inr ⟨w, hw, huw⟩
  unfold nbrBitset
  rw [hfold]
  have htb0 : Nat.testBit (1 <<< m.val) u.val = true ↔ u.val = m.val := by
    rw [Nat.testBit_shiftLeft]
    by_cases heq : u.val = m.val
    · rw [heq]; simp
    · by_cases hle : m.val ≤ u.val
      · cases h : u.val - m.val with
        | zero => omega
        | succ k => simp [hle, Nat.testBit_succ, heq]
      · simp [hle, heq]
  rw [htb0]
  constructor
  · rintro (heq | ⟨i, hi, hu⟩)
    · exact Or.inl (Fin.ext heq)
    · rw [List.mem_range] at hi
      right
      have hsd : symmDiff (maskToSet n m) (maskToSet n u) = {⟨i, hi⟩} := by
        ext j
        simp only [mem_symmDiff, maskToSet, mem_filter, mem_univ, true_and, mem_singleton]
        rw [hu, Nat.testBit_xor, Nat.testBit_shiftLeft]
        by_cases hji : j.val = i
        · have hjeq : j = ⟨i, hi⟩ := Fin.ext hji
          subst hjeq; simp [hji]
        · have hne : j ≠ ⟨i, hi⟩ := fun h => hji (congrArg Fin.val h)
          have hbit0 : (decide (i ≤ j.val) && Nat.testBit 1 (j.val - i)) = false := by
            by_cases hle : i ≤ j.val
            · cases h : j.val - i with
              | zero => omega
              | succ k => simp [hle, Nat.testBit_succ]
            · simp [hle]
          rw [hbit0, Bool.xor_false]
          simp [hne]
      rw [hsd, card_singleton]
  · rintro (rfl | hcard)
    · exact Or.inl rfl
    · rw [Finset.card_eq_one] at hcard
      obtain ⟨i, hi⟩ := hcard
      right
      refine ⟨i.val, List.mem_range.mpr i.isLt, ?_⟩
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
      by_cases hj : j < n
      · have hmem : (⟨j, hj⟩ : Fin n) ∈ symmDiff (maskToSet n m) (maskToSet n u) ↔ (⟨j, hj⟩ : Fin n) = i := by
          rw [hi, mem_singleton]
        simp only [mem_symmDiff, maskToSet, mem_filter, mem_univ, true_and] at hmem
        by_cases hji : j = i.val
        · subst hji
          have heq : (⟨i.val, hj⟩ : Fin n) = i := Fin.ext rfl
          have hdiff := hmem.mpr heq
          simp only [le_refl, decide_true, Nat.sub_self, Nat.testBit_zero, Nat.mod_self, Bool.true_and]
          cases hm : Nat.testBit m.val i.val <;> cases hu : Nat.testBit u.val i.val <;> simp_all
        · have hne : (⟨j, hj⟩ : Fin n) ≠ i := fun h => hji (congrArg Fin.val h)
          have hsame : ¬ ((Nat.testBit m.val j = true ∧ ¬ Nat.testBit u.val j = true) ∨
                          (Nat.testBit u.val j = true ∧ ¬ Nat.testBit m.val j = true)) :=
            fun h => hne (hmem.mp h)
          have hbit0 : (decide (i.val ≤ j) && Nat.testBit 1 (j - i.val)) = false := by
            by_cases hle : i.val ≤ j
            · cases h : j - i.val with
              | zero => omega
              | succ k => simp [hle, Nat.testBit_succ]
            · simp [hle]
          rw [hbit0, Bool.xor_false]
          cases hm : Nat.testBit m.val j <;> cases hu : Nat.testBit u.val j <;> simp_all
      · have hm0 := Nat.testBit_lt_two_pow (lt_of_lt_of_le m.isLt (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : n ≤ j)))
        have hu0 := Nat.testBit_lt_two_pow (lt_of_lt_of_le u.isLt (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : n ≤ j)))
        have hbit0 : (decide (i.val ≤ j) && Nat.testBit 1 (j - i.val)) = false := by
          have hle : i.val ≤ j := by have := i.isLt; omega
          cases h : j - i.val with
          | zero => have := i.isLt; omega
          | succ k => simp [hle, Nat.testBit_succ]
        rw [hm0, hu0, hbit0]; rfl

lemma nbrBitset_lt_two_pow (n m : Nat) (hm : m < 2 ^ n) : nbrBitset n m < 2 ^ (2 ^ n) := by
  have hfold : ∀ (ls : List Nat) (acc : Nat), (∀ i ∈ ls, i < n) → acc < 2 ^ (2 ^ n) →
      ls.foldl (fun a i => a ||| (1 <<< (m ^^^ (1 <<< i)))) acc < 2 ^ (2 ^ n) := by
    intro ls
    induction ls with
    | nil => intro acc _ hacc; exact hacc
    | cons i rest ih =>
      intro acc hls hacc
      apply ih
      · intro j hj; exact hls j (List.mem_cons_of_mem _ hj)
      · apply Nat.or_lt_two_pow hacc
        rw [Nat.shiftLeft_eq, one_mul]
        apply Nat.pow_lt_pow_right (by omega)
        have hi : i < n := hls i List.mem_cons_self
        have h1 : 1 <<< i < 2 ^ n := by
          rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) hi
        exact Nat.xor_lt_two_pow hm h1
  apply hfold (List.range n) (1 <<< m) (fun i hi => List.mem_range.mp hi)
  rw [Nat.shiftLeft_eq, one_mul]
  exact Nat.pow_lt_pow_right (by omega) hm

/-- Key bridge: for any `n` with `3 ≤ n ≤ 9` and any `k ≤ 2^n`, if `harperOrder n` is a strictly
    increasing permutation of `0..2^n-1` by `simpKey n`, then `(harperNbrSizes n)[k]! = (closedNbr (initSeg n k)).card`. -/
lemma harperNbrSizes_eq_card (n : Nat) (hn : 3 ≤ n) (hn9 : n ≤ 9) (k : Nat) (hk : k ≤ 2 ^ n)
    (hord_len : (harperOrder n).length = 2 ^ n)
    (hord_lt : ∀ m ∈ harperOrder n, m < 2 ^ n)
    (hord_strict : (harperOrder n).Pairwise (fun a b => simpKey n a < simpKey n b)) :
    (harperNbrSizes n)[k]! = (closedNbr (initSeg n k)).card := by
  have hnd : (harperOrder n).Nodup := hord_strict.imp (fun h => by intro heq; subst heq; exact lt_irrefl _ h)
  have hmem_all : ∀ x : Fin (2 ^ n), x.val ∈ harperOrder n := by
    have hsub : (harperOrder n).toFinset ⊆ Finset.range (2 ^ n) := by
      intro x hx; exact mem_range.mpr (hord_lt x (List.mem_toFinset.mp hx))
    have hcard : (harperOrder n).toFinset.card = (Finset.range (2 ^ n)).card := by
      rw [List.toFinset_card_of_nodup hnd, hord_len, card_range]
    have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    intro x
    exact List.mem_toFinset.mp (heq ▸ mem_range.mpr x.isLt)
  have htake_iff : ∀ (m : Fin (2 ^ n)),
      m.val ∈ (harperOrder n).take k ↔ maskToSet n m ∈ initSeg n k := by
    intro m
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp (hmem_all m)
    have hpos_eq : simpPos (maskToSet n m) = idx := by
      unfold simpPos
      symm
      rw [← card_range idx]
      refine Finset.card_bij (fun j hj => maskToSet n ⟨(harperOrder n)[j]'(lt_trans (mem_range.mp hj) hidx_lt),
        hord_lt _ (List.getElem_mem _)⟩) ?_ ?_ ?_
      · intro j hj
        simp only [mem_filter, mem_univ, true_and]
        rw [simpLt_iff_simpKey_lt n hn9]
        have hpw := List.pairwise_iff_getElem.mp hord_strict j idx (lt_trans (mem_range.mp hj) hidx_lt) hidx_lt (mem_range.mp hj)
        simpa [hidx_eq] using hpw
      · intro j₁ hj₁ j₂ hj₂ heq
        have hfin := maskToSet_injective n heq
        have hval : (harperOrder n)[j₁]'(lt_trans (mem_range.mp hj₁) hidx_lt) =
                    (harperOrder n)[j₂]'(lt_trans (mem_range.mp hj₂) hidx_lt) := congrArg Fin.val hfin
        exact (List.Nodup.getElem_inj_iff hnd).mp hval
      · intro B hB
        simp only [mem_filter, mem_univ, true_and] at hB
        obtain ⟨b, rfl⟩ := maskToSet_surjective n B
        obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp (hmem_all b)
        have hkey_lt : simpKey n b.val < simpKey n m.val := (simpLt_iff_simpKey_lt n hn9 b m).mp hB
        have hj_lt_idx : j < idx := by
          by_contra hge; push_neg at hge
          rcases eq_or_lt_of_le hge with rfl | hgt
          · rw [hj_eq] at hidx_eq; rw [hidx_eq] at hkey_lt; exact lt_irrefl _ hkey_lt
          · have hpw := List.pairwise_iff_getElem.mp hord_strict idx j hidx_lt hj_lt hgt
            rw [hidx_eq, hj_eq] at hpw; omega
        refine ⟨j, mem_range.mpr hj_lt_idx, congrArg (maskToSet n) (Fin.ext hj_eq)⟩
    simp only [initSeg, mem_filter, mem_univ, true_and, hpos_eq]
    constructor
    · intro hm_take
      obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hm_take
      have hj_lt_k : j < k := by rw [List.length_take] at hj_lt; omega
      have hj_lt_ord : j < (harperOrder n).length := by rw [hord_len]; omega
      rw [List.getElem_take] at hj_eq
      have : j = idx := (List.Nodup.getElem_inj_iff hnd).mp (hj_eq.trans hidx_eq.symm)
      omega
    · intro hlt
      rw [List.mem_iff_getElem]
      refine ⟨idx, by rw [List.length_take, hord_len]; omega, by rw [List.getElem_take]; exact hidx_eq⟩
  -- Now trace `harperNbrSizes.go`!
  have hgo : ∀ (xs : List Nat) (acc : Nat) (out : Array Nat),
      0 < out.size → (∀ m ∈ xs, m < 2 ^ n) → acc < 2 ^ (2 ^ n) →
      ∀ j ≤ xs.length,
        (harperNbrSizes.go n xs acc out)[out.size - 1 + j]! =
        if j = 0 then out[out.size - 1]!
        else popBits (1 <<< (n - 3)) ((xs.take j).foldl (fun a m => a ||| nbrBitset n m) acc) := by
    intro xs
    induction xs with
    | nil =>
      intro acc out _ _ _ j hj
      have hj0 : j = 0 := by simpa using hj
      subst hj0; simp [harperNbrSizes.go]
    | cons m rest ih =>
      intro acc out hout hxs hacc j hj
      unfold harperNbrSizes.go
      have hm_lt : m < 2 ^ n := hxs m List.mem_cons_self
      have hacc' : acc ||| nbrBitset n m < 2 ^ (2 ^ n) :=
        Nat.or_lt_two_pow hacc (nbrBitset_lt_two_pow n m hm_lt)
      cases j with
      | zero =>
        simp only [Nat.add_zero, ↓reduceIte]
        have hpres : ∀ (ys : List Nat) (a : Nat) (arr : Array Nat) (i : Nat),
            i < arr.size → (harperNbrSizes.go n ys a arr)[i]! = arr[i]! := by
          intro ys
          induction ys with
          | nil => intro _ _ _ _; rfl
          | cons y ys' ihy =>
            intro a arr i hi
            unfold harperNbrSizes.go
            rw [ihy _ _ i (by simp; omega)]
            simp [Array.getElem!_eq_getD, Array.getD, hi, show i < arr.size + 1 by omega, Array.getElem_push_lt hi]
        rw [hpres rest _ _ (out.size - 1) (by simp; omega)]
        have hlt1 : out.size - 1 < out.size := by omega
        simp [Array.getElem!_eq_getD, Array.getD, hlt1, show out.size - 1 < out.size + 1 by omega, Array.getElem_push_lt hlt1]
      | succ j' =>
        have hrec := ih (acc ||| nbrBitset n m) (out.push (popBits (1 <<< (n - 3)) (acc ||| nbrBitset n m)))
          (by simp) (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) hacc' j' (by simpa using hj)
        have hidx : (out.push (popBits (1 <<< (n - 3)) (acc ||| nbrBitset n m))).size - 1 + j' =
                    out.size - 1 + (j' + 1) := by simp; omega
        rw [hidx] at hrec
        rw [hrec]
        cases j' with
        | zero =>
          simp [Array.getElem!_eq_getD, Array.getD]
        | succ j'' =>
          simp [List.take_succ_cons, List.foldl_cons]
  have hres := hgo (harperOrder n) 0 #[0] (by simp) hord_lt (Nat.two_pow_pos _) k (by rw [hord_len]; exact hk)
  simp only [Array.size_toArray, List.length_singleton, Nat.sub_self, Nat.zero_add] at hres
  unfold harperNbrSizes
  rw [hres]
  cases k with
  | zero =>
    simp [initSeg, closedNbr]
  | succ k' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    set bs := ((harperOrder n).take (k' + 1)).foldl (fun a m => a ||| nbrBitset n m) 0
    have hfold_or : ∀ (ls : List Nat) (acc : Nat),
        (∀ m ∈ ls, m < 2 ^ n) → acc < 2 ^ (2 ^ n) →
        ls.foldl (fun a m => a ||| nbrBitset n m) acc < 2 ^ (2 ^ n) ∧
        ∀ u : Fin (2 ^ n),
          Nat.testBit (ls.foldl (fun a m => a ||| nbrBitset n m) acc) u.val = true ↔
            Nat.testBit acc u.val = true ∨ ∃ m ∈ ls, Nat.testBit (nbrBitset n m) u.val = true := by
      intro ls
      induction ls with
      | nil => intro acc _ hacc; exact ⟨hacc, fun u => by simp⟩
      | cons m rest ih =>
        intro acc hls hacc
        have hm : m < 2 ^ n := hls m List.mem_cons_self
        have hacc' : acc ||| nbrBitset n m < 2 ^ (2 ^ n) :=
          Nat.or_lt_two_pow hacc (nbrBitset_lt_two_pow n m hm)
        obtain ⟨hlt, hiff⟩ := ih (acc ||| nbrBitset n m) (fun x hx => hls x (List.mem_cons_of_mem _ hx)) hacc'
        refine ⟨hlt, fun u => ?_⟩
        simp only [List.foldl_cons, hiff, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
        constructor
        · rintro ((hacc | hm) | ⟨w, hw, hnbr⟩)
          · exact Or.inl hacc
          · exact Or.inr ⟨m, Or.inl rfl, hm⟩
          · exact Or.inr ⟨w, Or.inr hw, hnbr⟩
        · rintro (hacc | ⟨w, rfl | hw, hnbr⟩)
          · exact Or.inl (Or.inl hacc)
          · exact Or.inl (Or.inr hnbr)
          · exact Or.inr ⟨w, hw, hnbr⟩
    have htake_lt : ∀ m ∈ (harperOrder n).take (k' + 1), m < 2 ^ n :=
      fun m hm => hord_lt m (List.mem_of_mem_take hm)
    obtain ⟨hbs_lt, hbs_iff⟩ := hfold_or ((harperOrder n).take (k' + 1)) 0 htake_lt (Nat.two_pow_pos _)
    have hfuel : 2 ^ n ≤ 8 * (1 <<< (n - 3)) := by
      rw [Nat.shiftLeft_eq, one_mul]
      have : 8 * 2 ^ (n - 3) = 2 ^ n := by
        have h8 : 8 = 2 ^ 3 := by norm_num
        rw [h8, ← Nat.pow_add]
        congr 1; omega
      omega
    rw [popBits_eq_card n (1 <<< (n - 3)) hfuel bs hbs_lt]
    refine Finset.card_bij (fun u _ => maskToSet n u) ?_ ?_ ?_
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu
      rw [hbs_iff u] at hu
      rcases hu with h0 | ⟨m, hm_take, hnbr⟩
      · simp at h0
      · have hm_lt : m < 2 ^ n := htake_lt m hm_take
        have hmem_init : maskToSet n ⟨m, hm_lt⟩ ∈ initSeg n (k' + 1) := (htake_iff ⟨m, hm_lt⟩).mp hm_take
        rw [testBit_nbrBitset_iff n ⟨m, hm_lt⟩ u] at hnbr
        rw [mem_closedNbr_iff]
        rcases hnbr with rfl | hdist
        · exact Or.inl hmem_init
        · exact Or.inr ⟨maskToSet n ⟨m, hm_lt⟩, hmem_init, hdist⟩
    · intro u₁ _ u₂ _ heq; exact maskToSet_injective n heq
    · intro B hB
      obtain ⟨u, rfl⟩ := maskToSet_surjective n B
      refine ⟨u, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      rw [hbs_iff u]
      right
      rw [mem_closedNbr_iff] at hB
      rcases hB with hBin | ⟨A, hAin, hdist⟩
      · refine ⟨u.val, (htake_iff u).mpr hBin, ?_⟩
        rw [testBit_nbrBitset_iff n u u]; exact Or.inl rfl
      · obtain ⟨m, rfl⟩ := maskToSet_surjective n A
        refine ⟨m.val, (htake_iff m).mpr hAin, ?_⟩
        rw [testBit_nbrBitset_iff n m u]; exact Or.inr hdist

/-- Check that a `List Nat` is strictly increasing in `simpKey n` and all `< 2^n`. -/
def checkOrder (n : Nat) : Bool :=
  let ord := harperOrder n
  ord.length == (1 <<< n) &&
  ord.all (fun m => decide (m < (1 <<< n))) &&
  let rec isStrict : List Nat → Bool
    | [] => true
    | [_] => true
    | a :: b :: rest => decide (simpKey n a < simpKey n b) && isStrict (b :: rest)
  isStrict ord

lemma checkOrder_sound (n : Nat) (h : checkOrder n = true) :
    (harperOrder n).length = 2 ^ n ∧
    (∀ m ∈ harperOrder n, m < 2 ^ n) ∧
    (harperOrder n).Pairwise (fun a b => simpKey n a < simpKey n b) := by
  unfold checkOrder at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  have h1 : 1 <<< n = 2 ^ n := by rw [Nat.shiftLeft_eq, one_mul]
  rcases h with ⟨⟨hlen, hlt⟩, hstr⟩
  refine ⟨h1 ▸ hlen, fun m hm => h1 ▸ hlt m hm, ?_⟩
  have hpw : ∀ ls : List Nat, checkOrder.isStrict n ls = true →
      ls.Pairwise (fun a b => simpKey n a < simpKey n b) := by
    intro ls
    induction ls with
    | nil => intro _; exact List.Pairwise.nil
    | cons a rest ih =>
      cases rest with
      | nil => intro _; exact List.pairwise_singleton _ _
      | cons b rest' =>
        intro hs
        unfold checkOrder.isStrict at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        have hrest := ih hs.2
        refine List.pairwise_cons.mpr ⟨fun c hc => ?_, hrest⟩
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hs.1
        · exact lt_trans hs.1 ((List.pairwise_cons.mp hrest).1 c hc')
  exact hpw (harperOrder n) hstr

theorem checkOrder8_ok : checkOrder 8 = true := by decide +kernel
theorem checkOrder9_ok : checkOrder 9 = true := by decide +kernel

theorem harper8Table_eq (k : Nat) (hk : k ≤ 256) :
    harper8Table[k]! = (closedNbr (initSeg 8 k)).card := by
  have ⟨h1, h2, h3⟩ := checkOrder_sound 8 checkOrder8_ok
  exact harperNbrSizes_eq_card 8 (by omega) (by omega) k hk h1 h2 h3

theorem harper9Table_eq (k : Nat) (hk : k ≤ 512) :
    harper9Table[k]! = (closedNbr (initSeg 9 k)).card := by
  have ⟨h1, h2, h3⟩ := checkOrder_sound 9 checkOrder9_ok
  exact harperNbrSizes_eq_card 9 (by omega) (by omega) k hk h1 h2 h3

end SubsetSums153
