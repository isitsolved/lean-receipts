import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open Finset BigOperators

namespace SubsetSums153

/-- A 9-tuple of positive, strictly increasing, 1-separated reals with 152 ≤ x_8 < 153. -/
structure SepTuple where
  x : Fin 9 → ℝ
  hpos : ∀ i, 0 < x i
  hinc : StrictMono x
  hsep : ∀ S T : Finset (Fin 9), S ≠ T → 1 ≤ |S.sum x - T.sum x|
  hlo : 152 ≤ x 8
  hhi : x 8 < 153

/-- Subset of `Fin 9` encoded as a 9-bit mask `m : Fin 512`. -/
def maskSet (m : Fin 512) : Finset (Fin 9) :=
  Finset.univ.filter (fun i => Nat.testBit m.val i.val)

/-- Weight (subset sum) of a bitmask `m : Fin 512`. -/
def weight (x : Fin 9 → ℝ) (m : Fin 512) : ℝ :=
  (maskSet m).sum x

/-- Complement bitmask `511 - m`. -/
def complMask (m : Fin 512) : Fin 512 :=
  ⟨511 - m.val, by omega⟩

lemma testBit_pow_sub_one_sub :
    ∀ k m i : Nat, m < 2 ^ k → i < k →
      Nat.testBit (2 ^ k - 1 - m) i = !Nat.testBit m i
  | 0, _, _, _, hi => by omega
  | k + 1, m, 0, hm, _ => by
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hodd : (2 ^ (k + 1) - 1) % 2 = 1 := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    simp only [Nat.testBit_zero]
    have hsub : (2 ^ (k + 1) - 1 - m) % 2 = 1 - m % 2 := by omega
    cases hm2 : m % 2 with
    | zero => simp [hsub, hm2]
    | succ r =>
      have hr : r = 0 := by omega
      subst hr
      simp [hsub, hm2]
  | k + 1, m, i + 1, hm, hi => by
    rw [Nat.testBit_succ, Nat.testBit_succ]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hdiv : (2 ^ (k + 1) - 1 - m) / 2 = 2 ^ k - 1 - m / 2 := by omega
    rw [hdiv]
    exact testBit_pow_sub_one_sub k (m / 2) i (by omega) (by omega)

lemma testBit_511_sub (m : Nat) (hm : m < 512) (i : Nat) (hi : i < 9) :
    Nat.testBit (511 - m) i = !Nat.testBit m i := by
  have h := testBit_pow_sub_one_sub 9 m i (by norm_num; exact hm) hi
  simpa using h

lemma maskSet_injective : Function.Injective maskSet := by
  intro a b hab
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 9
  · have hmem : (⟨i, hi⟩ : Fin 9) ∈ maskSet a ↔ (⟨i, hi⟩ : Fin 9) ∈ maskSet b := by
      rw [hab]
    simpa [maskSet] using hmem
  · have ha : Nat.testBit a.val i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le a.isLt (by
      have : 512 = 2 ^ 9 := by norm_num
      rw [this]
      exact Nat.pow_le_pow_right (by omega) (by omega)))
    have hb : Nat.testBit b.val i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt (by
      have : 512 = 2 ^ 9 := by norm_num
      rw [this]
      exact Nat.pow_le_pow_right (by omega) (by omega)))
    rw [ha, hb]

lemma maskSet_complMask (m : Fin 512) : maskSet (complMask m) = (maskSet m)ᶜ := by
  ext i
  simp only [maskSet, complMask, mem_filter, mem_univ, true_and, mem_compl]
  rw [testBit_511_sub m.val m.isLt i.val i.isLt]
  cases Nat.testBit m.val i.val <;> simp

lemma maskSet_511 : maskSet ⟨511, by omega⟩ = Finset.univ := by
  ext i
  simp only [maskSet, mem_filter, mem_univ, true_and]
  have h := testBit_511_sub 0 (by omega) i.val i.isLt
  simpa using h

lemma maskSet_0 : maskSet ⟨0, by omega⟩ = ∅ := by
  ext i
  simp [maskSet]

lemma weight_complMask (x : Fin 9 → ℝ) (m : Fin 512) :
    weight x (complMask m) = weight x ⟨511, by omega⟩ - weight x m := by
  unfold weight
  rw [maskSet_complMask, maskSet_511]
  have h := Finset.sum_add_sum_compl (maskSet m) x
  linarith

lemma complMask_complMask (m : Fin 512) : complMask (complMask m) = m := by
  apply Fin.ext
  dsimp [complMask]
  omega

lemma SepTuple.weight_sep (T : SepTuple) {m₁ m₂ : Fin 512} (h : m₁ ≠ m₂) :
    1 ≤ |weight T.x m₁ - weight T.x m₂| :=
  T.hsep (maskSet m₁) (maskSet m₂) (fun heq => h (maskSet_injective heq))

lemma SepTuple.weight_injective (T : SepTuple) : Function.Injective (weight T.x) := by
  intro m₁ m₂ heq
  by_contra hne
  have h1 := T.weight_sep hne
  rw [heq, sub_self, abs_zero] at h1
  linarith

lemma SepTuple.weight_sep_lt (T : SepTuple) {m₁ m₂ : Fin 512}
    (hlt : weight T.x m₁ < weight T.x m₂) :
    1 ≤ weight T.x m₂ - weight T.x m₁ := by
  have hne : m₁ ≠ m₂ := fun h => by subst h; exact lt_irrefl _ hlt
  have h1 := T.weight_sep hne
  rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at h1
  exact h1

lemma SepTuple.x0_ge_one (T : SepTuple) : 1 ≤ T.x 0 := by
  have h := T.hsep {0} ∅ (by simp)
  simp only [sum_singleton, sum_empty, sub_zero] at h
  rw [abs_of_pos (T.hpos 0)] at h
  exact h

lemma SepTuple.x_step_ge_one (T : SepTuple) (i : Fin 8) :
    1 ≤ T.x i.succ - T.x i.castSucc := by
  have hne : ({i.succ} : Finset (Fin 9)) ≠ {i.castSucc} := by
    intro heq
    have hmem : i.succ ∈ ({i.castSucc} : Finset (Fin 9)) := heq ▸ mem_singleton_self _
    rw [mem_singleton] at hmem
    have : i.succ.val = i.castSucc.val := congrArg Fin.val hmem
    simp at this
  have h := T.hsep {i.succ} {i.castSucc} hne
  simp only [sum_singleton] at h
  have hlt : T.x i.castSucc < T.x i.succ := T.hinc (by simp [Fin.lt_def])
  rw [abs_of_pos (sub_pos.mpr hlt)] at h
  exact h

lemma SepTuple.x_lt_upper (T : SepTuple) (i : Fin 9) :
    T.x i < (145 + i.val : ℝ) := by
  have hdiff : ∀ k : Nat, ∀ hk : k < 9, (8 - k : ℝ) ≤ T.x 8 - T.x ⟨k, hk⟩ := by
    intro k hk
    induction d : 8 - k generalizing k with
    | zero =>
      have hk8 : k = 8 := by omega
      subst hk8
      simp
    | succ d' ih =>
      have hk1 : k + 1 < 9 := by omega
      have hd' : 8 - (k + 1) = d' := by omega
      have hrec := ih (k + 1) hk1 hd'
      have hstep := T.x_step_ge_one ⟨k, by omega⟩
      have h1 : (⟨k, by omega⟩ : Fin 8).castSucc = ⟨k, hk⟩ := rfl
      have h2 : (⟨k, by omega⟩ : Fin 8).succ = ⟨k + 1, hk1⟩ := rfl
      rw [h1, h2] at hstep
      push_cast at hrec ⊢
      linarith
  have hd := hdiff i.val i.isLt
  have hhi := T.hhi
  linarith

/-- 1-indexed rank of a mask `m : Fin 512` (in `1..512`). -/
noncomputable def rk (T : SepTuple) (m : Fin 512) : Nat :=
  (Finset.univ.filter (fun u : Fin 512 => weight T.x u ≤ weight T.x m)).card

lemma rk_pos (T : SepTuple) (m : Fin 512) : 1 ≤ rk T m := by
  unfold rk
  exact Finset.card_pos.mpr ⟨m, mem_filter.mpr ⟨mem_univ m, le_rfl⟩⟩

lemma rk_le_512 (T : SepTuple) (m : Fin 512) : rk T m ≤ 512 := by
  unfold rk
  calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin 512)).card := card_filter_le _ _
    _ = 512 := by simp

lemma rk_lt_iff (T : SepTuple) (m₁ m₂ : Fin 512) :
    rk T m₁ < rk T m₂ ↔ weight T.x m₁ < weight T.x m₂ := by
  constructor
  · intro hlt
    by_contra hge
    push_neg at hge
    have hsub : Finset.univ.filter (fun u : Fin 512 => weight T.x u ≤ weight T.x m₂) ⊆
                Finset.univ.filter (fun u : Fin 512 => weight T.x u ≤ weight T.x m₁) := by
      intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      exact le_trans hu hge
    have hle := card_le_card hsub
    unfold rk at hlt
    omega
  · intro hlt
    unfold rk
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨m₂, mem_filter.mpr ⟨mem_univ _, le_rfl⟩,
        by simp only [mem_filter, mem_univ, true_and, not_le]; exact hlt⟩
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      exact le_trans hu (le_of_lt hlt)

lemma rk_le_iff (T : SepTuple) (m₁ m₂ : Fin 512) :
    rk T m₁ ≤ rk T m₂ ↔ weight T.x m₁ ≤ weight T.x m₂ := by
  rw [← not_lt, ← not_lt, rk_lt_iff]

lemma rk_injective (T : SepTuple) : Function.Injective (rk T) := by
  intro m₁ m₂ heq
  apply T.weight_injective
  exact le_antisymm ((rk_le_iff T m₁ m₂).mp (le_of_eq heq))
    ((rk_le_iff T m₂ m₁).mp (le_of_eq heq.symm))

lemma rk_surjective (T : SepTuple) (r : Nat) (hr1 : 1 ≤ r) (hr2 : r ≤ 512) :
    ∃ m : Fin 512, rk T m = r := by
  have himg_sub : Finset.univ.image (rk T) ⊆ Finset.Icc 1 512 := by
    intro y hy
    obtain ⟨m, _, rfl⟩ := mem_image.mp hy
    exact mem_Icc.mpr ⟨rk_pos T m, rk_le_512 T m⟩
  have hcard : (Finset.univ.image (rk T)).card = (Finset.Icc 1 512).card := by
    rw [card_image_of_injective _ (rk_injective T)]
    simp
  have heq := Finset.eq_of_subset_of_card_le himg_sub (le_of_eq hcard.symm)
  have hmem : r ∈ Finset.univ.image (rk T) := by
    rw [heq]
    exact mem_Icc.mpr ⟨hr1, hr2⟩
  obtain ⟨m, _, hm⟩ := mem_image.mp hmem
  exact ⟨m, hm⟩

lemma rk_complMask (T : SepTuple) (m : Fin 512) :
    rk T (complMask m) = 513 - rk T m := by
  have h1 : rk T m + (Finset.univ.filter (fun u : Fin 512 => weight T.x m < weight T.x u)).card = 512 := by
    unfold rk
    have hpart := Finset.filter_card_add_filter_neg_card_eq_card
      (s := (Finset.univ : Finset (Fin 512))) (p := fun u => weight T.x u ≤ weight T.x m)
    simpa [not_le] using hpart
  have h2 : rk T (complMask m) =
      (Finset.univ.filter (fun u : Fin 512 => weight T.x m ≤ weight T.x u)).card := by
    unfold rk
    refine Finset.card_bij (fun u _ => complMask u) ?_ ?_ ?_
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      rw [weight_complMask] at hu
      rw [weight_complMask]
      linarith
    · intro u₁ _ u₂ _ heq
      have := congrArg complMask heq
      simpa [complMask_complMask] using this
    · intro u hu
      refine ⟨complMask u, ?_, complMask_complMask u⟩
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      rw [weight_complMask, weight_complMask]
      linarith
  have h3 : (Finset.univ.filter (fun u : Fin 512 => weight T.x m ≤ weight T.x u)).card =
      (Finset.univ.filter (fun u : Fin 512 => weight T.x m < weight T.x u)).card + 1 := by
    have hsplit : Finset.univ.filter (fun u : Fin 512 => weight T.x m ≤ weight T.x u) =
        insert m (Finset.univ.filter (fun u : Fin 512 => weight T.x m < weight T.x u)) := by
      ext u
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · intro hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact Or.inl (T.weight_injective heq.symm)
        · exact Or.inr hlt
      · rintro (rfl | hlt)
        · exact le_rfl
        · exact le_of_lt hlt
    rw [hsplit, card_insert_of_not_mem]
    simp
  omega

/-- Fundamental separation inequality: rank difference lower-bounds weight difference. -/
lemma weight_diff_ge_rk_diff (T : SepTuple) (m₁ m₂ : Fin 512) (hle : rk T m₁ ≤ rk T m₂) :
    ((rk T m₂ - rk T m₁ : Nat) : ℝ) ≤ weight T.x m₂ - weight T.x m₁ := by
  induction d : rk T m₂ - rk T m₁ generalizing m₂ with
  | zero =>
    have heq : rk T m₁ = rk T m₂ := by omega
    have hm : m₁ = m₂ := rk_injective T heq
    subst hm
    simp
  | succ d' ih =>
    have hr1 : 1 ≤ rk T m₂ - 1 := by have := rk_pos T m₁; omega
    have hr2 : rk T m₂ - 1 ≤ 512 := by have := rk_le_512 T m₂; omega
    obtain ⟨m', hm'⟩ := rk_surjective T (rk T m₂ - 1) hr1 hr2
    have hle' : rk T m₁ ≤ rk T m' := by omega
    have hd' : rk T m' - rk T m₁ = d' := by omega
    have hrec := ih m' hle' hd'
    have hlt : weight T.x m' < weight T.x m₂ := (rk_lt_iff T m' m₂).mp (by omega)
    have hstep := T.weight_sep_lt hlt
    push_cast
    linarith

lemma add_two_pow_lt_of_testBit_false :
    ∀ k m i : Nat, m < 2 ^ k → i < k → Nat.testBit m i = false → m + 2 ^ i < 2 ^ k
  | 0, _, _, _, hi, _ => by omega
  | k + 1, m, 0, hm, _, hbit => by
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    simp only [Nat.testBit_zero, decide_eq_false_iff_not] at hbit
    have hm2 : m % 2 = 0 := by omega
    omega
  | k + 1, m, i + 1, hm, hi, hbit => by
    rw [Nat.testBit_succ] at hbit
    have hpow1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hpow2 : 2 ^ (i + 1) = 2 * 2 ^ i := by ring
    have hrec := add_two_pow_lt_of_testBit_false k (m / 2) i (by omega) (by omega) hbit
    omega

lemma testBit_add_two_pow_of_false :
    ∀ m i j : Nat, Nat.testBit m i = false →
      Nat.testBit (m + 2 ^ i) j = (decide (j = i) || Nat.testBit m j) := by
  intro m i
  induction i generalizing m with
  | zero =>
    intro j hbit
    simp only [Nat.testBit_zero, decide_eq_false_iff_not] at hbit
    have hm2 : m % 2 = 0 := by omega
    cases j with
    | zero =>
      simp only [Nat.testBit_zero, pow_zero, decide_true, Bool.true_or]
      have : (m + 1) % 2 = 1 := by omega
      simp [this]
    | succ j' =>
      simp only [Nat.testBit_succ, pow_zero, Nat.succ_ne_zero, decide_false, Bool.false_or]
      have : (m + 1) / 2 = m / 2 := by omega
      rw [this]
  | succ i' ih =>
    intro j hbit
    rw [Nat.testBit_succ] at hbit
    have hpow : 2 ^ (i' + 1) = 2 * 2 ^ i' := by ring
    cases j with
    | zero =>
      simp only [Nat.testBit_zero, Nat.zero_ne_add_one, decide_false, Bool.false_or]
      have : (m + 2 ^ (i' + 1)) % 2 = m % 2 := by omega
      simp [this]
    | succ j' =>
      simp only [Nat.testBit_succ, Nat.succ.injEq]
      have hdiv : (m + 2 ^ (i' + 1)) / 2 = m / 2 + 2 ^ i' := by omega
      rw [hdiv]
      exact ih (m / 2) j' hbit

/-- Edge-length rank bound: adding coordinate `i` increases rank by at most `144 + i`. -/
lemma rk_add_bit_le (T : SepTuple) (m : Fin 512) (i : Fin 9)
    (hbit : Nat.testBit m.val i.val = false) :
    rk T ⟨m.val + 2 ^ i.val,
      add_two_pow_lt_of_testBit_false 9 m.val i.val m.isLt i.isLt hbit⟩ ≤
      rk T m + 144 + i.val := by
  set m' : Fin 512 := ⟨m.val + 2 ^ i.val,
    add_two_pow_lt_of_testBit_false 9 m.val i.val m.isLt i.isLt hbit⟩
  have hmask : maskSet m' = insert i (maskSet m) := by
    ext j
    simp only [maskSet, mem_filter, mem_univ, true_and, mem_insert]
    change Nat.testBit (m.val + 2 ^ i.val) j.val = true ↔ j = i ∨ Nat.testBit m.val j.val = true
    rw [testBit_add_two_pow_of_false m.val i.val j.val hbit]
    simp [Fin.ext_iff]
  have hnotmem : i ∉ maskSet m := by
    simp [maskSet, hbit]
  have hw : weight T.x m' = weight T.x m + T.x i := by
    unfold weight
    rw [hmask, sum_insert hnotmem]
    ring
  have hle_rk : rk T m ≤ rk T m' := (rk_le_iff T m m').mpr (by linarith [T.hpos i])
  have hdiff := weight_diff_ge_rk_diff T m m' hle_rk
  have hlt := T.x_lt_upper i
  have hnat : ((rk T m' - rk T m : Nat) : ℝ) < (145 + i.val : ℝ) := by linarith
  have hnat' : rk T m' - rk T m < 145 + i.val := by exact_mod_cast hnat
  omega

/-- Suffix popcount: number of bits `k ≥ j` (with `k < 9`) set in `m`. -/
def suffixCount (m : Nat) (j : Nat) : Nat :=
  (Finset.univ.filter (fun k : Fin 9 => j ≤ k.val ∧ Nat.testBit m k.val)).card

/-- Suffix dominance partial order on 9-bit masks. -/
def domLE (a b : Nat) : Bool :=
  (List.range 9).all (fun j => decide (suffixCount a j ≤ suffixCount b j))

lemma domLE_iff (a b : Nat) :
    domLE a b = true ↔ ∀ j : Fin 9, suffixCount a j.val ≤ suffixCount b j.val := by
  unfold domLE
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h j; exact h j.val j.isLt
  · intro h j hj; exact h ⟨j, hj⟩

/-- Summation by parts for `weight`. -/
lemma weight_eq_sum_suffixCount (x : Fin 9 → ℝ) (m : Fin 512) :
    weight x m =
      x 0 * (suffixCount m.val 0 : ℝ) +
      ∑ j : Fin 8, (x j.succ - x j.castSucc) * (suffixCount m.val (j.val + 1) : ℝ) := by
  have hstep : ∀ k : Fin 9,
      x k = x 0 + ∑ j : Fin 8, if j.val + 1 ≤ k.val then x j.succ - x j.castSucc else 0 := by
    intro k
    rw [Fin.sum_univ_eight]
    have v0 : (0 : Fin 8).val = 0 := rfl
    have v1 : (1 : Fin 8).val = 1 := rfl
    have v2 : (2 : Fin 8).val = 2 := rfl
    have v3 : (3 : Fin 8).val = 3 := rfl
    have v4 : (4 : Fin 8).val = 4 := rfl
    have v5 : (5 : Fin 8).val = 5 := rfl
    have v6 : (6 : Fin 8).val = 6 := rfl
    have v7 : (7 : Fin 8).val = 7 := rfl
    simp only [v0, v1, v2, v3, v4, v5, v6, v7]
    fin_cases k <;> simp <;> ring
  unfold weight
  have h1 : (maskSet m).sum x =
      ∑ k : Fin 9, if Nat.testBit m.val k.val then x k else 0 := by
    simp [maskSet, Finset.sum_filter]
  rw [h1]
  have h2 : (∑ k : Fin 9, if Nat.testBit m.val k.val then x k else 0) =
      (∑ k : Fin 9, if Nat.testBit m.val k.val then x 0 else 0) +
      ∑ k : Fin 9, ∑ j : Fin 8,
        if Nat.testBit m.val k.val ∧ j.val + 1 ≤ k.val then x j.succ - x j.castSucc else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases hb : Nat.testBit m.val k.val = true
    · simp only [hb, ↓reduceIte, true_and]
      exact hstep k
    · simp [hb]
  rw [h2]
  congr 1
  · simp only [suffixCount, Nat.zero_le, true_and, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have : (∑ k : Fin 9, if Nat.testBit m.val k.val ∧ j.val + 1 ≤ k.val
            then x j.succ - x j.castSucc else 0) =
           ∑ k ∈ Finset.univ.filter (fun k : Fin 9 => j.val + 1 ≤ k.val ∧ Nat.testBit m.val k.val),
            (x j.succ - x j.castSucc) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      by_cases h : Nat.testBit m.val k.val ∧ j.val + 1 ≤ k.val
      · have h' : j.val + 1 ≤ k.val ∧ Nat.testBit m.val k.val := ⟨h.2, h.1⟩
        simp [h, h']
      · have h' : ¬(j.val + 1 ≤ k.val ∧ Nat.testBit m.val k.val) := fun hc => h ⟨hc.2, hc.1⟩
        simp [h, h']
    rw [this, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rfl

lemma SepTuple.weight_mono_of_domLE (T : SepTuple) {a b : Fin 512}
    (h : domLE a.val b.val = true) : weight T.x a ≤ weight T.x b := by
  rw [weight_eq_sum_suffixCount, weight_eq_sum_suffixCount]
  have hdom := (domLE_iff a.val b.val).mp h
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left
    · exact_mod_cast hdom 0
    · exact le_of_lt (T.hpos 0)
  · rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    have hterm : ∀ j : Fin 8,
        (T.x j.succ - T.x j.castSucc) * (suffixCount a.val (j.val + 1) : ℝ) ≤
        (T.x j.succ - T.x j.castSucc) * (suffixCount b.val (j.val + 1) : ℝ) := by
      intro j
      apply mul_le_mul_of_nonneg_left
      · exact_mod_cast hdom j.succ
      · have := T.x_step_ge_one j; linarith
    linarith [hterm 0, hterm 1, hterm 2, hterm 3, hterm 4, hterm 5, hterm 6, hterm 7]

lemma SepTuple.rk_mono_of_domLE (T : SepTuple) {a b : Fin 512}
    (h : domLE a.val b.val = true) : rk T a ≤ rk T b :=
  (rk_le_iff T a b).mpr (T.weight_mono_of_domLE h)

/-! ### Compact 9-vector and Farkas certificate checker -/

structure Vec9 where
  v0 : Int
  v1 : Int
  v2 : Int
  v3 : Int
  v4 : Int
  v5 : Int
  v6 : Int
  v7 : Int
  v8 : Int
  deriving DecidableEq, Repr

def Vec9.dotReal (a : Vec9) (x : Fin 9 → ℝ) : ℝ :=
  (a.v0 : ℝ) * x 0 + (a.v1 : ℝ) * x 1 + (a.v2 : ℝ) * x 2 +
  (a.v3 : ℝ) * x 3 + (a.v4 : ℝ) * x 4 + (a.v5 : ℝ) * x 5 +
  (a.v6 : ℝ) * x 6 + (a.v7 : ℝ) * x 7 + (a.v8 : ℝ) * x 8

def Vec9.zero : Vec9 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def Vec9.addScaled (acc : Vec9) (c : Nat) (a : Vec9) : Vec9 :=
  let ci : Int := c
  ⟨acc.v0 + ci * a.v0, acc.v1 + ci * a.v1, acc.v2 + ci * a.v2,
   acc.v3 + ci * a.v3, acc.v4 + ci * a.v4, acc.v5 + ci * a.v5,
   acc.v6 + ci * a.v6, acc.v7 + ci * a.v7, acc.v8 + ci * a.v8⟩

lemma Vec9.dotReal_zero (x : Fin 9 → ℝ) : Vec9.zero.dotReal x = 0 := by
  simp [Vec9.zero, Vec9.dotReal]

lemma Vec9.dotReal_addScaled (acc a : Vec9) (c : Nat) (x : Fin 9 → ℝ) :
    (acc.addScaled c a).dotReal x = acc.dotReal x + (c : ℝ) * a.dotReal x := by
  simp only [Vec9.addScaled, Vec9.dotReal]
  push_cast
  ring

def rowHolds (x : Fin 9 → ℝ) (a : Vec9) (b : Int) : Prop :=
  (b : ℝ) ≤ a.dotReal x

def farkasAccum (rows : List (Vec9 × Int × Nat)) : Vec9 × Int :=
  rows.foldl (fun (acc, sb) (a, b, c) => (acc.addScaled c a, sb + (c : Int) * b)) (Vec9.zero, 0)

def checkFarkas (rows : List (Vec9 × Int × Nat)) : Bool :=
  let (s, sb) := farkasAccum rows
  s.v0 == 0 && s.v1 == 0 && s.v2 == 0 && s.v3 == 0 &&
  s.v4 == 0 && s.v5 == 0 && s.v6 == 0 && s.v7 == 0 &&
  ((s.v8 == 0 && sb > 0) || (s.v8 > 0 && sb ≥ 153 * s.v8))

lemma farkasAccum_sound (x : Fin 9 → ℝ) (rows : List (Vec9 × Int × Nat))
    (acc : Vec9) (sb : Int)
    (hinit : (sb : ℝ) ≤ acc.dotReal x)
    (hrows : ∀ r ∈ rows, rowHolds x r.1 r.2.1) :
    let res := rows.foldl (fun (acc, sb) (a, b, c) => (acc.addScaled c a, sb + (c : Int) * b)) (acc, sb)
    (res.2 : ℝ) ≤ res.1.dotReal x := by
  induction rows generalizing acc sb with
  | nil => exact hinit
  | cons r rs ih =>
    rcases r with ⟨a, b, c⟩
    simp only [List.foldl_cons]
    apply ih
    · rw [Vec9.dotReal_addScaled]
      have hr : (b : ℝ) ≤ a.dotReal x := hrows (a, b, c) List.mem_cons_self
      have hc : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
      have hmul : (c : ℝ) * (b : ℝ) ≤ (c : ℝ) * a.dotReal x := mul_le_mul_of_nonneg_left hr hc
      push_cast
      linarith
    · intro r' hr'
      exact hrows r' (List.mem_cons_of_mem _ hr')

/-- Soundness of integer-cleared Farkas certificates against `x 8 < 153`. -/
theorem checkFarkas_sound (T : SepTuple) (rows : List (Vec9 × Int × Nat))
    (hcheck : checkFarkas rows = true)
    (hrows : ∀ r ∈ rows, rowHolds T.x r.1 r.2.1) : False := by
  have hle := farkasAccum_sound T.x rows Vec9.zero 0 (by simp [Vec9.dotReal_zero]) hrows
  unfold checkFarkas farkasAccum at hcheck
  set res := rows.foldl (fun (acc, sb) (a, b, c) => (acc.addScaled c a, sb + (c : Int) * b)) (Vec9.zero, 0)
  have hres : (res.2 : ℝ) ≤ res.1.dotReal T.x := hle
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, hcase⟩
  have hdot : res.1.dotReal T.x = (res.1.v8 : ℝ) * T.x 8 := by
    simp [Vec9.dotReal, h0, h1, h2, h3, h4, h5, h6, h7]
  rw [hdot] at hres
  rcases hcase with ⟨h8, hpos⟩ | ⟨h8pos, hbd⟩
  · rw [h8] at hres
    simp only [Int.cast_zero, zero_mul] at hres
    have : (0 : ℝ) < (res.2 : ℝ) := by exact_mod_cast hpos
    linarith
  · have h8r : (0 : ℝ) < (res.1.v8 : ℝ) := by exact_mod_cast h8pos
    have hbdr : (153 : ℝ) * (res.1.v8 : ℝ) ≤ (res.2 : ℝ) := by exact_mod_cast hbd
    have hmul : (res.1.v8 : ℝ) * T.x 8 < (res.1.v8 : ℝ) * 153 :=
      mul_lt_mul_of_pos_left T.hhi h8r
    linarith

/-- Convert a mask difference `B - E` (plus optional `+ e_8`) to a `Vec9`. -/
def maskDiffVec (E B : Nat) (addM : Bool) : Vec9 :=
  let bit (m i : Nat) : Int := if Nat.testBit m i then 1 else 0
  ⟨bit B 0 - bit E 0, bit B 1 - bit E 1, bit B 2 - bit E 2,
   bit B 3 - bit E 3, bit B 4 - bit E 4, bit B 5 - bit E 5,
   bit B 6 - bit E 6, bit B 7 - bit E 7,
   bit B 8 - bit E 8 + (if addM then 1 else 0)⟩

lemma maskDiffVec_dotReal (x : Fin 9 → ℝ) (E B : Fin 512) (addM : Bool) :
    (maskDiffVec E.val B.val addM).dotReal x =
      weight x B - weight x E + (if addM then x 8 else 0) := by
  have hw : ∀ m : Fin 512, weight x m =
      (if Nat.testBit m.val 0 then x 0 else 0) +
      (if Nat.testBit m.val 1 then x 1 else 0) +
      (if Nat.testBit m.val 2 then x 2 else 0) +
      (if Nat.testBit m.val 3 then x 3 else 0) +
      (if Nat.testBit m.val 4 then x 4 else 0) +
      (if Nat.testBit m.val 5 then x 5 else 0) +
      (if Nat.testBit m.val 6 then x 6 else 0) +
      (if Nat.testBit m.val 7 then x 7 else 0) +
      (if Nat.testBit m.val 8 then x 8 else 0) := by
    intro m
    unfold weight maskSet
    rw [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_eight]
    simp only [Fin.val_zero, Fin.val_succ]
    have h1 : (1 : Fin 8).val + 1 = 2 := rfl
    have h2 : (2 : Fin 8).val + 1 = 3 := rfl
    have h3 : (3 : Fin 8).val + 1 = 4 := rfl
    have h4 : (4 : Fin 8).val + 1 = 5 := rfl
    have h5 : (5 : Fin 8).val + 1 = 6 := rfl
    have h6 : (6 : Fin 8).val + 1 = 7 := rfl
    have h7 : (7 : Fin 8).val + 1 = 8 := rfl
    have s0 : Fin.succ (0 : Fin 8) = (1 : Fin 9) := rfl
    have s1 : Fin.succ (1 : Fin 8) = (2 : Fin 9) := rfl
    have s2 : Fin.succ (2 : Fin 8) = (3 : Fin 9) := rfl
    have s3 : Fin.succ (3 : Fin 8) = (4 : Fin 9) := rfl
    have s4 : Fin.succ (4 : Fin 8) = (5 : Fin 9) := rfl
    have s5 : Fin.succ (5 : Fin 8) = (6 : Fin 9) := rfl
    have s6 : Fin.succ (6 : Fin 8) = (7 : Fin 9) := rfl
    have s7 : Fin.succ (7 : Fin 8) = (8 : Fin 9) := rfl
    simp only [h1, h2, h3, h4, h5, h6, h7, s0, s1, s2, s3, s4, s5, s6, s7]
    ring
  rw [hw B, hw E]
  unfold maskDiffVec Vec9.dotReal
  have hterm : ∀ (b1 b2 : Bool) (r : ℝ),
      (((if b1 then (1 : Int) else 0) - (if b2 then (1 : Int) else 0) : Int) : ℝ) * r =
      (if b1 then r else 0) - (if b2 then r else 0) := by
    intro b1 b2 r
    cases b1 <;> cases b2 <;> simp
  have hterm8 : ∀ (b1 b2 addM : Bool) (r : ℝ),
      (((if b1 then (1 : Int) else 0) - (if b2 then (1 : Int) else 0) +
        (if addM then (1 : Int) else 0) : Int) : ℝ) * r =
      (if b1 then r else 0) - (if b2 then r else 0) + (if addM then r else 0) := by
    intro b1 b2 addM r
    cases b1 <;> cases b2 <;> cases addM <;> simp <;> ring
  rw [hterm, hterm, hterm, hterm, hterm, hterm, hterm, hterm, hterm8]
  ring

end SubsetSums153
