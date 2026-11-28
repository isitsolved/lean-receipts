import RollerCoaster.Defs
import KCheck.Search

/-!
# Lemmas for the search

This file contains the definitions `InjOnN`, `IsOrd` and `Valid`. It contains lemmas on sorted
lists of positions and on the weight `W`. `RollerCoaster/KSound.lean` uses these lemmas.
-/

namespace RC

open Finset

/-- `f` is injective on `{0, …, N-1}`. -/
def InjOnN (f : ℕ → ℤ) (N : ℕ) : Prop := ∀ i, i < N → ∀ j, j < N → f i = f j → i = j

/-- `ord` contains the positions `0, …, m-1`, sorted by increasing value. -/
def IsOrd (f : ℕ → ℤ) (m : ℕ) (ord : List ℕ) : Prop :=
  ord.Pairwise (fun x y => f x < f y) ∧ ord.Perm (List.range m)

/-- A table entry is correct. Take a sequence of length `key.length + q`. Its first
`key.length` positions have the order `key`. Then the triples with a last position after
the prefix have a weight of at most `v`. -/
def Valid (key : List ℕ) (q v : ℕ) : Prop :=
  ∀ f : ℕ → ℤ, InjOnN f (key.length + q) → IsOrd f key.length key →
    W f 0 key.length (key.length + q) ≤ v

/-! ## First lemmas -/

theorem sumTo_eq (n : ℕ) (F : ℕ → ℕ) : sumTo n F = ∑ i ∈ range n, F i := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp [sumTo, Finset.sum_range_succ, ih]

theorem sum_range_eq_list (m : ℕ) (F : ℕ → ℕ) :
    ∑ j ∈ range m, F j = ((List.range m).map F).sum := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, List.range_succ]; simp

theorem sum_two_pow (a : ℕ) : ∑ i ∈ range a, 2 ^ i = 2 ^ a - 1 := by
  have h : ∑ i ∈ range a, 2 ^ i + 1 = 2 ^ a := by
    induction a with
    | zero => simp
    | succ a ih => rw [Finset.sum_range_succ, pow_succ]; omega
  omega

theorem ord_mem {f : ℕ → ℤ} {m : ℕ} {ord : List ℕ} (h : IsOrd f m ord) {i : ℕ} :
    i ∈ ord ↔ i < m := by
  rw [h.2.mem_iff]; simp

theorem ord_length {f : ℕ → ℤ} {m : ℕ} {ord : List ℕ} (h : IsOrd f m ord) : ord.length = m := by
  rw [h.2.length_eq]; simp

theorem sum_range_eq_ord {f : ℕ → ℤ} {m : ℕ} {ord : List ℕ} (h : IsOrd f m ord) (F : ℕ → ℕ) :
    ∑ j ∈ range m, F j = (ord.map F).sum := by
  rw [sum_range_eq_list]; exact ((h.2.map F).sum_eq).symm

/-- The order of the values is the same as the order of the ranks. -/
theorem ordLt {f : ℕ → ℤ} {m : ℕ} {ord : List ℕ} (h : IsOrd f m ord) {i j : ℕ}
    (hi : i < m) (hj : j < m) : f i < f j ↔ ord.idxOf i < ord.idxOf j := by
  have hi' := (ord_mem h).2 hi
  have hj' := (ord_mem h).2 hj
  have key : ∀ a b, a ∈ ord → b ∈ ord → ord.idxOf a < ord.idxOf b → f a < f b := by
    intro a b ha hb hab
    have h1 := List.pairwise_iff_getElem.1 h.1 (ord.idxOf a) (ord.idxOf b)
      (List.idxOf_lt_length_iff.2 ha) (List.idxOf_lt_length_iff.2 hb) hab
    simpa [List.getElem_idxOf] using h1
  constructor
  · intro hlt
    by_contra hcon
    rcases Nat.lt_or_ge (ord.idxOf j) (ord.idxOf i) with h2 | h2
    · exact absurd (key j i hj' hi' h2) (not_lt.2 hlt.le)
    · have h3 : ord.idxOf i = ord.idxOf j := by omega
      have h4 : i = j := (List.idxOf_inj hi').1 h3
      subst h4; exact lt_irrefl _ hlt
  · exact key i j hi' hj'

theorem not_lt_of_sorted_tail {f : ℕ → ℤ} {v : ℤ} {j : ℕ} {t : List ℕ}
    (h : (j :: t).Pairwise (fun x y => f x < f y)) (hv : ¬ f j < v) :
    ∀ y ∈ t, ¬ f y < v := by
  intro y hy hyv
  have := (List.pairwise_cons.1 h).1 y hy
  exact hv (lt_trans this hyv)

theorem mem_insertAt {l : List ℕ} {s x y : ℕ} : y ∈ insertAt l s x ↔ y = x ∨ y ∈ l := by
  unfold insertAt
  rw [List.mem_append, List.mem_cons]
  constructor
  · rintro (h | h | h)
    · exact Or.inr (List.mem_of_mem_take h)
    · exact Or.inl h
    · exact Or.inr (List.mem_of_mem_drop h)
  · rintro (h | h)
    · exact Or.inr (Or.inl h)
    · rw [← List.take_append_drop s l, List.mem_append] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

theorem insertAt_perm (l : List ℕ) (s x : ℕ) : (insertAt l s x).Perm (x :: l) := by
  unfold insertAt
  have h1 : (l.take s ++ x :: l.drop s).Perm (x :: (l.take s ++ l.drop s)) :=
    List.perm_middle
  rwa [List.take_append_drop] at h1

theorem insertAt_cons_succ (j : ℕ) (t : List ℕ) (s x : ℕ) :
    insertAt (j :: t) (s + 1) x = j :: insertAt t s x := by
  simp [insertAt]

theorem insertAt_zero (l : List ℕ) (x : ℕ) : insertAt l 0 x = x :: l := by
  simp [insertAt]

theorem pairwise_insertAt (f : ℕ → ℤ) (x : ℕ) :
    ∀ l : List ℕ, l.Pairwise (fun a b => f a < f b) → (∀ y ∈ l, f y ≠ f x) →
      (insertAt l (l.countP (fun j => decide (f j < f x))) x).Pairwise (fun a b => f a < f b)
  | [], _, _ => by simp [insertAt]
  | j :: t, h, hne => by
    by_cases hv : f j < f x
    · have ih := pairwise_insertAt f x t (List.pairwise_cons.1 h).2
        (fun y hy => hne y (List.mem_cons_of_mem _ hy))
      rw [List.countP_cons_of_pos (by simpa using hv), insertAt_cons_succ]
      refine List.pairwise_cons.2 ⟨?_, ih⟩
      intro y hy
      rcases mem_insertAt.1 hy with rfl | hy
      · exact hv
      · exact (List.pairwise_cons.1 h).1 y hy
    · have ht := not_lt_of_sorted_tail h hv
      have hc : (j :: t).countP (fun j => decide (f j < f x)) = 0 := by
        rw [List.countP_eq_zero]
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · simpa using hv
        · simpa using ht y hy
      rw [hc, insertAt_zero]
      refine List.pairwise_cons.2 ⟨?_, h⟩
      intro y hy
      have h1 : ¬ f y < f x := by
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hv
        · exact ht y hy
      have h2 : f y ≠ f x := hne y hy
      omega

theorem isOrd_insert {f : ℕ → ℤ} {m : ℕ} {ord : List ℕ} (h : IsOrd f m ord)
    (hne : ∀ j, j < m → f j ≠ f m) :
    IsOrd f (m + 1) (insertAt ord (ord.countP (fun j => decide (f j < f m))) m) := by
  refine ⟨pairwise_insertAt f m ord h.1 (fun y hy => hne y ((ord_mem h).1 hy)), ?_⟩
  refine (insertAt_perm _ _ _).trans ?_
  rw [List.range_succ]
  exact (List.Perm.cons m h.2).trans (List.perm_append_singleton m (List.range m)).symm

/-! ## Weights -/

/-- The inner sum of `W` for one last position `k`. -/
def In (f : ℕ → ℤ) (a k : ℕ) : ℕ :=
  ∑ j ∈ range k, ∑ i ∈ range j, if a ≤ i then 2 ^ (i - a) * X (f i) (f j) (f k) else 0

theorem W_eq (f : ℕ → ℤ) (a m N : ℕ) :
    W f a m N = ∑ k ∈ Ico m N, 2 ^ (N - 1 - k) * In f a k := rfl

/-- The weight of the triples `i < j < m`, `i < a`, with a last entry of value `v`. -/
def T (f : ℕ → ℤ) (a m : ℕ) (v : ℤ) : ℕ :=
  ∑ j ∈ range m, ∑ i ∈ range j, if i < a then 2 ^ i * X (f i) (f j) v else 0

theorem In_zero_eq_T (f : ℕ → ℤ) (m : ℕ) : In f 0 m = T f m m (f m) := by
  unfold In T
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  have : i < m := lt_trans (mem_range.1 hi) (mem_range.1 hj)
  simp [this]

theorem X_le_one (a b c : ℤ) : X a b c ≤ 1 := by
  unfold X
  split <;> omega

theorem In_split (f : ℕ → ℤ) {a m k : ℕ} (ham : a ≤ m) (hmk : m ≤ k) :
    In f 0 k ≤ T f a m (f k) + (k - m) * (2 ^ a - 1) + 2 ^ a * In f a k := by
  have hA : In f 0 k = (∑ j ∈ range k, ∑ i ∈ range j,
      if i < a then 2 ^ i * X (f i) (f j) (f k) else 0) + 2 ^ a * In f a k := by
    unfold In
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hia : i < a
    · have h2 : ¬ a ≤ i := by omega
      simp [hia, h2]
    · have h2 : a ≤ i := by omega
      have h3 : 2 ^ i = 2 ^ a * 2 ^ (i - a) := by
        rw [← pow_add]; congr 1; omega
      simp [hia, h2, h3, mul_assoc]
  rw [hA]
  apply Nat.add_le_add_right
  rw [← Finset.sum_range_add_sum_Ico _ hmk]
  apply Nat.add_le_add (le_refl _)
  calc ∑ j ∈ Ico m k, ∑ i ∈ range j, (if i < a then 2 ^ i * X (f i) (f j) (f k) else 0)
      ≤ ∑ j ∈ Ico m k, (2 ^ a - 1) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : a ≤ j := le_trans ham (Finset.mem_Ico.1 hj).1
        calc ∑ i ∈ range j, (if i < a then 2 ^ i * X (f i) (f j) (f k) else 0)
            ≤ ∑ i ∈ range j, (if i < a then 2 ^ i else 0) := by
              apply Finset.sum_le_sum
              intro i _
              by_cases hia : i < a
              · simp only [hia, if_true]
                calc 2 ^ i * X (f i) (f j) (f k) ≤ 2 ^ i * 1 :=
                      Nat.mul_le_mul_left _ (X_le_one _ _ _)
                  _ = 2 ^ i := by simp
              · simp [hia]
          _ = ∑ i ∈ (range j).filter (fun i => i < a), 2 ^ i := by rw [Finset.sum_filter]
          _ ≤ ∑ i ∈ range a, 2 ^ i := by
              apply Finset.sum_le_sum_of_subset
              intro i hi
              simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
              exact hi.2
          _ = 2 ^ a - 1 := sum_two_pow a
    _ = (k - m) * (2 ^ a - 1) := by simp [Finset.sum_const, Nat.card_Ico]

theorem In_shift (f : ℕ → ℤ) (a k : ℕ) : In f a (a + k) = In (fun i => f (a + i)) 0 k := by
  unfold In
  rw [Finset.sum_range_add]
  have h0 : ∑ j ∈ range a, ∑ i ∈ range j,
      (if a ≤ i then 2 ^ (i - a) * X (f i) (f j) (f (a + k)) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    apply Finset.sum_eq_zero
    intro i hi
    have h1 := mem_range.1 hi
    have h2 := mem_range.1 hj
    have h3 : ¬ a ≤ i := by omega
    simp [h3]
  rw [h0, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_range_add]
  have h1 : ∑ i ∈ range a,
      (if a ≤ i then 2 ^ (i - a) * X (f i) (f (a + j)) (f (a + k)) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have h1 := mem_range.1 hi
    have h3 : ¬ a ≤ i := by omega
    simp [h3]
  rw [h1, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem W_shift (f : ℕ → ℤ) (a r n : ℕ) :
    W f a (a + r) (a + n) = W (fun i => f (a + i)) 0 r n := by
  rw [W_eq, W_eq, Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
  have e0 : a + n - (a + r) = n - r := by omega
  rw [e0]
  apply Finset.sum_congr rfl
  intro t _
  have e : a + r + t = a + (r + t) := by omega
  rw [e, In_shift]
  congr 2
  omega

theorem filter_map_range (a r : ℕ) :
    ((List.range (a + r)).filter (fun x => decide (a ≤ x))).map (fun x => x - a)
      = List.range r := by
  induction r with
  | zero =>
    have : (List.range a).filter (fun x => decide (a ≤ x)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      have := List.mem_range.1 hx
      simp; omega
    simp [this]
  | succ r ih =>
    rw [← Nat.add_assoc, List.range_succ, List.filter_append, List.map_append, ih, List.range_succ]
    simp

theorem isOrd_window {f : ℕ → ℤ} {m : ℕ} {ord : List ℕ} (h : IsOrd f m ord) {a : ℕ}
    (ham : a ≤ m) :
    IsOrd (fun i => f (a + i)) (m - a)
      ((ord.filter (fun x => decide (a ≤ x))).map (fun x => x - a)) := by
  constructor
  · rw [List.pairwise_map]
    have h1 := h.1.filter (fun x => decide (a ≤ x))
    refine List.Pairwise.imp_of_mem ?_ h1
    intro x y hx hy hxy
    have hx' : a ≤ x := by simpa using (List.mem_filter.1 hx).2
    have hy' : a ≤ y := by simpa using (List.mem_filter.1 hy).2
    show f (a + (x - a)) < f (a + (y - a))
    rw [Nat.add_sub_cancel' hx', Nat.add_sub_cancel' hy']
    exact hxy
  · have h2 := (h.2.filter (fun x => decide (a ≤ x))).map (fun x => x - a)
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ham
    rw [filter_map_range] at h2
    simpa using h2

theorem W_empty (f : ℕ → ℤ) {m N : ℕ} (h : N ≤ m) : W f 0 m N = 0 := by
  rw [W_eq, Finset.Ico_eq_empty (by omega)]
  simp

end RC
