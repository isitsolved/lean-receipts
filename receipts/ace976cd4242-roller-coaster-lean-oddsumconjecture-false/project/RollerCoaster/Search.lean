import RollerCoaster.Defs
import RCCheck.Check

/-!
# A verified branch-and-bound search for an upper bound on `W`

Positions `0, 1, 2, …` are placed from left to right. A node of the search is the list `ord`
of the positions placed so far, sorted by value (`IsOrd`). Placing the next position means
choosing its slot in `ord`.

`search` returns `true` only if every sequence whose first positions are ordered like `ord`
has remaining weight at most `budget` (`search_sound`). A node is closed either because no
position is left, or by a bound that combines

* a table entry for the last `r` placed positions (a smaller instance of the same problem,
  justified by `Valid`), and
* an elementary bound on the triples whose leftmost position lies before that window.
-/

namespace RC

open Finset

/-- `f` is injective on `{0, …, N-1}`. -/
def InjOnN (f : ℕ → ℤ) (N : ℕ) : Prop := ∀ i, i < N → ∀ j, j < N → f i = f j → i = j

/-- `ord` lists the positions `0, …, m-1` in increasing order of their values. -/
def IsOrd (f : ℕ → ℤ) (m : ℕ) (ord : List ℕ) : Prop :=
  ord.Pairwise (fun x y => f x < f y) ∧ ord.Perm (List.range m)

/-- A table entry: every sequence of length `key.length + q` whose first `key.length`
positions are ordered like `key` has weight at most `v` on the triples that end after
the prefix. -/
def Valid (key : List ℕ) (q v : ℕ) : Prop :=
  ∀ f : ℕ → ℤ, InjOnN f (key.length + q) → IsOrd f key.length key →
    W f 0 key.length (key.length + q) ≤ v

/-! ## Basic lemmas -/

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

/-- The order of values is the order of ranks. -/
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

theorem ranks_getD (ord : List ℕ) (i : ℕ) (hi : i < ord.length) :
    (ranks ord).getD i 0 = ord.idxOf i := by
  simp [ranks, Array.getD, hi]

/-! ## Slots -/

theorem slotVal_cons_succ (D U : ℕ → ℕ) (j : ℕ) (t : List ℕ) (s : ℕ) :
    slotVal D U (j :: t) (s + 1) = D j + slotVal D U t s := by
  simp [slotVal, add_assoc]

theorem slotVal_zero (D U : ℕ → ℕ) (l : List ℕ) : slotVal D U l 0 = (l.map U).sum := by
  simp [slotVal]

theorem not_lt_of_sorted_tail {f : ℕ → ℤ} {v : ℤ} {j : ℕ} {t : List ℕ}
    (h : (j :: t).Pairwise (fun x y => f x < f y)) (hv : ¬ f j < v) :
    ∀ y ∈ t, ¬ f y < v := by
  intro y hy hyv
  have := (List.pairwise_cons.1 h).1 y hy
  exact hv (lt_trans this hyv)

theorem slot_eq (f : ℕ → ℤ) (v : ℤ) (D U : ℕ → ℕ) :
    ∀ l : List ℕ, l.Pairwise (fun x y => f x < f y) →
      (l.map (fun j => if f j < v then D j else U j)).sum
        = slotVal D U l (l.countP (fun j => decide (f j < v)))
  | [], _ => by simp [slotVal]
  | j :: t, h => by
    by_cases hv : f j < v
    · have ih := slot_eq f v D U t (List.pairwise_cons.1 h).2
      rw [List.countP_cons_of_pos (by simpa using hv), slotVal_cons_succ, ← ih]
      simp [hv]
    · have ht := not_lt_of_sorted_tail h hv
      have hc : (j :: t).countP (fun j => decide (f j < v)) = 0 := by
        rw [List.countP_eq_zero]
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · simpa using hv
        · simpa using ht y hy
      rw [hc, slotVal_zero]
      have hmap : t.map (fun j => if f j < v then D j else U j) = t.map U := by
        apply List.map_congr_left
        intro y hy
        simp [ht y hy]
      simp [hv, hmap]

theorem slot_le (f : ℕ → ℤ) (v : ℤ) (D U : ℕ → ℕ) :
    ∀ l : List ℕ, l.Pairwise (fun x y => f x < f y) →
      (l.map (fun j => if f j < v then D j else U j)).sum ≤ maxSlot D U l
  | [], _ => by simp [maxSlot]
  | j :: t, h => by
    by_cases hv : f j < v
    · have ih := slot_le f v D U t (List.pairwise_cons.1 h).2
      have : ((j :: t).map (fun j => if f j < v then D j else U j)).sum
          = D j + (t.map (fun j => if f j < v then D j else U j)).sum := by simp [hv]
      rw [this, maxSlot]
      exact le_trans (Nat.add_le_add_left ih _) (le_max_right _ _)
    · have ht := not_lt_of_sorted_tail h hv
      have hmap : t.map (fun j => if f j < v then D j else U j) = t.map U := by
        apply List.map_congr_left
        intro y hy
        simp [ht y hy]
      have : ((j :: t).map (fun j => if f j < v then D j else U j)).sum
          = U j + (t.map U).sum := by simp [hv, hmap]
      rw [this, maxSlot]
      exact le_max_left _ _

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

/-- Inner sum of `W` for a fixed right end `k`. -/
def In (f : ℕ → ℤ) (a k : ℕ) : ℕ :=
  ∑ j ∈ range k, ∑ i ∈ range j, if a ≤ i then 2 ^ (i - a) * X (f i) (f j) (f k) else 0

theorem W_eq (f : ℕ → ℤ) (a m N : ℕ) :
    W f a m N = ∑ k ∈ Ico m N, 2 ^ (N - 1 - k) * In f a k := rfl

/-- Triples `i < j < m`, `i < a`, against a right end of value `v`. -/
def T (f : ℕ → ℤ) (a m : ℕ) (v : ℤ) : ℕ :=
  ∑ j ∈ range m, ∑ i ∈ range j, if i < a then 2 ^ i * X (f i) (f j) v else 0

theorem T_eq {f : ℕ → ℤ} {m : ℕ} {ord : List ℕ} (h : IsOrd f m ord) (rk : ℕ → ℕ)
    (hrk : ∀ i, i < m → rk i = ord.idxOf i) (a : ℕ) (v : ℤ) :
    T f a m v = (ord.map (fun j => if f j < v then Dc rk a j else Uc rk a j)).sum := by
  unfold T
  rw [sum_range_eq_ord h]
  congr 1
  apply List.map_congr_left
  intro j hj
  have hjm := (ord_mem h).1 hj
  have hsum : ∀ (G : ℕ → ℕ),
      (∀ i, i < j → (if i < a then 2 ^ i * X (f i) (f j) v else 0) = G i) →
      ∑ i ∈ range j, (if i < a then 2 ^ i * X (f i) (f j) v else 0) = sumTo j G := by
    intro G hG
    rw [sumTo_eq]
    exact Finset.sum_congr rfl (fun i hi => hG i (Finset.mem_range.1 hi))
  have hiff : ∀ i, i < j → (rk i < rk j ↔ f i < f j) := by
    intro i hi
    rw [hrk i (lt_trans hi hjm), hrk j hjm]
    exact (ordLt h (lt_trans hi hjm) hjm).symm
  by_cases hv : f j < v
  · rw [if_pos hv]
    unfold Dc
    apply hsum
    intro i hi
    by_cases hia : i < a <;> by_cases hij : f i < f j <;> simp [X, hv, hij, hiff i hi, hia, Nat.one_shiftLeft]
  · rw [if_neg hv]
    unfold Uc
    apply hsum
    intro i hi
    by_cases hia : i < a <;> by_cases hij : f i < f j <;> simp [X, hv, hij, hiff i hi, hia, Nat.one_shiftLeft]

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

/-! ## Soundness -/

theorem bound_sound (lookup : List ℕ → ℕ → Option ℕ) (N : ℕ)
    (hT : ∀ key q v, lookup key q = some v → key.length + q < N → Valid key q v)
    {f : ℕ → ℤ} {ord : List ℕ} (hinj : InjOnN f N) (h : IsOrd f ord.length ord)
    (hN : ord.length ≤ N) (rk : ℕ → ℕ) (hrk : ∀ i, i < ord.length → rk i = ord.idxOf i)
    (budget r : ℕ) (hb : boundOK lookup N ord rk budget r = true) :
    W f 0 ord.length N ≤ budget := by
  unfold boundOK at hb
  by_cases hr : r < ord.length
  · rw [if_pos hr] at hb
    split at hb
    · exact absurd hb (by simp)
    · rename_i v heq
      have hb' := of_decide_eq_true hb
      have ham : ord.length - r ≤ ord.length := Nat.sub_le _ _
      have hko := isOrd_window h ham
      have hkl := ord_length hko
      have hvalid := hT _ _ _ heq (by rw [hkl]; omega)
      have hW := hvalid (fun i => f (ord.length - r + i))
        (by
          intro i hi j hj e
          rw [hkl] at hi hj
          have := hinj _ (by omega) _ (by omega) e
          omega)
        (by rw [hkl]; exact hko)
      rw [hkl, ← W_shift] at hW
      have e1 : ord.length - r + (ord.length - (ord.length - r)) = ord.length := by omega
      have e2 : ord.length - r + (ord.length - (ord.length - r) + (N - ord.length)) = N := by
        omega
      rw [e1, e2] at hW
      refine le_trans ?_ hb'
      refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hW) _)
      have hfar : ∑ t ∈ range (N - ord.length), 2 ^ (N - 1 - ord.length - t) *
            (maxSlot (Dc rk (ord.length - r)) (Uc rk (ord.length - r)) ord
              + t * (2 ^ (ord.length - r) - 1))
          = ∑ k ∈ Ico ord.length N, 2 ^ (N - 1 - k) *
            (maxSlot (Dc rk (ord.length - r)) (Uc rk (ord.length - r)) ord
              + (k - ord.length) * (2 ^ (ord.length - r) - 1)) := by
        rw [Finset.sum_Ico_eq_sum_range]
        apply Finset.sum_congr rfl
        intro t _
        rw [Nat.sub_sub, Nat.add_sub_cancel_left]
      rw [sumTo_eq, hfar, W_eq, W_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
      · apply Finset.sum_le_sum
        intro k hk
        have hmk := (Finset.mem_Ico.1 hk).1
        have h1 := In_split f ham hmk
        have h2 : T f (ord.length - r) ord.length (f k)
            ≤ maxSlot (Dc rk (ord.length - r)) (Uc rk (ord.length - r)) ord := by
          rw [T_eq h rk hrk]
          exact slot_le f (f k) _ _ ord h.1
        calc 2 ^ (N - 1 - k) * In f 0 k
            ≤ 2 ^ (N - 1 - k) * (maxSlot (Dc rk (ord.length - r)) (Uc rk (ord.length - r)) ord
                + (k - ord.length) * (2 ^ (ord.length - r) - 1)
                + 2 ^ (ord.length - r) * In f (ord.length - r) k) :=
              Nat.mul_le_mul_left _ (le_trans h1 (by omega))
          _ = _ := by ring
  · rw [if_neg hr] at hb
    exact absurd hb (by simp)

theorem W_empty (f : ℕ → ℤ) {m N : ℕ} (h : N ≤ m) : W f 0 m N = 0 := by
  rw [W_eq, Finset.Ico_eq_empty (by omega)]
  simp

theorem closed_sound (lookup : List ℕ → ℕ → Option ℕ) (N R : ℕ)
    (hT : ∀ key q v, lookup key q = some v → key.length + q < N → Valid key q v)
    {f : ℕ → ℤ} {ord : List ℕ} (hinj : InjOnN f N) (h : IsOrd f ord.length ord)
    (budget : ℕ) (hc : closed lookup N R ord budget = true) :
    W f 0 ord.length N ≤ budget := by
  by_cases hN : N ≤ ord.length
  · rw [W_empty f hN]; exact Nat.zero_le _
  · unfold closed at hc
    have hd : decide (N ≤ ord.length) = false := by simpa using hN
    rw [hd, Bool.false_or] at hc
    obtain ⟨r, _, hr⟩ := List.any_eq_true.1 hc
    exact bound_sound lookup N hT hinj h (by omega) _ (fun i hi => ranks_getD ord i hi) budget r hr

theorem search_sound (lookup : List ℕ → ℕ → Option ℕ) (N R : ℕ)
    (hT : ∀ key q v, lookup key q = some v → key.length + q < N → Valid key q v) :
    ∀ (fuel : ℕ) (ord : List ℕ) (budget : ℕ), search lookup N R fuel ord budget = true →
      ∀ f : ℕ → ℤ, InjOnN f N → IsOrd f ord.length ord → W f 0 ord.length N ≤ budget
  | 0, ord, budget, hs, f, hinj, h => closed_sound lookup N R hT hinj h budget hs
  | fuel + 1, ord, budget, hs, f, hinj, h => by
    rw [search, Bool.or_eq_true] at hs
    rcases hs with hs | hs
    · exact closed_sound lookup N R hT hinj h budget hs
    · by_cases hN : N ≤ ord.length
      · rw [W_empty f hN]; exact Nat.zero_le _
      · have hmN : ord.length < N := by omega
        unfold children at hs
        rw [List.all_eq_true] at hs
        have hs1 := hs (ord.countP (fun j => decide (f j < f ord.length)))
          (List.mem_range.2 (Nat.lt_succ_of_le List.countP_le_length))
        rw [Bool.and_eq_true] at hs1
        obtain ⟨hc, hrec⟩ := hs1
        have hc := of_decide_eq_true hc
        have hne : ∀ j, j < ord.length → f j ≠ f ord.length := by
          intro j hj e
          have := hinj j (by omega) _ hmN e
          omega
        have hord' := isOrd_insert h hne
        have hlen := ord_length hord'
        have ih := search_sound lookup N R hT fuel _ _ hrec f hinj (by rw [hlen]; exact hord')
        rw [hlen] at ih
        have hval : ((ord.map (Dc (fun i => (ranks ord).getD i 0) ord.length)).take
              (ord.countP (fun j => decide (f j < f ord.length)))).sum
            + ((ord.map (Uc (fun i => (ranks ord).getD i 0) ord.length)).drop
              (ord.countP (fun j => decide (f j < f ord.length)))).sum = In f 0 ord.length := by
          rw [In_zero_eq_T, T_eq h _ (fun i hi => ranks_getD ord i hi) ord.length (f ord.length),
            slot_eq f (f ord.length) _ _ ord h.1]
          simp [slotVal, List.map_take, List.map_drop]
        rw [hval] at hc ih
        rw [W_eq, Finset.sum_eq_sum_Ico_succ_bot hmN, ← W_eq]
        omega

end RC
