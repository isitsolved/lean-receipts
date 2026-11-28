import RollerCoaster.Search

/-!
# The search in `KCheck/Search.lean` is sound

`Inv f m st` says that the state `st` is correct for the sequence `f` and the first `m`
positions. `ksearch_sound` says that `search` gives `true` only if the bound is correct.
`expand_sound` says the same for `expand`.
-/

namespace RC

open Finset

/-! ## Binary sums -/

theorem bsum_lt (b : ℕ → ℕ) (hb : ∀ i, b i = 0 ∨ b i = 2 ^ i) (p : ℕ) :
    ∑ i ∈ range p, b i < 2 ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, pow_succ]
    rcases hb p with h | h <;> omega

theorem bsum_mod (b : ℕ → ℕ) (hb : ∀ i, b i = 0 ∨ b i = 2 ^ i) (p a : ℕ) :
    (∑ i ∈ range p, b i) % 2 ^ a = ∑ i ∈ range p, if i < a then b i else 0 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    by_cases hpa : p < a
    · have h1 := bsum_lt b hb p
      have h2 : 2 ^ (p + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hpa
      rw [pow_succ] at h2
      have hlt : ∑ i ∈ range p, b i + b p < 2 ^ a := by
        rcases hb p with h | h <;> omega
      rw [Nat.mod_eq_of_lt hlt, if_pos hpa]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have := Finset.mem_range.1 hi
      rw [if_pos (by omega)]
    · rw [if_neg hpa, add_zero, ← ih]
      have hdvd : 2 ^ a ∣ b p := by
        rcases hb p with h | h
        · rw [h]; exact dvd_zero _
        · rw [h]; exact pow_dvd_pow 2 (by omega)
      obtain ⟨k, hk⟩ := hdvd
      rw [hk, Nat.add_mul_mod_self_left]

/-- The sum of `2 ^ i` over the positions `i < p` with a value that is not below the value
of `p`. -/
def Dsem (f : ℕ → ℤ) (p : ℕ) : ℕ := ∑ i ∈ range p, if f i < f p then 0 else 2 ^ i

/-- The sum of `2 ^ i` over the positions `i < p` with a value below the value of `p`. -/
def Usem (f : ℕ → ℤ) (p : ℕ) : ℕ := ∑ i ∈ range p, if f i < f p then 2 ^ i else 0

theorem D_add_U (f : ℕ → ℤ) (p : ℕ) : Dsem f p + Usem f p = 2 ^ p - 1 := by
  rw [← sum_two_pow, Dsem, Usem, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

theorem U_eq (f : ℕ → ℤ) (p : ℕ) : 2 ^ p - 1 - Dsem f p = Usem f p := by
  have := D_add_U f p
  omega

theorem Dsem_mod (f : ℕ → ℤ) (p a : ℕ) :
    Dsem f p % 2 ^ a = ∑ i ∈ range p, if i < a then (if f i < f p then 0 else 2 ^ i) else 0 :=
  bsum_mod _ (fun i => by split <;> simp) p a

theorem Usem_mod (f : ℕ → ℤ) (p a : ℕ) :
    Usem f p % 2 ^ a = ∑ i ∈ range p, if i < a then (if f i < f p then 2 ^ i else 0) else 0 :=
  bsum_mod _ (fun i => by split <;> simp) p a

/-- The weight `T` in terms of `Dsem` and `Usem`. -/
theorem T_sem (f : ℕ → ℤ) (a m : ℕ) (v : ℤ) :
    T f a m v = ∑ j ∈ range m, if f j < v then Dsem f j % 2 ^ a else Usem f j % 2 ^ a := by
  unfold T
  apply Finset.sum_congr rfl
  intro j _
  by_cases hv : f j < v
  · rw [if_pos hv, Dsem_mod]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hia : i < a <;> by_cases hij : f i < f j <;> simp [X, hv, hij, hia]
  · rw [if_neg hv, Usem_mod]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hia : i < a <;> by_cases hij : f i < f j <;> simp [X, hv, hij, hia]

theorem In_sem (f : ℕ → ℤ) (m : ℕ) :
    In f 0 m = ∑ j ∈ range m, if f j < f m then Dsem f j else Usem f j := by
  unfold In
  apply Finset.sum_congr rfl
  intro j _
  by_cases hv : f j < f m
  · rw [if_pos hv, Dsem]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hij : f i < f j <;> simp [X, hv, hij]
  · rw [if_neg hv, Usem]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hij : f i < f j <;> simp [X, hv, hij]

/-! ## States -/

/-- The state `st` is correct for `f` and the first `m` positions. -/
def Inv (f : ℕ → ℤ) (m : ℕ) (st : St) : Prop :=
  IsOrd f m (st.map Prod.fst) ∧ ∀ e ∈ st, e.2 = Dsem f e.1

theorem inv_sum {f : ℕ → ℤ} {m : ℕ} {st : St} (h : Inv f m st) (G : ℕ → ℕ) :
    ∑ j ∈ range m, G j = (st.map (fun e => G e.1)).sum := by
  rw [sum_range_eq_ord h.1 G, List.map_map]
  rfl

theorem inv_mem {f : ℕ → ℤ} {m : ℕ} {st : St} (h : Inv f m st) {e : ℕ × ℕ} (he : e ∈ st) :
    e.1 < m :=
  (ord_mem h.1).1 (List.mem_map_of_mem he)

theorem inv_sorted {f : ℕ → ℤ} {m : ℕ} {st : St} (h : Inv f m st) :
    st.Pairwise (fun x y => f x.1 < f y.1) := by
  have := h.1.1
  rwa [List.pairwise_map] at this

theorem inv_length {f : ℕ → ℤ} {m : ℕ} {st : St} (h : Inv f m st) : st.length = m := by
  have := ord_length h.1
  simpa using this

/-! ## The bound of a node -/

theorem ms_fst (a : ℕ) :
    ∀ st : St, (ms a st).1 = (st.map (fun e => (2 ^ e.1 - 1 - e.2) % 2 ^ a)).sum
  | [] => by simp [ms]
  | (p, d) :: t => by simp [ms, ms_fst a t]

theorem ms_le (f : ℕ → ℤ) (v : ℤ) (a : ℕ) :
    ∀ st : St, st.Pairwise (fun x y => f x.1 < f y.1) →
      (st.map (fun e => if f e.1 < v then e.2 % 2 ^ a else (2 ^ e.1 - 1 - e.2) % 2 ^ a)).sum
        ≤ (ms a st).2
  | [], _ => by simp [ms]
  | (p, d) :: t, h => by
    have hp := List.pairwise_cons.1 h
    by_cases hv : f p < v
    · have ih := ms_le f v a t hp.2
      have e : (((p, d) :: t).map
          (fun e => if f e.1 < v then e.2 % 2 ^ a else (2 ^ e.1 - 1 - e.2) % 2 ^ a)).sum
          = d % 2 ^ a + (t.map
          (fun e => if f e.1 < v then e.2 % 2 ^ a else (2 ^ e.1 - 1 - e.2) % 2 ^ a)).sum := by
        simp [hv]
      rw [e]
      simp only [ms]
      exact le_trans (Nat.add_le_add_left ih _) (le_max_right _ _)
    · have ht : ∀ y ∈ t, ¬ f y.1 < v := fun y hy hyv => hv (lt_trans (hp.1 y hy) hyv)
      have hmap : t.map
          (fun e => if f e.1 < v then e.2 % 2 ^ a else (2 ^ e.1 - 1 - e.2) % 2 ^ a)
          = t.map (fun e => (2 ^ e.1 - 1 - e.2) % 2 ^ a) := by
        apply List.map_congr_left
        intro y hy
        simp [ht y hy]
      have e : (((p, d) :: t).map
          (fun e => if f e.1 < v then e.2 % 2 ^ a else (2 ^ e.1 - 1 - e.2) % 2 ^ a)).sum
          = (2 ^ p - 1 - d) % 2 ^ a + (ms a t).1 := by
        simp [hv, hmap, ms_fst]
      rw [e]
      simp only [ms]
      exact le_max_left _ _

theorem win_eq (a : ℕ) :
    ∀ st : St, win a st
      = ((st.map Prod.fst).filter (fun x => decide (a ≤ x))).map (fun x => x - a)
  | [] => by simp [win]
  | (p, d) :: t => by
    by_cases h : a ≤ p <;> simp [win, h, win_eq a t]

theorem geo1 (q : ℕ) : ∑ t ∈ range q, 2 ^ (q - 1 - t) + 1 = 2 ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h : ∑ t ∈ range q, 2 ^ (q + 1 - 1 - t) = 2 * ∑ t ∈ range q, 2 ^ (q - 1 - t) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      have := Finset.mem_range.1 ht
      rw [← pow_succ']
      congr 1
      omega
    rw [Finset.sum_range_succ, h, pow_succ]
    simp
    omega

theorem geo2 (q : ℕ) : ∑ t ∈ range q, t * 2 ^ (q - 1 - t) + q + 1 = 2 ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h : ∑ t ∈ range q, t * 2 ^ (q + 1 - 1 - t)
        = 2 * ∑ t ∈ range q, t * 2 ^ (q - 1 - t) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      have := Finset.mem_range.1 ht
      have e : q + 1 - 1 - t = (q - 1 - t) + 1 := by omega
      rw [e, pow_succ]
      ring
    rw [Finset.sum_range_succ, h, pow_succ]
    simp
    omega

theorem far_closed (M c m N : ℕ) :
    M * (2 ^ (N - m) - 1) + c * (2 ^ (N - m) - (N - m) - 1)
      = ∑ k ∈ Ico m N, 2 ^ (N - 1 - k) * (M + (k - m) * c) := by
  rw [Finset.sum_Ico_eq_sum_range]
  have e1 : ∑ t ∈ range (N - m), 2 ^ (N - 1 - (m + t)) * (M + (m + t - m) * c)
      = ∑ t ∈ range (N - m), (M * 2 ^ (N - m - 1 - t) + c * (t * 2 ^ (N - m - 1 - t))) := by
    apply Finset.sum_congr rfl
    intro t _
    have e : N - 1 - (m + t) = N - m - 1 - t := by omega
    rw [e, Nat.add_sub_cancel_left]
    ring
  rw [e1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have g1 := geo1 (N - m)
  have g2 := geo2 (N - m)
  have h1 : 2 ^ (N - m) - 1 = ∑ t ∈ range (N - m), 2 ^ (N - m - 1 - t) := by omega
  have h2 : 2 ^ (N - m) - (N - m) - 1 = ∑ t ∈ range (N - m), t * 2 ^ (N - m - 1 - t) := by omega
  rw [h1, h2]

/-- The table entries for smaller instances are correct. -/
def Hyp (N : ℕ) : Prop :=
  ∀ key q v, lookup key q = some v → key.length + q < N → Valid key q v

theorem kbound_sound {N : ℕ} (hT : Hyp N) {f : ℕ → ℤ} {m : ℕ} {st : St}
    (hinj : InjOnN f N) (h : Inv f m st) (hN : m ≤ N) (budget r : ℕ)
    (hb : boundOK N m st budget r = true) : W f 0 m N ≤ budget := by
  unfold boundOK at hb
  by_cases hr : r < m
  · rw [if_pos hr] at hb
    split at hb
    · exact absurd hb (by simp)
    · rename_i v heq
      have hb' := of_decide_eq_true hb
      have ham : m - r ≤ m := Nat.sub_le _ _
      rw [win_eq] at heq
      have hko := isOrd_window h.1 ham
      have hkl := ord_length hko
      have hvalid := hT _ _ _ heq (by rw [hkl]; omega)
      have hW := hvalid (fun i => f (m - r + i))
        (by
          intro i hi j hj e
          rw [hkl] at hi hj
          have := hinj _ (by omega) _ (by omega) e
          omega)
        (by rw [hkl]; exact hko)
      rw [hkl, ← W_shift] at hW
      have e1 : m - r + (m - (m - r)) = m := by omega
      have e2 : m - r + (m - (m - r) + (N - m)) = N := by omega
      rw [e1, e2] at hW
      refine le_trans ?_ hb'
      refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hW) _)
      rw [far_closed _ _ m N, W_eq, W_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro k hk
      have hmk := (Finset.mem_Ico.1 hk).1
      have h1 := In_split f ham hmk
      have h2 : T f (m - r) m (f k) ≤ (ms (m - r) st).2 := by
        rw [T_sem, inv_sum h
          (fun j => if f j < f k then Dsem f j % 2 ^ (m - r) else Usem f j % 2 ^ (m - r))]
        refine le_trans (le_of_eq ?_) (ms_le f (f k) (m - r) st (inv_sorted h))
        congr 1
        apply List.map_congr_left
        intro e he
        have hd := h.2 e he
        rw [← U_eq, ← hd]
      calc 2 ^ (N - 1 - k) * In f 0 k
          ≤ 2 ^ (N - 1 - k) * ((ms (m - r) st).2
              + (k - m) * (2 ^ (m - r) - 1)
              + 2 ^ (m - r) * In f (m - r) k) :=
            Nat.mul_le_mul_left _ (le_trans h1 (by omega))
        _ = _ := by ring
  · rw [if_neg hr] at hb
    exact absurd hb (by simp)

theorem kclosed_sound {N : ℕ} (hT : Hyp N) {f : ℕ → ℤ} {m : ℕ} {st : St}
    (hinj : InjOnN f N) (h : Inv f m st) (budget : ℕ)
    (hc : closed N m st budget = true) : W f 0 m N ≤ budget := by
  by_cases hN : N ≤ m
  · rw [W_empty f hN]; exact Nat.zero_le _
  · unfold closed at hc
    have hd : decide (N ≤ m) = false := by simpa using hN
    rw [hd, Bool.false_or] at hc
    simp only [Bool.or_eq_true] at hc
    have hm : m ≤ N := by omega
    rcases hc with ((((((hc | hc) | hc) | hc) | hc) | hc) | hc) | hc <;>
      exact kbound_sound hT hinj h hm budget _ hc

/-! ## The slots of the next position -/

def sumD (l : St) : ℕ := (l.map (fun e => e.2)).sum

def sumP (l : St) : ℕ := (l.map (fun e => 2 ^ e.1)).sum

theorem sumU_eq : ∀ l : St, sumU l = (l.map (fun e => 2 ^ e.1 - 1 - e.2)).sum
  | [] => by simp [sumU]
  | (p, d) :: t => by simp [sumU, sumU_eq t]

theorem kl_mem (c m : ℕ) (f : ℕ → ℤ) (v : ℤ) :
    ∀ (post pre : St) (g dn : ℕ),
      (∀ e ∈ pre, f e.1 < v) → post.Pairwise (fun x y => f x.1 < f y.1) →
      (∀ e ∈ post, f e.1 ≠ v) → g = sumD pre + sumU post → dn = sumP post →
      ∃ pre' post' : St, pre'.reverse ++ post' = pre.reverse ++ post ∧
        (∀ e ∈ pre', f e.1 < v) ∧ (∀ e ∈ post', v < f e.1) ∧
        (c * (sumD pre' + sumU post'), pre'.reverse ++ (m, sumP post') :: post')
          ∈ kl c m pre post g dn
  | [], pre, g, dn, hpre, _, _, hg, hdn => by
    refine ⟨pre, [], rfl, hpre, by simp, ?_⟩
    simp [kl, hg, hdn, sumU, sumP, List.reverseAux_eq]
  | (p, d) :: t, pre, g, dn, hpre, hs, hne, hg, hdn => by
    have hp := List.pairwise_cons.1 hs
    by_cases hv : f p < v
    · obtain ⟨pre', post', h1, h2, h3, h4⟩ :=
        kl_mem c m f v t ((p, d) :: pre) (g - (2 ^ p - 1 - d) + d) (dn - 2 ^ p)
          (by
            intro e he
            rcases List.mem_cons.1 he with rfl | he
            · exact hv
            · exact hpre e he)
          hp.2 (fun e he => hne e (List.mem_cons_of_mem _ he))
          (by simp [sumD, sumU] at hg ⊢; omega)
          (by simp [sumP] at hdn ⊢; omega)
      refine ⟨pre', post', by rw [h1]; simp, h2, h3, ?_⟩
      rw [kl]
      exact List.mem_cons_of_mem _ h4
    · have hvp : v < f p := by
        have := hne (p, d) (List.mem_cons_self ..)
        simp only at this
        omega
      refine ⟨pre, (p, d) :: t, rfl, hpre, ?_, ?_⟩
      · intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact hvp
        · exact lt_trans hvp (hp.1 e he)
      · rw [kl, hg, hdn]
        simp [List.reverseAux_eq]

theorem kid_exists {N : ℕ} {f : ℕ → ℤ} {m : ℕ} {st : St} (hinj : InjOnN f N)
    (h : Inv f m st) (hmN : m < N) :
    ∃ x ∈ kidList N m st, x.1 = 2 ^ (N - 1 - m) * In f 0 m ∧ Inv f (m + 1) x.2 := by
  have hne : ∀ e ∈ st, f e.1 ≠ f m := by
    intro e he heq
    have h1 := inv_mem h he
    have := hinj _ (lt_trans h1 hmN) _ hmN heq
    omega
  have hP : 2 ^ m - 1 = sumP st := by
    rw [← sum_two_pow, inv_sum h (fun j => 2 ^ j)]
    rfl
  obtain ⟨pre', post', h1, h2, h3, h4⟩ :=
    kl_mem (2 ^ (N - 1 - m)) m f (f m) st [] (sumU st) (2 ^ m - 1)
      (by simp) (inv_sorted h) hne (by simp [sumD]) hP
  simp only [List.reverse_nil, List.nil_append] at h1
  have hpre_mem : ∀ e ∈ pre', e ∈ st := fun e he => by
    rw [← h1]; exact List.mem_append_left _ (List.mem_reverse.2 he)
  have hpost_mem : ∀ e ∈ post', e ∈ st := fun e he => by
    rw [← h1]; exact List.mem_append_right _ he
  refine ⟨_, h4, ?_, ?_⟩
  · show 2 ^ (N - 1 - m) * (sumD pre' + sumU post') = 2 ^ (N - 1 - m) * In f 0 m
    congr 1
    rw [In_sem, inv_sum h (fun j => if f j < f m then Dsem f j else Usem f j), ← h1,
      List.map_append, List.sum_append]
    congr 1
    · have e1 : pre'.reverse.map (fun e => if f e.1 < f m then Dsem f e.1 else Usem f e.1)
          = pre'.reverse.map (fun e => e.2) := by
        apply List.map_congr_left
        intro e he
        have he' := List.mem_reverse.1 he
        rw [if_pos (h2 e he'), ← h.2 e (hpre_mem e he')]
      rw [e1, List.map_reverse, List.sum_reverse]
      rfl
    · have e2 : post'.map (fun e => if f e.1 < f m then Dsem f e.1 else Usem f e.1)
          = post'.map (fun e => 2 ^ e.1 - 1 - e.2) := by
        apply List.map_congr_left
        intro e he
        have hd := h.2 e (hpost_mem e he)
        rw [if_neg (not_lt.2 (h3 e he).le), ← U_eq, ← hd]
      rw [e2, sumU_eq]
  · show Inv f (m + 1) (pre'.reverse ++ (m, sumP post') :: post')
    have hs := h.1.1
    rw [← h1, List.map_append, List.pairwise_append] at hs
    constructor
    · constructor
      · rw [List.map_append, List.map_cons, List.pairwise_append]
        refine ⟨hs.1, List.pairwise_cons.2 ⟨?_, hs.2.1⟩, ?_⟩
        · intro b hb
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hb
          exact h3 e he
        · intro a ha b hb
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
          rcases List.mem_cons.1 hb with rfl | hb
          · exact h2 e (List.mem_reverse.1 he)
          · exact hs.2.2 _ ha _ hb
      · rw [List.map_append, List.map_cons]
        refine List.perm_middle.trans ?_
        rw [← List.map_append, h1, List.range_succ]
        exact (List.Perm.cons m h.1.2).trans (List.perm_append_singleton m (List.range m)).symm
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact h.2 e (hpre_mem e (List.mem_reverse.1 he))
      · rcases List.mem_cons.1 he with rfl | he
        · show sumP post' = Dsem f m
          rw [Dsem, inv_sum h (fun j => if f j < f m then 0 else 2 ^ j), ← h1,
            List.map_append, List.sum_append]
          have e1 : pre'.reverse.map (fun e => if f e.1 < f m then 0 else 2 ^ e.1)
              = pre'.reverse.map (fun _ => 0) := by
            apply List.map_congr_left
            intro e he
            rw [if_pos (h2 e (List.mem_reverse.1 he))]
          have e2 : post'.map (fun e => if f e.1 < f m then 0 else 2 ^ e.1)
              = post'.map (fun e => 2 ^ e.1) := by
            apply List.map_congr_left
            intro e he
            rw [if_neg (not_lt.2 (h3 e he).le)]
          rw [e1, e2]
          simp [sumP]
        · exact h.2 e (hpost_mem e he)

/-! ## Soundness -/

/-- A node is good: the bound is correct for each sequence that starts with its state. -/
def Good (N : ℕ) (x : Node) : Prop :=
  ∀ f : ℕ → ℤ, InjOnN f N → Inv f x.1 x.2.1 → W f 0 x.1 N ≤ x.2.2

theorem W_step (f : ℕ → ℤ) {m N : ℕ} (h : m < N) :
    W f 0 m N = 2 ^ (N - 1 - m) * In f 0 m + W f 0 (m + 1) N := by
  rw [W_eq, Finset.sum_eq_sum_Ico_succ_bot h, ← W_eq]

theorem ksearch_sound {N : ℕ} (hT : Hyp N) :
    ∀ (fuel m : ℕ) (st : St) (budget : ℕ), search N fuel m st budget = true →
      Good N (m, st, budget)
  | 0, m, st, budget, hs => fun f hinj h => kclosed_sound hT hinj h budget hs
  | fuel + 1, m, st, budget, hs => by
    intro f hinj h
    rw [search, Bool.or_eq_true] at hs
    rcases hs with hs | hs
    · exact kclosed_sound hT hinj h budget hs
    · by_cases hN : N ≤ m
      · show W f 0 m N ≤ budget
        rw [W_empty f hN]; exact Nat.zero_le _
      · have hmN : m < N := by omega
        obtain ⟨x, hx, hx1, hx2⟩ := kid_exists hinj h hmN
        have h1 := List.all_eq_true.1 hs x hx
        rw [Bool.and_eq_true] at h1
        have hc := of_decide_eq_true h1.1
        have ih : W f 0 (m + 1) N ≤ budget - x.1 :=
          ksearch_sound hT fuel (m + 1) x.2 (budget - x.1) h1.2 f hinj hx2
        show W f 0 m N ≤ budget
        rw [W_step f hmN, ← hx1]
        omega

theorem collect_spec (budget : ℕ) (rec : St → ℕ → Option (List Node)) :
    ∀ (xs : List (ℕ × St)) (L : List Node), collect budget rec xs = some L →
      ∀ x ∈ xs, x.1 ≤ budget ∧ ∃ L1, rec x.2 (budget - x.1) = some L1 ∧ ∀ y ∈ L1, y ∈ L
  | [], L, _ => by simp
  | x :: xs, L, h => by
    rw [collect] at h
    split at h
    · exact absurd h (by simp)
    · rename_i L0 h0
      split at h
      · rename_i hx
        split at h
        · exact absurd h (by simp)
        · rename_i L1 h1
          have hL : L1 ++ L0 = L := by simpa using h
          subst hL
          intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · exact ⟨hx, L1, h1, fun z hz => List.mem_append_left _ hz⟩
          · obtain ⟨a, L2, b, c⟩ := collect_spec budget rec xs L0 h0 y hy
            exact ⟨a, L2, b, fun z hz => List.mem_append_right _ (c z hz)⟩
      · exact absurd h (by simp)

theorem expand_sound {N : ℕ} (hT : Hyp N) :
    ∀ (d m : ℕ) (st : St) (budget : ℕ) (L : List Node), expand N d m st budget = some L →
      (∀ x ∈ L, Good N x) → Good N (m, st, budget)
  | 0, m, st, budget, L, he, hL => by
    rw [expand] at he
    split at he
    · rename_i hc
      exact fun f hinj h => kclosed_sound hT hinj h budget hc
    · have hLe : [(m, st, budget)] = L := by simpa using he
      subst hLe
      exact hL _ (by simp)
  | d + 1, m, st, budget, L, he, hL => by
    rw [expand] at he
    split at he
    · rename_i hc
      exact fun f hinj h => kclosed_sound hT hinj h budget hc
    · intro f hinj h
      by_cases hN : N ≤ m
      · show W f 0 m N ≤ budget
        rw [W_empty f hN]; exact Nat.zero_le _
      · have hmN : m < N := by omega
        obtain ⟨x, hx, hx1, hx2⟩ := kid_exists hinj h hmN
        obtain ⟨hxb, L1, hL1, hsub⟩ := collect_spec _ _ _ _ he x hx
        have ih : W f 0 (m + 1) N ≤ budget - x.1 :=
          expand_sound hT d (m + 1) x.2 (budget - x.1) L1 hL1
            (fun y hy => hL y (hsub y hy)) f hinj hx2
        show W f 0 m N ≤ budget
        rw [W_step f hmN, ← hx1]
        omega

/-! ## Keys -/

theorem mkSt_inv {f : ℕ → ℤ} {r : ℕ} {key : List ℕ} (h : IsOrd f r key) :
    Inv f r (mkSt key) := by
  constructor
  · have e : (mkSt key).map Prod.fst = key := by
      simp [mkSt, List.map_map, Function.comp_def]
    rw [e]
    exact h
  · intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    show sumTo p (fun i => if key.idxOf i < key.idxOf p then 0 else 2 ^ i) = Dsem f p
    rw [sumTo_eq, Dsem]
    apply Finset.sum_congr rfl
    intro i hi
    have hpr := (ord_mem h).1 hp
    have hir : i < r := lt_trans (Finset.mem_range.1 hi) hpr
    by_cases hc : f i < f p
    · rw [if_pos hc, if_pos ((ordLt h hir hpr).1 hc)]
    · rw [if_neg hc, if_neg (fun hh => hc ((ordLt h hir hpr).2 hh))]

theorem isOrd_unique {f : ℕ → ℤ} {m : ℕ} {a b : List ℕ} (ha : IsOrd f m a)
    (hb : IsOrd f m b) : a = b :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => absurd h1 (not_lt.2 h2.le)) ha.1 hb.1
    (ha.2.trans hb.2.symm)

theorem mem_allOrds {f : ℕ → ℤ} :
    ∀ (m : ℕ) (ord : List ℕ), InjOnN f m → IsOrd f m ord → ord ∈ allOrds m
  | 0, ord, _, h => by
    have e : ord = [] := by
      have := h.2
      simpa using this
    subst e
    simp [allOrds]
  | m + 1, ord, hinj, h => by
    have h0 : IsOrd f m (ord.erase m) := by
      refine ⟨List.Pairwise.sublist List.erase_sublist h.1, ?_⟩
      have h2 := h.2.erase m
      rw [List.range_succ, List.erase_append_right _ (by simp)] at h2
      simpa using h2
    have hne : ∀ j, j < m → f j ≠ f m := by
      intro j hj e
      have := hinj j (by omega) m (by omega) e
      omega
    have h1 := isOrd_insert h0 hne
    have e : ord = insertAt (ord.erase m)
        ((ord.erase m).countP (fun j => decide (f j < f m))) m := isOrd_unique h h1
    rw [e, allOrds, List.mem_flatMap]
    refine ⟨ord.erase m,
      mem_allOrds m _ (fun i hi j hj e => hinj i (by omega) j (by omega) e) h0, ?_⟩
    rw [List.mem_map]
    refine ⟨_, List.mem_range.2 (Nat.lt_succ_of_le ?_), rfl⟩
    exact le_trans List.countP_le_length (le_of_eq (ord_length h0))

/-! ## The complement symmetry -/

theorem X_neg {a b c : ℤ} (hab : a ≠ b) (hbc : b ≠ c) : X (-a) (-b) (-c) = X a b c := by
  have e1 : (-a < -b) ↔ ¬ (a < b) := by constructor <;> intro h <;> omega
  have e2 : (-b < -c) ↔ ¬ (b < c) := by constructor <;> intro h <;> omega
  by_cases h1 : a < b <;> by_cases h2 : b < c <;> simp [X, e1, e2, h1, h2]

theorem W_neg {f : ℕ → ℤ} {N : ℕ} (hinj : InjOnN f N) (m : ℕ) :
    W (fun i => - f i) 0 m N = W f 0 m N := by
  unfold W
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  have hkN := (Finset.mem_Ico.1 hk).2
  have hjk := Finset.mem_range.1 hj
  have hij := Finset.mem_range.1 hi
  have e1 : f i ≠ f j := fun e => by
    have := hinj i (by omega) j (by omega) e
    omega
  have e2 : f j ≠ f k := fun e => by
    have := hinj j (by omega) k hkN e
    omega
  simp only [X_neg e1 e2]

theorem W_zero_two (f : ℕ → ℤ) {N : ℕ} (h : 2 ≤ N) : W f 0 0 N = W f 0 2 N := by
  rw [W_step f (by omega : 0 < N), W_step f (by omega : 0 + 1 < N)]
  simp [In]

theorem valid_nil_of_pair {q v : ℕ} (hv : Valid [0, 1] q v) : Valid [] (q + 2) v := by
  intro f hinj _
  have hinj2 : InjOnN f (2 + q) := by
    intro i hi j hj e
    exact hinj i (by simp; omega) j (by simp; omega) e
  show W f 0 0 (0 + (q + 2)) ≤ v
  have eN : 0 + (q + 2) = 2 + q := by omega
  rw [eN, W_zero_two f (by omega)]
  have hperm : [0, 1].Perm (List.range [0, 1].length) := by decide
  have h01 : f 0 ≠ f 1 := fun e => by
    have := hinj2 0 (by omega) 1 (by omega) e
    omega
  by_cases hlt : f 0 < f 1
  · exact hv f hinj2 ⟨by simp [hlt], hperm⟩
  · have hinj' : InjOnN (fun i => - f i) (2 + q) := by
      intro i hi j hj e
      exact hinj2 i hi j hj (by simpa using e)
    have h2 : W (fun i => - f i) 0 2 (2 + q) ≤ v :=
      hv (fun i => - f i) hinj' ⟨by simp; omega, hperm⟩
    rw [W_neg hinj2 2] at h2
    exact h2

theorem valid_nil_small {q : ℕ} (h : q < 2) : Valid [] q 0 := by
  intro f _ _
  have : q = 0 ∨ q = 1 := by omega
  rcases this with rfl | rfl <;> simp [W]

/-! ## Table entries -/

/-- The entry for `key` and `q` is correct, if the entries for smaller instances are correct. -/
def EG (q : ℕ) (key : List ℕ) : Prop :=
  ∀ v, lookupRaw key q = some v → Hyp (key.length + q) →
    Good (key.length + q) (key.length, mkSt key, v)

theorem eg_of_check {q : ℕ} {key : List ℕ} (h : checkEntry q key = true) : EG q key := by
  intro v hv hT
  unfold checkEntry at h
  rw [hv] at h
  exact ksearch_sound hT _ _ _ _ h

/-- The certificate: each table entry is correct, if the entries for smaller instances are
correct. The files in `Cert/` prove this statement. -/
def Cert : Prop := ∀ r, r ≤ 7 → ∀ q, q ≤ 15 → ∀ key ∈ allOrds r, EG q key

theorem entry_valid (cert : Cert) {key : List ℕ} {q v : ℕ} (H : Hyp (key.length + q))
    (hraw : lookupRaw key q = some v) : Valid key q v := by
  intro f hinj hord
  have hr : key.length ≤ 7 ∧ q ≤ 15 := by
    unfold lookupRaw at hraw
    by_contra hc
    rw [if_neg hc] at hraw
    simp at hraw
  have hmem := mem_allOrds key.length key
    (fun i hi j hj e => hinj i (by omega) j (by omega) e) hord
  exact cert _ hr.1 _ hr.2 key hmem v hraw H f hinj (mkSt_inv hord)

theorem hyp_all (cert : Cert) : ∀ N, Hyp N := by
  intro N
  induction N with
  | zero => intro key q v _ h; omega
  | succ N ih =>
    intro key q v hl hlt
    by_cases hsmall : key.length + q < N
    · exact ih key q v hl hsmall
    · have hN : key.length + q = N := by omega
      cases key with
      | nil =>
        simp only [lookup] at hl
        by_cases hq : q < 2
        · rw [if_pos hq] at hl
          have : v = 0 := by simpa using hl.symm
          subst this
          exact valid_nil_small hq
        · rw [if_neg hq] at hl
          have h1 : Valid [0, 1] (q - 2) v := by
            refine entry_valid cert ?_ hl
            have e : [0, 1].length + (q - 2) = N := by
              simp at hN ⊢; omega
            rw [e]; exact ih
          have h2 := valid_nil_of_pair h1
          have e : q - 2 + 2 = q := by omega
          rw [e] at h2
          exact h2
      | cons a t =>
        simp only [lookup] at hl
        refine entry_valid cert ?_ hl
        rw [hN]; exact ih

/-- The main bound, from the certificate. -/
theorem W_le_17_of_cert (cert : Cert) (hl : lookup [] 17 = some 667865) (f : ℕ → ℤ)
    (hinj : InjOnN f 17) : W f 0 0 17 ≤ 667865 := by
  have hv := hyp_all cert 18 [] 17 667865 hl (by simp)
  exact hv f hinj ⟨List.Pairwise.nil, by simp⟩

/-! ## Lemmas for the files in `Cert/` -/

theorem slice_ok {l : List (List ℕ)} {a n q : ℕ}
    (h : ((l.drop a).take n).all (checkEntry q) = true) :
    ∀ key ∈ (l.drop a).take n, EG q key :=
  fun key hk => eg_of_check (List.all_eq_true.1 h key hk)

theorem cover_nil (P : List ℕ → Prop) (l : List (List ℕ)) : ∀ x ∈ l.take 0, P x := by simp

theorem cover_step {P : List ℕ → Prop} {l : List (List ℕ)} {a n : ℕ}
    (h1 : ∀ x ∈ l.take a, P x) (h2 : ∀ x ∈ (l.drop a).take n, P x) :
    ∀ x ∈ l.take (a + n), P x := by
  intro x hx
  rw [List.take_add] at hx
  rcases List.mem_append.1 hx with h | h
  · exact h1 x h
  · exact h2 x h

theorem cover_done {P : List ℕ → Prop} {l : List (List ℕ)} {n : ℕ}
    (h : ∀ x ∈ l.take n, P x) (hn : l.length = n) : ∀ x ∈ l, P x := by
  intro x hx
  apply h
  rw [← hn, List.take_length]
  exact hx

theorem leaf_good {N : ℕ} (H : Hyp N) {G : List Node}
    (h : G.all (fun x => search N (N - x.1) x.1 x.2.1 x.2.2) = true) : ∀ x ∈ G, Good N x :=
  fun x hx => ksearch_sound H _ _ _ _ (List.all_eq_true.1 h x hx)

theorem single_good {N : ℕ} {x : Node} (h : Good N x) : ∀ y ∈ [x], Good N y := by
  intro y hy
  rw [List.mem_singleton.1 hy]
  exact h

theorem app_good {N : ℕ} {A B : List Node} (hA : ∀ x ∈ A, Good N x)
    (hB : ∀ x ∈ B, Good N x) : ∀ x ∈ A ++ B, Good N x := by
  intro x hx
  rcases List.mem_append.1 hx with h | h
  · exact hA x h
  · exact hB x h

theorem nil_good {N : ℕ} : ∀ x ∈ ([] : List Node), Good N x := by simp

theorem insertAt_length (l : List ℕ) (s x : ℕ) : (insertAt l s x).length = l.length + 1 := by
  have := (insertAt_perm l s x).length_eq
  simpa using this

theorem allOrds_length : ∀ (r : ℕ) (key : List ℕ), key ∈ allOrds r → key.length = r
  | 0, key, h => by
    simp [allOrds] at h
    simp [h]
  | r + 1, key, h => by
    rw [allOrds, List.mem_flatMap] at h
    obtain ⟨ord, hord, hk⟩ := h
    obtain ⟨s, _, rfl⟩ := List.mem_map.1 hk
    rw [insertAt_length, allOrds_length r ord hord]

theorem eg_trivial {r q : ℕ} (h : tab r q = 0) : ∀ key ∈ allOrds r, EG q key := by
  intro key hk v hv
  unfold lookupRaw at hv
  rw [allOrds_length r key hk, h] at hv
  simp at hv

end RC
