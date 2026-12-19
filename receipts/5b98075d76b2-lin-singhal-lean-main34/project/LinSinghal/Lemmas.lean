import LinSinghal.Defs
/-!
# Elementary lemmas on `get`, `strip`, `pad`, sums
-/
namespace LS

@[simp] theorem get_nil (i : Nat) : get [] i = 0 := by simp [get]
@[simp] theorem get_cons_zero (x : Nat) (xs : List Nat) : get (x :: xs) 0 = x := by simp [get]
@[simp] theorem get_cons_succ (x : Nat) (xs : List Nat) (i : Nat) :
    get (x :: xs) (i+1) = get xs i := by simp [get]

theorem get_eq_of_lt {a : List Nat} {i : Nat} (h : i < a.length) : get a i = a[i] := by
  simp [get, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem get_eq_zero_of_le {a : List Nat} {i : Nat} (h : a.length ≤ i) : get a i = 0 := by
  simp [get, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

@[simp] theorem strip_nil : strip [] = [] := rfl

theorem strip_cons (x : Nat) (xs : List Nat) :
    strip (x :: xs) = if strip xs = [] ∧ x = 0 then [] else x :: strip xs := rfl

theorem get_strip (a : List Nat) : ∀ i, get (strip a) i = get a i := by
  induction a with
  | nil => intro i; rfl
  | cons x xs ih =>
    intro i
    rw [strip_cons]
    split
    · rename_i h
      cases i with
      | zero => simp [h.2]
      | succ i => rw [get_cons_succ, ← ih, h.1]; rfl
    · cases i with
      | zero => simp
      | succ i => simp [ih]

theorem strip_strip (a : List Nat) : strip (strip a) = strip a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    rw [strip_cons]
    split
    · rfl
    · rename_i h
      rw [strip_cons, ih]
      simp only [h, if_false]

theorem strip_replicate_zero (k : Nat) : strip (List.replicate k 0) = [] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, strip_cons, ih]; simp

theorem strip_append_zeros (a : List Nat) (k : Nat) :
    strip (a ++ List.replicate k 0) = strip a := by
  induction a with
  | nil => simpa using strip_replicate_zero k
  | cons x xs ih => simp only [List.cons_append, strip_cons, ih]

theorem sum_strip (a : List Nat) : (strip a).sum = a.sum := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    rw [strip_cons]
    split
    · rename_i h; simp [h.2, ← ih, h.1]
    · simp [ih]

theorem sum_append_zeros (a : List Nat) (k : Nat) : (a ++ List.replicate k 0).sum = a.sum := by
  induction a with
  | nil => induction k with
    | zero => rfl
    | succ k ih => simpa [List.replicate_succ] using ih
  | cons x xs ih => simp [ih]

theorem length_strip_le (a : List Nat) : (strip a).length ≤ a.length := by
  induction a with
  | nil => simp
  | cons x xs ih => rw [strip_cons]; split <;> simp <;> omega

theorem strip_eq_nil_of_get {a : List Nat} (h : ∀ i, get a i = 0) : strip a = [] := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    rw [strip_cons, ih (fun i => by simpa using h (i+1))]
    simp [by simpa using h 0]

theorem strip_ne_nil_of_get {a : List Nat} {i : Nat} (h : get a i ≠ 0) : strip a ≠ [] := by
  intro hs
  have := get_strip a i
  rw [hs] at this
  simp at this
  exact h this.symm

/-- The last entry of a stripped nonempty list is nonzero. -/
theorem strip_last_ne_zero (a : List Nat) (h : strip a ≠ []) :
    get (strip a) ((strip a).length - 1) ≠ 0 := by
  induction a with
  | nil => simp at h
  | cons x xs ih =>
    rw [strip_cons] at h ⊢
    split
    · rename_i h'; simp [h'] at h
    · rename_i hc
      by_cases hs : strip xs = []
      · have hx : x ≠ 0 := fun hx => hc ⟨hs, hx⟩
        simp [hs, hx]
      · have := ih hs
        have hl : 0 < (strip xs).length := List.length_pos_iff.mpr hs
        simp only [List.length_cons, Nat.add_sub_cancel]
        obtain ⟨n, hn⟩ : ∃ n, (strip xs).length = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hl).symm⟩
        rw [hn, get_cons_succ]
        rw [hn] at this
        simpa using this

theorem get_strip_eq_zero_of_ge (a : List Nat) {i : Nat} (h : (strip a).length ≤ i) : get a i = 0 := by
  rw [← get_strip]; exact get_eq_zero_of_le h

@[simp] theorem get_pad (a : List Nat) (n i : Nat) : get (pad a n) i = get a i := by
  unfold pad
  by_cases h : i < a.length
  · simp [get, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · have h' : a.length ≤ i := Nat.le_of_not_lt h
    simp only [get, List.getD_eq_getElem?_getD, List.getElem?_append_right h',
      List.getElem?_eq_none h', List.getElem?_replicate]
    split <;> rfl

theorem strip_pad (a : List Nat) (n : Nat) : strip (pad a n) = strip a := strip_append_zeros a _

theorem length_pad {a : List Nat} {n : Nat} (h : a.length ≤ n) : (pad a n).length = n := by
  simp [pad]; omega

theorem sum_pad (a : List Nat) (n : Nat) : (pad a n).sum = a.sum := sum_append_zeros a _

theorem total_strip (a : List Nat) : total (strip a) = total a := sum_strip a

theorem total_pad (a : List Nat) (n : Nat) : total (pad a n) = total a := sum_pad a n

theorem sumTo_congr {a b : List Nat} (h : ∀ i, get a i = get b i) (d : Nat) :
    sumTo a d = sumTo b d := by
  unfold sumTo; congr 1; apply List.map_congr_left; intro i _; exact h i

theorem boundB_congr {a b : List Nat} (h : ∀ i, get a i = get b i) (ht : total a = total b)
    (m d : Nat) : boundB m d a = boundB m d b := by
  simp [boundB, sumTo_congr h, ht]

theorem boundB_strip (a : List Nat) (m d : Nat) : boundB m d (strip a) = boundB m d a :=
  boundB_congr (get_strip a) (total_strip a) m d

theorem boundB_pad (a : List Nat) (n m d : Nat) : boundB m d (pad a n) = boundB m d a :=
  boundB_congr (get_pad a n) (total_pad a n) m d

/-- `chk` only looks at the stripped list. -/
theorem chk_strip (e : Nat → List Nat → Bool) (d f : Nat) (full : Bool) (m : Nat) (a : List Nat) :
    chk e d (f+1) full m (strip a) = chk e d (f+1) full m a := by
  simp only [chk, strip_strip]

theorem chk_of_strip_nil (e : Nat → List Nat → Bool) (d f : Nat) (full : Bool) (m : Nat)
    (a : List Nat) (h : strip a = []) : chk e d f full m a = true := by
  cases f with
  | zero => simp [chk]
  | succ f => simp [chk, h]

theorem mcPossible_strip (m d : Nat) (a : List Nat) : mcPossible m d (strip a) = mcPossible m d a := by
  simp only [mcPossible, strip_strip]

end LS
