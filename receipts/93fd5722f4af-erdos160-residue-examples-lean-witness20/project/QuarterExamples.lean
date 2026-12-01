import Std

namespace QuarterExamples

def colours (word : List Nat) (a d : Nat) : Nat :=
  [word[a]!, word[a+d]!, word[a+2*d]!, word[a+3*d]!].eraseDups.length

def verify (word : List Nat) : Bool :=
  (List.range word.length).all fun a =>
    (List.range ((word.length - 1 - a) / 3)).all fun i =>
      decide (3 ≤ colours word a (i + 1))

theorem sound (word : List Nat) (h : verify word = true) (a d : Nat)
    (hd : 0 < d) (hb : a + 3*d < word.length) : 3 ≤ colours word a d := by
  simp only [verify, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have ha : a < word.length := by omega
  have hi : d - 1 < (word.length - 1 - a) / 3 := by omega
  simpa only [Nat.sub_add_cancel hd] using h a ha (d-1) hi

def quarter (word : List Nat) (offset : Nat) : List Nat :=
  ((List.range word.length).filter (fun i => i % 4 == offset)).map (fun i => word[i]!)

def word20 : List Nat := [0, 4, 4, 6, 0, 1, 5, 4, 1, 3, 6, 6, 2, 1, 7, 2, 0, 5, 5, 2, 1, 3, 7, 4, 3, 0, 0, 7, 3, 5, 6, 7, 2, 6, 3, 6, 1, 4, 5, 2, 2, 6, 0, 2, 0, 7, 6, 7, 1, 3, 5, 0, 3, 4, 4, 1, 3, 1, 5, 3, 2, 6, 2, 1, 1, 6, 4, 5, 0, 7, 7, 3, 0, 5, 3, 2, 2, 5]

theorem witness20 : word20.length = 78 ∧ word20.eraseDups.length = 8 ∧
    (quarter word20 0).length = 20 ∧ (quarter word20 0).eraseDups.length = 4 ∧
    ∀ a d : Nat, 0 < d → a + 3*d < 78 → 3 ≤ colours word20 a d := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact sound word20 (by decide +kernel)

def word19 : List Nat := [3, 2, 0, 0, 4, 3, 0, 5, 5, 2, 1, 2, 4, 6, 2, 7, 6, 1, 0, 5, 7, 5, 1, 3, 7, 4, 3, 3, 0, 1, 3, 6, 6, 1, 2, 4, 2, 7, 1, 4, 5, 6, 2, 3, 5, 5, 0, 6, 4, 7, 1, 7, 0, 0, 3, 2, 4, 7, 3, 4, 1, 2, 2, 4, 7, 0, 1, 5, 4, 6, 0, 2, 6, 6, 0, 5, 7, 5]

theorem witness19 : word19.length = 78 ∧ word19.eraseDups.length = 8 ∧
    (quarter word19 2).length = 19 ∧ (quarter word19 2).eraseDups.length = 4 ∧
    ∀ a d : Nat, 0 < d → a + 3*d < 78 → 3 ≤ colours word19 a d := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact sound word19 (by decide +kernel)

def pair01 : List Nat := [0, 6, 1, 7, 1, 3, 4, 7, 2, 5, 0, 2, 2, 6, 5, 1, 3, 4, 5, 2, 1, 4, 6, 7, 3, 3, 0, 4, 0, 6, 5, 0, 1, 3, 6, 5, 2, 5, 7, 1, 2, 6, 6, 5, 3, 4, 4, 7, 1, 4, 4, 0, 3, 3, 7, 0, 0, 6, 2, 6, 1, 3, 0, 1, 2, 5, 5, 6, 2, 6, 4, 7, 3, 5, 7, 2, 1, 4]

theorem witnessPair01 : pair01.length = 78 ∧ pair01.eraseDups.length = 8 ∧
    (quarter pair01 0).eraseDups.length = 4 ∧ (quarter pair01 1).eraseDups.length = 4 ∧
    ∀ a d : Nat, 0 < d → a + 3*d < 78 → 3 ≤ colours pair01 a d := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact sound pair01 (by decide +kernel)

def pair03 : List Nat := [0, 3, 4, 5, 1, 1, 0, 5, 2, 6, 5, 4, 1, 0, 6, 3, 3, 4, 7, 3, 2, 7, 5, 2, 2, 4, 7, 4, 0, 0, 6, 5, 1, 1, 6, 2, 0, 6, 4, 3, 3, 6, 2, 2, 3, 7, 4, 5, 1, 1, 7, 5, 2, 7, 2, 4, 0, 0, 7, 3, 3, 4, 5, 4, 0, 5, 5, 2, 1, 0, 6, 3, 3, 7, 1, 3, 1, 6]

theorem witnessPair03 : pair03.length = 78 ∧ pair03.eraseDups.length = 8 ∧
    (quarter pair03 0).eraseDups.length = 4 ∧ (quarter pair03 3).eraseDups.length = 4 ∧
    ∀ a d : Nat, 0 < d → a + 3*d < 78 → 3 ≤ colours pair03 a d := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact sound pair03 (by decide +kernel)

def pair23 : List Nat := [4, 5, 0, 6, 3, 0, 1, 5, 1, 3, 2, 4, 3, 6, 0, 6, 5, 1, 2, 2, 5, 0, 3, 5, 6, 4, 3, 4, 7, 7, 0, 2, 1, 7, 1, 5, 6, 1, 2, 2, 7, 0, 2, 6, 3, 7, 3, 6, 4, 1, 1, 5, 3, 6, 1, 4, 7, 5, 0, 2, 0, 3, 2, 4, 5, 4, 0, 6, 7, 3, 1, 2, 5, 0, 3, 5, 0, 0]

theorem witnessPair23 : pair23.length = 78 ∧ pair23.eraseDups.length = 8 ∧
    (quarter pair23 2).eraseDups.length = 4 ∧ (quarter pair23 3).eraseDups.length = 4 ∧
    ∀ a d : Nat, 0 < d → a + 3*d < 78 → 3 ≤ colours pair23 a d := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact sound pair23 (by decide +kernel)

end QuarterExamples
