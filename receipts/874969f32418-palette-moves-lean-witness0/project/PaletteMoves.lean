import Std

namespace PaletteMoves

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

def w0 : List Nat := [0, 0, 1, 2, 0, 0, 3, 1, 4, 1, 5, 6, 5, 4, 6, 2, 0, 2, 3, 5, 5, 4, 2, 2, 6, 3, 6, 1, 1, 3, 4, 5, 4, 1, 5, 0, 6, 0, 5, 6, 2, 3, 2, 0, 0, 3, 4, 2, 2, 6, 4, 6, 1, 1, 3, 4, 0, 4, 1, 5, 0, 6, 3, 4, 3, 5, 5, 0, 2, 1, 2, 0, 1, 2, 6, 2, 3]

theorem witness0 : w0.length = 77 ∧ w0.eraseDups.length = 7 ∧
    ∀ a d : Nat, 0 < d → a + 3*d < 77 → 3 ≤ colours w0 a d := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  exact sound w0 (by decide +kernel)

def w1 : List Nat := [0, 0, 1, 2, 0, 0, 3, 4, 3, 1, 1, 5, 6, 4, 5, 6, 0, 2, 3, 6, 6, 4, 2, 2, 5, 3, 5, 1, 1, 3, 4, 6, 4, 1, 6, 0, 5, 0, 6, 5, 2, 3, 2, 0, 0, 3, 4, 2, 2, 5, 4, 5, 1, 1, 3, 4, 0, 4, 1, 6, 0, 5, 3, 4, 3, 2, 6, 0, 2, 1, 6, 0, 0, 2, 5, 2, 3]

theorem witness1 : w1.length = 77 ∧ w1.eraseDups.length = 7 ∧
    ∀ a d : Nat, 0 < d → a + 3*d < 77 → 3 ≤ colours w1 a d := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  exact sound w1 (by decide +kernel)

def w2 : List Nat := [0, 0, 1, 2, 0, 0, 3, 4, 3, 1, 1, 5, 6, 4, 5, 6, 0, 2, 3, 6, 6, 4, 2, 2, 5, 3, 5, 1, 1, 3, 4, 6, 4, 1, 6, 0, 5, 0, 6, 5, 2, 3, 2, 0, 0, 3, 4, 2, 2, 5, 4, 5, 1, 1, 3, 4, 0, 4, 1, 6, 0, 5, 3, 4, 3, 6, 6, 0, 2, 1, 6, 0, 0, 2, 5, 2, 3]

theorem witness2 : w2.length = 77 ∧ w2.eraseDups.length = 7 ∧
    ∀ a d : Nat, 0 < d → a + 3*d < 77 → 3 ≤ colours w2 a d := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  exact sound w2 (by decide +kernel)

def w3 : List Nat := [0, 0, 1, 2, 0, 0, 3, 4, 4, 1, 5, 6, 5, 4, 6, 2, 0, 2, 3, 5, 5, 4, 2, 2, 6, 3, 6, 1, 1, 3, 4, 5, 4, 1, 5, 0, 6, 0, 5, 6, 2, 3, 2, 0, 0, 3, 4, 2, 2, 6, 4, 6, 1, 1, 3, 4, 0, 4, 1, 5, 0, 6, 3, 4, 3, 5, 5, 0, 2, 1, 2, 0, 1, 2, 6, 2, 3]

theorem witness3 : w3.length = 77 ∧ w3.eraseDups.length = 7 ∧
    ∀ a d : Nat, 0 < d → a + 3*d < 77 → 3 ≤ colours w3 a d := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  exact sound w3 (by decide +kernel)

end PaletteMoves
