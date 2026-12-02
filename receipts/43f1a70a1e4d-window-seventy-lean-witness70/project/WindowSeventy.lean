import Std

namespace WindowSeventy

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

def block (word : List Nat) (a step length : Nat) : List Nat :=
  (List.range length).map (fun i => word[a + step*i]!)

def word70 : List Nat := [4, 4, 6, 0, 1, 2, 0, 3, 0, 1, 2, 1, 3, 2, 2, 0, 1, 0, 3, 3, 1, 5, 5, 3, 4, 4, 6, 5, 6, 4, 0, 6, 4, 2, 2, 1, 0, 0, 5, 1, 0, 2, 2, 5, 1, 5, 3, 4, 3, 6, 4, 6, 2, 0, 2, 4, 3, 1, 5, 0, 1, 1, 5, 6, 6, 3, 4, 0, 0, 2]

theorem witness70 : word70.length = 70 ∧
    word70.eraseDups.length = 7 ∧
    (block word70 3 1 18).eraseDups.length = 4 ∧
    ∀ a d : Nat, 0 < d → a + 3*d < 70 → 3 ≤ colours word70 a d := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact sound word70 (by decide +kernel)

def quarter20 : List Nat := [0, 4, 4, 6, 0, 1, 5, 4, 1, 3, 6, 6, 2, 1, 7, 2, 0, 5, 5, 2, 1, 3, 7, 4, 3, 0, 0, 7, 3, 5, 6, 7, 2, 6, 3, 6, 1, 4, 5, 2, 2, 6, 0, 2, 0, 7, 6, 7, 1, 3, 5, 0, 3, 4, 4, 1, 3, 1, 5, 3, 2, 6, 2, 1, 1, 6, 4, 5, 0, 7, 7, 3, 0, 5, 3, 2, 2, 5]

theorem witnessQuarter20 : quarter20.length = 78 ∧
    quarter20.eraseDups.length = 8 ∧
    (block quarter20 0 4 19).eraseDups.length = 4 ∧
    (block quarter20 4 4 19).eraseDups.length = 4 ∧
    ∀ a d : Nat, 0 < d → a + 3*d < 78 → 3 ≤ colours quarter20 a d := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact sound quarter20 (by decide +kernel)

def quarter19 : List Nat := [3, 2, 0, 0, 4, 3, 0, 5, 5, 2, 1, 2, 4, 6, 2, 7, 6, 1, 0, 5, 7, 5, 1, 3, 7, 4, 3, 3, 0, 1, 3, 6, 6, 1, 2, 4, 2, 7, 1, 4, 5, 6, 2, 3, 5, 5, 0, 6, 4, 7, 1, 7, 0, 0, 3, 2, 4, 7, 3, 4, 1, 2, 2, 4, 7, 0, 1, 5, 4, 6, 0, 2, 6, 6, 0, 5, 7, 5]

theorem witnessQuarter19 : quarter19.length = 78 ∧
    quarter19.eraseDups.length = 8 ∧
    (block quarter19 2 4 19).eraseDups.length = 4 ∧
    ∀ a d : Nat, 0 < d → a + 3*d < 78 → 3 ≤ colours quarter19 a d := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact sound quarter19 (by decide +kernel)

end WindowSeventy
