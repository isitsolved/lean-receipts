import Std
set_option autoImplicit false
namespace Second

-- One internal node of the alternating tree. Pair records (height of
-- next child, nearest row distance from the preceding child).
abbrev Step := Nat × Nat

def legal (a b d : Nat) : Prop :=
  d = 2 ∨ (d = 1 ∧ (2 ≤ a ∨ 2 ≤ b))

def good (l : List Step) : Prop :=
  ∀ p ∈ l, 0 < p.1 ∧ (p.2 = 1 ∨ p.2 = 2)

def single (l : List Step) : Prop :=
  (l.filter (fun p => p.2 == 1)).length ≤ 1

inductive joins : Nat → List Step → Prop where
 | done (a : Nat) : joins a []
 | first {a b d : Nat} {l : List Step} :
    legal a b d → joins (a+b+d-1) l → joins a ((b,d)::l)
 | second {a b c d e : Nat} {l : List Step} :
    legal b c e → joins a ((b+c+e-1,d)::l) → joins a ((b,d)::(c,e)::l)

theorem grow (a : Nat) (l : List Step) (ha : 2 ≤ a) (ok : good l) :
    joins a l := by
  induction l generalizing a with
  | nil => exact .done a
  | cons p l ih =>
    obtain ⟨b,d⟩ := p
    have e := ok (b,d) (by simp)
    simp at e
    apply joins.first
    · unfold legal; omega
    · exact ih _ (by omega) (fun p h => ok p (by simp [h]))

def cherry (a : Nat) (l : List Step) : Prop := a=1 ∧ l=[(1,1)]

theorem shortSlot (a : Nat) (l : List Step) (ha : 0 < a) (ok : good l)
    (one : single l) : joins a l ↔ ¬cherry a l := by
  constructor
  · intro j e
    obtain ⟨rfl,rfl⟩ := e
    cases j with
    | first d _ => unfold legal at d; omega
  · intro no
    cases l with
    | nil => exact .done a
    | cons p t =>
      obtain ⟨b,d⟩ := p
      have u := ok (b,d) (by simp)
      simp at u
      by_cases yes : legal a b d
      · exact .first yes (grow _ t (by omega) (fun p h => ok p (by simp [h])))
      unfold legal at yes
      have aa : a=1 := by omega
      have bb : b=1 := by omega
      have dd : d=1 := by omega
      subst a b d
      cases t with
      | nil => exact False.elim (no ⟨rfl,rfl⟩)
      | cons q l =>
        obtain ⟨c,e⟩ := q
        have v := ok (c,e) (by simp)
        simp at v
        have two : e=2 := by
          by_cases h : e=1
          · subst e; simp [single] at one
          omega
        apply joins.second (.inl two)
        apply joins.first
        · unfold legal;omega
        · exact grow _ l (by omega) (fun p h => ok p (by simp [h]))

-- Ranks with positive gaps at most two and no two consecutive unit gaps.
-- If two retained ranks are within two units, there is no skipped rank.
theorem consecutive (y : Nat → Nat) (step : ∀ i, y i < y (i+1))
    (isolate : ∀ i, y i+3 ≤ y (i+2))
    (i j : Nat) (lt : i < j) (near : y j ≤ y i+2) : j = i+1 := by
  have monotone (a b : Nat) (p : a ≤ b) : y a ≤ y b := by
    induction b with
    | zero => have : a=0 := by omega
              simp [this]
    | succ b ih =>
      by_cases k : a=b+1
      · simp [k]
      have := step b
      specialize ih (by omega)
      omega
  by_cases c : j=i+1
  · exact c
  have := monotone (i+2) j (by omega)
  have := isolate i
  omega
end Second
