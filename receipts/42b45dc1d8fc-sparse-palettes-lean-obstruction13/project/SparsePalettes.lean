import Std

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SparsePalettes

def good (p q r s : Nat) : Bool :=
  decide (3 ≤ [p,q,r,s].eraseDups.length)

def admissible (N : Nat) (f : Nat → Nat) : Prop :=
  ∀ a d : Nat, 1 ≤ a → 1 ≤ d → a + 3*d ≤ N → good (f a) (f (a+d)) (f (a+2*d)) (f (a+3*d)) = true

def extend13 (w : Fin 11 → Fin 3) : Nat → Nat
  | 7 => (w 0).val
  | 5 => (w 1).val
  | 9 => (w 2).val
  | 3 => (w 3).val
  | 1 => (w 4).val
  | 13 => (w 5).val
  | 4 => (w 6).val
  | 6 => (w 7).val
  | 8 => (w 8).val
  | 10 => (w 9).val
  | 2 => (w 10).val
  | p => 3+p

private theorem exhausted13 :
  ∀ x0 : Fin 3,
  ∀ x1 : Fin 3,
  ∀ x2 : Fin 3,
  (good x1.val x0.val x2.val 14 = true) →
  ∀ x3 : Fin 3,
  (good x3.val x1.val x0.val x2.val = true) →
  ∀ x4 : Fin 3,
  (good x4.val x3.val x1.val x0.val = true) →
  ∀ x5 : Fin 3,
  (good x4.val x1.val x2.val x5.val = true ∧ good x0.val x2.val 14 x5.val = true) →
  ∀ x6 : Fin 3,
  ∀ x7 : Fin 3,
  (good x3.val x6.val x1.val x7.val = true ∧ good x3.val x7.val x2.val 15 = true ∧ good x6.val x1.val x7.val x0.val = true) →
  ∀ x8 : Fin 3,
  (good x1.val x7.val x0.val x8.val = true ∧ good x7.val x0.val x8.val x2.val = true) →
  ∀ x9 : Fin 3,
  (good x4.val x6.val x0.val x9.val = true ∧ good x6.val x7.val x8.val x9.val = true ∧ good x6.val x0.val x9.val x5.val = true ∧ good x7.val x8.val x9.val 15 = true ∧ good x0.val x8.val x2.val x9.val = true ∧ good x8.val x2.val x9.val 14 = true) →
  ∀ x10 : Fin 3,
  (good x4.val x10.val x3.val x6.val = true ∧ good x10.val x3.val x6.val x1.val = true ∧ good x10.val x6.val x7.val x8.val = true ∧ good x10.val x1.val x8.val 14 = true) →
  False := by decide +kernel

theorem obstruction13 (w : Fin 11 → Fin 3) : ¬ admissible 13 (extend13 w) := by
  intro h
  exact exhausted13
    (w 0)
    (w 1)
    (w 2)
    (h 5 2 (by decide) (by decide) (by decide))
    (w 3)
    (h 3 2 (by decide) (by decide) (by decide))
    (w 4)
    (h 1 2 (by decide) (by decide) (by decide))
    (w 5)
    ⟨(h 1 4 (by decide) (by decide) (by decide)), (h 7 2 (by decide) (by decide) (by decide))⟩
    (w 6)
    (w 7)
    ⟨(h 3 1 (by decide) (by decide) (by decide)), (h 3 3 (by decide) (by decide) (by decide)), (h 4 1 (by decide) (by decide) (by decide))⟩
    (w 8)
    ⟨(h 5 1 (by decide) (by decide) (by decide)), (h 6 1 (by decide) (by decide) (by decide))⟩
    (w 9)
    ⟨(h 1 3 (by decide) (by decide) (by decide)), (h 4 2 (by decide) (by decide) (by decide)), (h 4 3 (by decide) (by decide) (by decide)), (h 6 2 (by decide) (by decide) (by decide)), (h 7 1 (by decide) (by decide) (by decide)), (h 8 1 (by decide) (by decide) (by decide))⟩
    (w 10)
    ⟨(h 1 1 (by decide) (by decide) (by decide)), (h 2 1 (by decide) (by decide) (by decide)), (h 2 2 (by decide) (by decide) (by decide)), (h 2 3 (by decide) (by decide) (by decide))⟩

def extend16 (w : Fin 10 → Fin 3) : Nat → Nat
  | 7 => (w 0).val
  | 5 => (w 1).val
  | 9 => (w 2).val
  | 11 => (w 3).val
  | 13 => (w 4).val
  | 1 => (w 5).val
  | 10 => (w 6).val
  | 8 => (w 7).val
  | 6 => (w 8).val
  | 4 => (w 9).val
  | p => 3+p

private theorem exhausted16 :
  ∀ x0 : Fin 3,
  ∀ x1 : Fin 3,
  ∀ x2 : Fin 3,
  (good 6 x1.val x0.val x2.val = true) →
  ∀ x3 : Fin 3,
  (good x1.val x0.val x2.val x3.val = true) →
  ∀ x4 : Fin 3,
  (good x0.val x2.val x3.val x4.val = true ∧ good x2.val x3.val x4.val 18 = true) →
  ∀ x5 : Fin 3,
  (good x5.val 6 x1.val x0.val = true ∧ good x5.val x1.val x2.val x4.val = true) →
  ∀ x6 : Fin 3,
  (good x0.val x6.val x4.val 19 = true ∧ good x2.val x6.val x3.val 15 = true ∧ good x6.val x3.val 15 x4.val = true) →
  ∀ x7 : Fin 3,
  (good 5 x1.val x7.val x3.val = true ∧ good x1.val x7.val x3.val 17 = true ∧ good x0.val x7.val x2.val x6.val = true ∧ good x7.val x2.val x6.val x3.val = true) →
  ∀ x8 : Fin 3,
  (good x5.val x8.val x3.val 19 = true ∧ good x1.val x8.val x0.val x7.val = true ∧ good x8.val x0.val x7.val x2.val = true ∧ good x8.val x7.val x6.val 15 = true) →
  ∀ x9 : Fin 3,
  (good x5.val x9.val x0.val x6.val = true ∧ good 5 x9.val x8.val x7.val = true ∧ good 6 x9.val x1.val x8.val = true ∧ good x9.val x1.val x8.val x0.val = true ∧ good x9.val x8.val x7.val x6.val = true ∧ good x9.val x0.val x6.val x4.val = true) →
  False := by decide +kernel

theorem obstruction16 (w : Fin 10 → Fin 3) : ¬ admissible 16 (extend16 w) := by
  intro h
  exact exhausted16
    (w 0)
    (w 1)
    (w 2)
    (h 3 2 (by decide) (by decide) (by decide))
    (w 3)
    (h 5 2 (by decide) (by decide) (by decide))
    (w 4)
    ⟨(h 7 2 (by decide) (by decide) (by decide)), (h 9 2 (by decide) (by decide) (by decide))⟩
    (w 5)
    ⟨(h 1 2 (by decide) (by decide) (by decide)), (h 1 4 (by decide) (by decide) (by decide))⟩
    (w 6)
    ⟨(h 7 3 (by decide) (by decide) (by decide)), (h 9 1 (by decide) (by decide) (by decide)), (h 10 1 (by decide) (by decide) (by decide))⟩
    (w 7)
    ⟨(h 2 3 (by decide) (by decide) (by decide)), (h 5 3 (by decide) (by decide) (by decide)), (h 7 1 (by decide) (by decide) (by decide)), (h 8 1 (by decide) (by decide) (by decide))⟩
    (w 8)
    ⟨(h 1 5 (by decide) (by decide) (by decide)), (h 5 1 (by decide) (by decide) (by decide)), (h 6 1 (by decide) (by decide) (by decide)), (h 6 2 (by decide) (by decide) (by decide))⟩
    (w 9)
    ⟨(h 1 3 (by decide) (by decide) (by decide)), (h 2 2 (by decide) (by decide) (by decide)), (h 3 1 (by decide) (by decide) (by decide)), (h 4 1 (by decide) (by decide) (by decide)), (h 4 2 (by decide) (by decide) (by decide)), (h 4 3 (by decide) (by decide) (by decide))⟩

def twelve : List Nat := [0, 0, 1, 2, 1, 0, 2, 1, 0, 1, 2, 2]

theorem twelveWorks : twelve.length = 12 ∧ twelve.eraseDups.length = 3 ∧
    ∀ a : Fin 12, ∀ d : Fin 5, 0 < d.val → a.val+3*d.val < 12 →
      good twelve[a.val]! twelve[a.val+d.val]! twelve[a.val+2*d.val]! twelve[a.val+3*d.val]! = true := by
  decide +kernel

end SparsePalettes
