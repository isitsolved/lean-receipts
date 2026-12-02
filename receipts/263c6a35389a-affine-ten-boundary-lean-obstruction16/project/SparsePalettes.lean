import Std

set_option maxHeartbeats 0
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 0
set_option maxRecDepth 100000

namespace SparsePalettes

def good (p q r s : Nat) : Bool :=
  decide (3 ≤ [p,q,r,s].eraseDups.length)

def admissible (N : Nat) (f : Nat → Nat) : Prop :=
  ∀ a d : Nat, 1 ≤ a → 1 ≤ d → a + 3*d ≤ N → good (f a) (f (a+d)) (f (a+2*d)) (f (a+3*d)) = true

def extend16 (w : Fin 10 → Fin 3) : Nat → Nat
  | 10 => (w 0).val
  | 8 => (w 1).val
  | 12 => (w 2).val
  | 6 => (w 3).val
  | 4 => (w 4).val
  | 16 => (w 5).val
  | 7 => (w 6).val
  | 9 => (w 7).val
  | 11 => (w 8).val
  | 13 => (w 9).val
  | p => 3+p

private theorem exhausted16 :
  ∀ x0 : Fin 3,
  ∀ x1 : Fin 3,
  ∀ x2 : Fin 3,
  (good x1.val x0.val x2.val 17 = true) →
  ∀ x3 : Fin 3,
  (good x3.val x1.val x0.val x2.val = true) →
  ∀ x4 : Fin 3,
  (good 5 x4.val x3.val x1.val = true ∧ good x4.val x3.val x1.val x0.val = true) →
  ∀ x5 : Fin 3,
  (good x4.val x1.val x2.val x5.val = true ∧ good x0.val x2.val 17 x5.val = true) →
  ∀ x6 : Fin 3,
  (good 4 x4.val x6.val x0.val = true ∧ good x4.val 8 x3.val x6.val = true ∧ good 8 x3.val x6.val x1.val = true) →
  ∀ x7 : Fin 3,
  (good 6 x3.val x7.val x2.val = true ∧ good x3.val x6.val x1.val x7.val = true ∧ good x3.val x7.val x2.val 18 = true ∧ good x6.val x1.val x7.val x0.val = true) →
  ∀ x8 : Fin 3,
  (good 4 x3.val x8.val x5.val = true ∧ good 8 x6.val x7.val x8.val = true ∧ good x1.val x7.val x0.val x8.val = true ∧ good x7.val x0.val x8.val x2.val = true) →
  ∀ x9 : Fin 3,
  (good x4.val x6.val x0.val x9.val = true ∧ good x6.val x7.val x8.val x9.val = true ∧ good x6.val x0.val x9.val x5.val = true ∧ good x7.val x8.val x9.val 18 = true ∧ good x0.val x8.val x2.val x9.val = true ∧ good x8.val x2.val x9.val 17 = true) →
  False := by decide +kernel

theorem obstruction16 (w : Fin 10 → Fin 3) : ¬ admissible 16 (extend16 w) := by
  intro h
  exact exhausted16
    (w 0)
    (w 1)
    (w 2)
    (h 8 2 (by decide) (by decide) (by decide))
    (w 3)
    (h 6 2 (by decide) (by decide) (by decide))
    (w 4)
    ⟨(h 2 2 (by decide) (by decide) (by decide)), (h 4 2 (by decide) (by decide) (by decide))⟩
    (w 5)
    ⟨(h 4 4 (by decide) (by decide) (by decide)), (h 10 2 (by decide) (by decide) (by decide))⟩
    (w 6)
    ⟨(h 1 3 (by decide) (by decide) (by decide)), (h 4 1 (by decide) (by decide) (by decide)), (h 5 1 (by decide) (by decide) (by decide))⟩
    (w 7)
    ⟨(h 3 3 (by decide) (by decide) (by decide)), (h 6 1 (by decide) (by decide) (by decide)), (h 6 3 (by decide) (by decide) (by decide)), (h 7 1 (by decide) (by decide) (by decide))⟩
    (w 8)
    ⟨(h 1 5 (by decide) (by decide) (by decide)), (h 5 2 (by decide) (by decide) (by decide)), (h 8 1 (by decide) (by decide) (by decide)), (h 9 1 (by decide) (by decide) (by decide))⟩
    (w 9)
    ⟨(h 4 3 (by decide) (by decide) (by decide)), (h 7 2 (by decide) (by decide) (by decide)), (h 7 3 (by decide) (by decide) (by decide)), (h 9 2 (by decide) (by decide) (by decide)), (h 10 1 (by decide) (by decide) (by decide)), (h 11 1 (by decide) (by decide) (by decide))⟩

def extend18 (w : Fin 10 → Fin 3) : Nat → Nat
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
  | p => 3+p

private theorem exhausted18 :
  ∀ x0 : Fin 3,
  ∀ x1 : Fin 3,
  ∀ x2 : Fin 3,
  (good x1.val x0.val x2.val 14 = true) →
  ∀ x3 : Fin 3,
  (good x3.val x1.val x0.val x2.val = true) →
  ∀ x4 : Fin 3,
  (good x4.val x3.val x1.val x0.val = true) →
  ∀ x5 : Fin 3,
  (good x4.val x1.val x2.val x5.val = true ∧ good x1.val x2.val x5.val 20 = true ∧ good x0.val x2.val 14 x5.val = true) →
  ∀ x6 : Fin 3,
  (good x4.val 5 x3.val x6.val = true ∧ good 5 x3.val x6.val x1.val = true) →
  ∀ x7 : Fin 3,
  (good x3.val x6.val x1.val x7.val = true ∧ good x3.val x7.val x2.val 15 = true ∧ good x6.val x1.val x7.val x0.val = true) →
  ∀ x8 : Fin 3,
  (good 5 x6.val x7.val x8.val = true ∧ good x3.val x8.val x5.val 21 = true ∧ good x1.val x7.val x0.val x8.val = true ∧ good x7.val x0.val x8.val x2.val = true) →
  ∀ x9 : Fin 3,
  (good x4.val x6.val x0.val x9.val = true ∧ good x6.val x7.val x8.val x9.val = true ∧ good x6.val x0.val x9.val x5.val = true ∧ good x7.val x8.val x9.val 15 = true ∧ good x0.val x8.val x2.val x9.val = true ∧ good x0.val x9.val x5.val 19 = true ∧ good x8.val x2.val x9.val 14 = true) →
  False := by decide +kernel

theorem obstruction18 (w : Fin 10 → Fin 3) : ¬ admissible 18 (extend18 w) := by
  intro h
  exact exhausted18
    (w 0)
    (w 1)
    (w 2)
    (h 5 2 (by decide) (by decide) (by decide))
    (w 3)
    (h 3 2 (by decide) (by decide) (by decide))
    (w 4)
    (h 1 2 (by decide) (by decide) (by decide))
    (w 5)
    ⟨(h 1 4 (by decide) (by decide) (by decide)), (h 5 4 (by decide) (by decide) (by decide)), (h 7 2 (by decide) (by decide) (by decide))⟩
    (w 6)
    ⟨(h 1 1 (by decide) (by decide) (by decide)), (h 2 1 (by decide) (by decide) (by decide))⟩
    (w 7)
    ⟨(h 3 1 (by decide) (by decide) (by decide)), (h 3 3 (by decide) (by decide) (by decide)), (h 4 1 (by decide) (by decide) (by decide))⟩
    (w 8)
    ⟨(h 2 2 (by decide) (by decide) (by decide)), (h 3 5 (by decide) (by decide) (by decide)), (h 5 1 (by decide) (by decide) (by decide)), (h 6 1 (by decide) (by decide) (by decide))⟩
    (w 9)
    ⟨(h 1 3 (by decide) (by decide) (by decide)), (h 4 2 (by decide) (by decide) (by decide)), (h 4 3 (by decide) (by decide) (by decide)), (h 6 2 (by decide) (by decide) (by decide)), (h 7 1 (by decide) (by decide) (by decide)), (h 7 3 (by decide) (by decide) (by decide)), (h 8 1 (by decide) (by decide) (by decide))⟩

def nineteen : List Nat := [4, 5, 0, 7, 1, 1, 2, 0, 0, 1, 2, 2, 16, 17, 1, 19, 20, 21, 22]

theorem boundaryWorks : nineteen.length = 19 ∧
    (([3,5,6,7,8,9,10,11,12,15] : List Nat).map (fun i => nineteen[i-1]!)).eraseDups.length = 3 ∧
    ∀ a : Fin 19, ∀ d : Fin 7, 0 < d.val → a.val+3*d.val < 19 →
      good nineteen[a.val]! nineteen[a.val+d.val]! nineteen[a.val+2*d.val]! nineteen[a.val+3*d.val]! = true := by
  decide +kernel

end SparsePalettes
