import Obstructions

/- The 152 finite cases for the elementary classification. The derivation of this list
   is separate. This file verifies every member, including all positive cases,
   against the literal definition of four squares avoiding a specified base. -/
namespace ForbiddenBase

private abbrev Certificate := Nat × Nat × Nat × Nat × Nat

private theorem verifyRows (h n : Nat) (cases bad : List Nat) (ws : List Certificate)
    (cover : cases = bad ++ ws.map Prod.fst)
    (valid : ∀ w ∈ ws, w.2.1 ≠ h ∧ w.2.2.1 ≠ h ∧ w.2.2.2.1 ≠ h ∧ w.2.2.2.2 ≠ h ∧
      w.2.1^2 + w.2.2.1^2 + w.2.2.2.1^2 + w.2.2.2.2^2 = w.1)
    (neg : ∀ m ∈ bad, Base h m)
    (hn : n ∈ cases) : ¬ Avoids h n ↔ Base h n := by
  refine ⟨?_,listed_bad h n⟩
  intro no
  rw [cover, List.mem_append] at hn
  rcases hn with hn | hn
  · exact neg n hn
  · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hn
    exact False.elim (no ⟨w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2, valid w hw⟩)

def candidate1 : List Nat := [1, 2, 3, 5, 6, 7, 10, 11, 14, 15, 19, 23, 30, 35, 39, 46, 51, 55, 26, 67, 91, 122, 167, 235, 286, 475]

private def certs1 : List Certificate := [
  (26, 2, 2, 3, 3),
  (67, 0, 3, 3, 7),
  (91, 3, 3, 3, 8),
  (122, 0, 3, 7, 8),
  (167, 3, 3, 7, 10),
  (235, 3, 8, 9, 9),
  (286, 0, 3, 9, 14),
  (475, 0, 3, 5, 21)]

private theorem checked1 (n : Nat) (hn : n ∈ candidate1) :
    ¬ Avoids 1 n ↔ Base 1 n := by
  apply verifyRows 1 n candidate1 blocked1 certs1 (by decide +kernel) _ _ hn
  · decide +kernel
  · intro m hm
    exact Or.inl ⟨rfl,hm⟩

def candidate2 : List Nat := [5, 6, 7, 13, 14, 15, 21, 22, 23, 29, 30, 31, 38, 65, 70, 85, 94]

private def certs2 : List Certificate := [
  (38, 0, 1, 1, 6),
  (65, 0, 0, 1, 8),
  (70, 0, 3, 5, 6),
  (85, 0, 0, 6, 7),
  (94, 0, 3, 6, 7)]

private theorem checked2 (n : Nat) (hn : n ∈ candidate2) :
    ¬ Avoids 2 n ↔ Base 2 n := by
  apply verifyRows 2 n candidate2 blocked2 certs2 (by decide +kernel) _ _ hn
  · decide +kernel
  · intro m hm
    exact Or.inr (Or.inl ⟨rfl,hm⟩)

def candidate3 : List Nat := [11, 14, 15, 23, 35, 47, 59, 71, 95, 18, 21, 27, 30, 33, 39, 42, 45, 50, 51, 54, 57, 63, 66, 74, 75, 78, 83, 87, 90, 99, 110, 111, 123, 135, 138, 147, 150, 155, 158, 159, 162, 171, 179, 183, 195, 203, 215, 218, 239, 255, 267, 299, 323, 335, 338, 359, 383, 398, 455, 503, 515, 611, 635, 650, 743, 755, 803, 1079, 1535, 1595, 1943, 2483]

private def certs3 : List Certificate := [
  (18, 0, 1, 1, 4),
  (21, 0, 1, 2, 4),
  (27, 0, 1, 1, 5),
  (30, 0, 1, 2, 5),
  (33, 0, 1, 4, 4),
  (39, 1, 1, 1, 6),
  (42, 0, 1, 4, 5),
  (45, 0, 2, 4, 5),
  (50, 0, 0, 1, 7),
  (51, 0, 1, 1, 7),
  (54, 0, 1, 2, 7),
  (57, 0, 2, 2, 7),
  (63, 1, 1, 5, 6),
  (66, 0, 1, 1, 8),
  (74, 0, 0, 5, 7),
  (75, 0, 1, 5, 7),
  (78, 0, 2, 5, 7),
  (83, 0, 1, 1, 9),
  (87, 1, 1, 2, 9),
  (90, 0, 1, 5, 8),
  (99, 0, 1, 7, 7),
  (110, 0, 2, 5, 9),
  (111, 1, 2, 5, 9),
  (123, 0, 1, 1, 11),
  (135, 1, 2, 7, 9),
  (138, 0, 1, 4, 11),
  (147, 0, 1, 5, 11),
  (150, 0, 1, 7, 10),
  (155, 0, 5, 7, 9),
  (158, 0, 1, 6, 11),
  (159, 1, 1, 6, 11),
  (162, 0, 0, 9, 9),
  (171, 0, 1, 1, 13),
  (179, 0, 7, 7, 9),
  (183, 1, 1, 9, 10),
  (195, 0, 1, 5, 13),
  (203, 0, 1, 9, 11),
  (215, 2, 7, 9, 9),
  (218, 0, 0, 7, 13),
  (239, 1, 6, 9, 11),
  (255, 1, 2, 5, 15),
  (267, 0, 5, 11, 11),
  (299, 0, 5, 7, 15),
  (323, 0, 7, 7, 15),
  (335, 2, 5, 9, 15),
  (338, 0, 0, 7, 17),
  (359, 1, 9, 9, 14),
  (383, 1, 6, 11, 15),
  (398, 0, 1, 6, 19),
  (455, 1, 2, 15, 15),
  (503, 1, 5, 6, 21),
  (515, 0, 1, 15, 17),
  (611, 0, 1, 9, 23),
  (635, 0, 5, 9, 23),
  (650, 0, 0, 5, 25),
  (743, 1, 6, 9, 25),
  (755, 0, 1, 5, 27),
  (803, 0, 1, 19, 21),
  (1079, 1, 5, 18, 27),
  (1535, 1, 2, 21, 33),
  (1595, 0, 1, 15, 37),
  (1943, 1, 6, 15, 41),
  (2483, 0, 1, 9, 49)]

private theorem checked3 (n : Nat) (hn : n ∈ candidate3) :
    ¬ Avoids 3 n ↔ Base 3 n := by
  apply verifyRows 3 n candidate3 blocked3 certs3 (by decide +kernel) _ _ hn
  · decide +kernel
  · intro m hm
    exact Or.inr (Or.inr (Or.inl ⟨rfl,hm⟩))

def candidate4 : List Nat := [25, 97, 145, 337]

private def certs4 : List Certificate := [
  (25, 0, 0, 0, 5),
  (97, 0, 5, 6, 6),
  (145, 0, 0, 1, 12),
  (337, 0, 0, 9, 16)]

private theorem checked4 (n : Nat) (hn : n ∈ candidate4) :
    ¬ Avoids 4 n ↔ Base 4 n := by
  apply verifyRows 4 n candidate4 [] certs4 (by decide +kernel) _ _ hn
  · decide +kernel
  · intro m hm
    simp at hm

def candidate5 : List Nat := [79, 211, 451]

private def certs5 : List Certificate := [
  (211, 0, 3, 9, 11),
  (451, 0, 1, 3, 21)]

private theorem checked5 (n : Nat) (hn : n ∈ candidate5) :
    ¬ Avoids 5 n ↔ Base 5 n := by
  apply verifyRows 5 n candidate5 blocked5 certs5 (by decide +kernel) _ _ hn
  · decide +kernel
  · intro m hm
    exact Or.inr (Or.inr (Or.inr ⟨rfl,hm⟩))

def candidate6 : List Nat := [53, 65, 125, 137, 149, 221, 245, 269, 281, 305, 317, 365, 377, 461, 497, 521, 581, 677, 725, 737, 797, 941, 965, 1025, 1145, 1157, 1385, 1445, 1817, 2897]

private def certs6 : List Certificate := [
  (53, 0, 0, 2, 7),
  (65, 0, 0, 1, 8),
  (125, 0, 0, 2, 11),
  (137, 0, 0, 4, 11),
  (149, 0, 0, 7, 10),
  (221, 0, 0, 5, 14),
  (245, 0, 0, 7, 14),
  (269, 0, 0, 10, 13),
  (281, 0, 0, 5, 16),
  (305, 0, 0, 4, 17),
  (317, 0, 0, 11, 14),
  (365, 0, 0, 2, 19),
  (377, 0, 0, 4, 19),
  (461, 0, 0, 10, 19),
  (497, 0, 2, 3, 22),
  (521, 0, 0, 11, 20),
  (581, 0, 1, 2, 24),
  (677, 0, 0, 1, 26),
  (725, 0, 0, 7, 26),
  (737, 0, 2, 2, 27),
  (797, 0, 0, 11, 26),
  (941, 0, 0, 10, 29),
  (965, 0, 0, 2, 31),
  (1025, 0, 0, 1, 32),
  (1145, 0, 0, 11, 32),
  (1157, 0, 0, 1, 34),
  (1385, 0, 0, 4, 37),
  (1445, 0, 0, 1, 38),
  (1817, 0, 2, 7, 42),
  (2897, 0, 0, 31, 44)]

private theorem checked6 (n : Nat) (hn : n ∈ candidate6) :
    ¬ Avoids 6 n ↔ Base 6 n := by
  apply verifyRows 6 n candidate6 [] certs6 (by decide +kernel) _ _ hn
  · decide +kernel
  · intro m hm
    simp at hm

def candidate : Nat → List Nat
  | 1 => candidate1
  | 2 => candidate2
  | 3 => candidate3
  | 4 => candidate4
  | 5 => candidate5
  | 6 => candidate6
  | _ => []

theorem allCandidates (h n : Nat) (hc : n ∈ candidate h) :
    ¬ Avoids h n ↔ Base h n := by
  match h with
  | 0 => simp [candidate] at hc
  | 1 => exact checked1 n hc
  | 2 => exact checked2 n hc
  | 3 => exact checked3 n hc
  | 4 => exact checked4 n hc
  | 5 => exact checked5 n hc
  | 6 => exact checked6 n hc
  | _ + 7 => simp [candidate] at hc

-- This explicitly records the remaining interface to the mathematical argument
-- for a direct table argument. Classification.lean instead uses scaled rows and allCandidates.
theorem classificationFromCandidates
    (lagrange : ∀ n : Nat, Four n)
    (toList : ∀ h n : Nat, 0 < h → n%4 ≠ 0 → ¬ Avoids h n → n ∈ candidate h)
    (h n : Nat) (hh : 0 < h) : ¬ Avoids h n ↔ Obstruction h n := by
  apply reduction lagrange _ h n hh
  intro r m hr hm hb
  apply Classical.byContradiction
  intro bad
  exact hb ((allCandidates r m (toList r m hr hm bad)).mp bad)

#print axioms allCandidates
#print axioms classificationFromCandidates
end ForbiddenBase
