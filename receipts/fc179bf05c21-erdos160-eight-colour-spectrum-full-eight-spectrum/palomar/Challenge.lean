module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt fc179bf05c21; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   ProgressionColours.Blocked
--   ProgressionColours.Valid
--   ProgressionColours.Mono
--   ProgressionColours.progression
--   ProgressionColours.SafeFor
--   ProgressionColours.Universal
--   ProgressionColours.Eight.Word
--   ProgressionColours.Eight.shade
--   ProgressionColours.Eight.mask
--   ProgressionColours.Eight.forbidden
--   ProgressionColours.Hits
--   ProgressionColours.mark
--   ProgressionColours.Insertion.insertAt

theorem ProgressionColours.Eight.full_eight_spectrum :
    ∀ (a d : ℕ),
      ProgressionColours.Blocked 78 2 a d →
        ∃ c, ProgressionColours.Valid 78 2 c ∧ ProgressionColours.Mono c (ProgressionColours.progression a d 2) := by
  sorry

theorem ProgressionColours.Eight.eight_iff_unrestricted :
    ∀ S ⊆ Finset.range 78,
      ProgressionColours.SafeFor (Fin 8) 78 2 S ↔ ProgressionColours.Universal 78 2 S := by
  sorry

theorem ProgressionColours.Eight.eight_optimum :
    ∃ S ⊆ Finset.range 78,
      ProgressionColours.SafeFor (Fin 8) 78 2 S ∧
        S.card = 52 ∧ ∀ A ⊆ Finset.range 78, ProgressionColours.SafeFor (Fin 8) 78 2 A → A.card ≤ S.card := by
  sorry

theorem ProgressionColours.Eight.every_word_valid :
    ∀ (w : ProgressionColours.Eight.Word),
      ProgressionColours.Valid 78 2 (ProgressionColours.Eight.shade w) := by
  sorry

theorem ProgressionColours.Eight.reflect_valid :
    ∀ {α : Type u_1} {c : ℕ → α},
      ProgressionColours.Valid 78 2 c → ProgressionColours.Valid 78 2 fun i => c (77 - i) := by
  sorry

theorem ProgressionColours.Eight.bit_correct :
    ∀ (w : ProgressionColours.Eight.Word) (i : Fin 78),
      (ProgressionColours.Eight.mask (ProgressionColours.Eight.shade w ↑i)).testBit (128 * ↑w + ↑i) = true := by
  sorry

theorem ProgressionColours.Eight.masks_correct :
    ∀ (u v : Fin 8) (d : Fin 26),
      0 < ↑d →
        ProgressionColours.Eight.forbidden (ProgressionColours.Eight.mask u ||| ProgressionColours.Eight.mask v) ↑d = 0 := by
  sorry

theorem ProgressionColours.safe_iff_hits_of_attainable :
    ∀ {α : Type u_1} {N k : ℕ},
      ∀ S ⊆ Finset.range N,
        (∀ (a d : ℕ),
            ProgressionColours.Blocked N k a d →
              ∃ c, ProgressionColours.Valid N k c ∧ ProgressionColours.Mono c (ProgressionColours.progression a d k)) →
          (ProgressionColours.SafeFor α N k S ↔ ProgressionColours.Hits N k (Finset.range N \ S)) := by
  sorry

theorem ProgressionColours.coprime_intersection :
    ∀ {N k a d b e : ℕ},
      ProgressionColours.Blocked N k a d →
        d.Coprime (k + 1).factorial →
          0 < e →
            b + (k + 1) * e < N →
              ∀ {x y : ℕ},
                x ∈ ProgressionColours.progression a d k →
                  y ∈ ProgressionColours.progression a d k →
                    x ∈ ProgressionColours.progression b e (k + 1) → y ∈ ProgressionColours.progression b e (k + 1) → x = y := by
  sorry

theorem ProgressionColours.fresh_valid :
    ∀ {N k : ℕ} {α : Type u_1} {c : ℕ → α},
      ProgressionColours.Valid N k c →
        ∀ (P : Finset ℕ),
          (∀ (b e : ℕ),
              0 < e →
                b + (k + 1) * e < N →
                  ∀ x ∈ P,
                    ∀ y ∈ P,
                      x ∈ ProgressionColours.progression b e (k + 1) →
                        y ∈ ProgressionColours.progression b e (k + 1) → x = y) →
            ProgressionColours.Valid N k (ProgressionColours.mark P c) := by
  sorry

theorem ProgressionColours.bounded_palette_coprime :
    ∀ {N k a d K : ℕ},
      ProgressionColours.Blocked N k a d →
        d.Coprime (k + 1).factorial →
          ∀ (c : ℕ → Fin K),
            ProgressionColours.Valid N k c →
              ∃ c', ProgressionColours.Valid N k c' ∧ ProgressionColours.Mono c' (ProgressionColours.progression a d k) := by
  sorry

theorem ProgressionColours.sharp_with_one_extra :
    ∀ {q K : ℕ},
      0 < q →
        q.Coprime 6 →
          ∀ (c : ℕ → Fin K),
            ProgressionColours.Valid (3 * q) 2 c →
              ∃ S ⊆ Finset.range (3 * q),
                ProgressionColours.SafeFor (Fin (K + 1)) (3 * q) 2 S ∧
                  S.card = 2 * q ∧
                    ∀ A ⊆ Finset.range (3 * q), ProgressionColours.SafeFor (Fin (K + 1)) (3 * q) 2 A → A.card ≤ S.card := by
  sorry

theorem ProgressionColours.Insertion.insertion_any_colour :
    ∀ (p : Fin 78) (col : ℕ),
      ¬ProgressionColours.Valid 78 2 (ProgressionColours.Insertion.insertAt (↑p) col) := by
  sorry

end