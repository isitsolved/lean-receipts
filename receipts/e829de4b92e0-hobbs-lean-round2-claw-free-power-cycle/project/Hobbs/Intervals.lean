
import Hobbs.Rings

/-! The weighted length and unit chords of an indexed simple cycle. -/
open SimpleGraph
namespace Hobbs
universe u
variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

structure Weights (w : V → V → ℕ) : Prop where
  symm : ∀ x y, w x y = w y x
  cases : ∀ x y, w x y = 1 ∨ w x y = 2

namespace Ring
variable (Y : Ring G n) (w : V → V → ℕ)

def mass : ℕ := ∑ i, w (Y.v i) (Y.v (nxt i))

/-- Record each chord once, with the smaller index first. -/
def Chord (i j : Fin n) : Prop :=
  i < j ∧ j ≠ nxt i ∧ j ≠ prv i ∧ G.Adj (Y.v i) (Y.v j) ∧ w (Y.v i) (Y.v j) = 1

open scoped Classical in
noncomputable def chords : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => Y.Chord w p.1 p.2

theorem mem_chords {i j : Fin n} : (i, j) ∈ Y.chords w ↔ Y.Chord w i j := by
  simp [chords]

noncomputable def available : Finset (Fin n) :=
  Finset.univ \ (Y.chords w).image Prod.fst

theorem available_card : n - (Y.chords w).card ≤ (Y.available w).card := by
  rw [available, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin]
  exact Nat.sub_le_sub_left Finset.card_image_le _

theorem available_excludes {i j : Fin n} (hi : i ∈ Y.available w) : ¬ Y.Chord w i j := by
  intro h
  exact (Finset.mem_sdiff.mp hi).2
    (Finset.mem_image.mpr ⟨(i,j), (Y.mem_chords w).mpr h, rfl⟩)

theorem mass_bounds (hw : Weights w) : n ≤ Y.mass w ∧ Y.mass w ≤ 2*n := by
  have lo : ∀ i, 1 ≤ w (Y.v i) (Y.v (nxt i)) := by
    intro i
    rcases hw.cases (Y.v i) (Y.v (nxt i)) with h | h <;> omega
  have hi : ∀ i, w (Y.v i) (Y.v (nxt i)) ≤ 2 := by
    intro i
    rcases hw.cases (Y.v i) (Y.v (nxt i)) with h | h <;> omega
  constructor
  · simpa [mass] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => lo i)
  · simpa [mass, Nat.mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)

end Ring

/-- This is the interval obstruction of (A1), written without division. -/
def Avoids (G : SimpleGraph V) (w : V → V → ℕ) : Prop :=
  ∀ ⦃n⦄ (Y : Ring G n) (k : ℕ), 2 ≤ k →
    Y.mass w ≤ 2^k → Y.mass w + (n - (Y.chords w).card) < 2^k

end Hobbs
