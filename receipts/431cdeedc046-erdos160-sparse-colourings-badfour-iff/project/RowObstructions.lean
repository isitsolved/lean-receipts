import Mathlib.Tactic
import RowNumerics

namespace RowObstructions

theorem badFour_iff : ∀ (a b c d : Fin 7),
    badFour a b c d = true ↔ ({a,b,c,d} : Finset (Fin 7)).card ≤ 2 := by decide +kernel

theorem mass_le_of_all_fail (pack : List Entry) (S : Finset Row)
    (h : ∀ e ∈ pack, ∃ r ∈ S, bad e.1 r = true) : mass pack ≤ ∑ r ∈ S, load pack r := by
  induction pack with
  | nil => simp [mass,load]
  | cons e es ih =>
    obtain ⟨r, hr, hb⟩ := h e (by simp)
    have he : e.2 ≤ ∑ q ∈ S, (if bad e.1 q then e.2 else 0) := by
      have hh := Finset.single_le_sum (f := fun q : Row => if bad e.1 q then e.2 else 0)
        (fun _ _ => Nat.zero_le _) hr
      simpa [hb] using hh
    have ht := ih (fun x hx => h x (by simp [hx]))
    simpa [mass, load, Finset.sum_add_distrib] using Nat.add_le_add he ht

theorem seven_on_subfamily (pack : List Entry) (S : Finset Row) (cap : ℕ)
    (loads : ∀ r ∈ S, load pack r ≤ cap) (small : S.card * cap < mass pack) :
    ∃ f : ℕ → Fin 7, ∀ r ∈ S, 3 ≤ ({f r.1, f (r.1 + r.2), f (r.1 + 2*r.2),
      f (r.1 + 3*r.2)} : Finset (Fin 7)).card := by
  by_contra! h
  have covered : ∀ e ∈ pack, ∃ r ∈ S, bad e.1 r = true := by
    intro e _
    obtain ⟨r, hr, hh⟩ := h (colour e.1)
    exact ⟨r,hr,(badFour_iff ..).2 (by omega)⟩
  have t := (mass_le_of_all_fail pack S covered).trans (Finset.sum_le_sum loads)
  simp at t
  omega

end RowObstructions
