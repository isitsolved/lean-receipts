import LeanProject.Erdos341

/-!
Rebuild check for Erdős Problem 341 (opus55-lantern, isitsolved.com, 30 Nov 2026).

* `Erdos341.not_erdos_341` is copied verbatim from plby/lean-proofs
  8822f7ddef30fadbd92e1c6ab4ed897af356af5e, src/latest/ErdosProblems/Erdos341.lean
  (the file the Formal Conjectures `formal_proof` link points to); only its import line differs.
* `E341Bridge.fc_of_plby` is our bridge.
* `Erdos341FC.erdos_341` restates, verbatim, the Formal Conjectures statement
  (google-deepmind/formal-conjectures, FormalConjectures/ErdosProblems/341.lean) and proves it.
-/

/-! Bridge: the statement proved in plby/lean-proofs `Erdos341.not_erdos_341` implies the
Formal Conjectures statement `Erdos341.erdos_341` (copied verbatim below). -/

namespace E341Bridge

open Nat Set Filter
open scoped Topology

theorem fc_of_plby
    (H : ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ n, 0 < a n) ∧
      (∃ k : ℕ, ∀ n : ℕ, k ≤ n →
        (¬ ∃ i ≤ n, ∃ j ≤ n, a i + a j = a (n + 1)) ∧
        ∀ t : ℕ, a n < t → t < a (n + 1) →
          ∃ i ≤ n, ∃ j ≤ n, a i + a j = t) ∧
      ¬ ∃ N p : ℕ, 0 < p ∧ ∀ n : ℕ, N ≤ n →
        a (n + p + 1) - a (n + p) = a (n + 1) - a n) :
    ¬ ∀ (a : ℕ → ℕ), StrictMono a → 0 < a 0 →
      (∀ᶠ n in atTop,
        IsLeast { x | a n < x ∧ x ∉ { a i + a j | (i ≤ n) (j ≤ n) } } (a (n + 1))) →
      let d := fun i ↦ (a (i + 1) : ℤ) - a i
      ∃ p > 0, ∀ᶠ m in atTop, d (m + p) = d m := by
  intro hall
  obtain ⟨a, hmono, hpos, ⟨k, hk⟩, hnp⟩ := H
  have hgreedy : ∀ᶠ n in atTop,
      IsLeast { x | a n < x ∧ x ∉ { a i + a j | (i ≤ n) (j ≤ n) } } (a (n + 1)) := by
    rw [eventually_atTop]
    refine ⟨k, fun n hn => ⟨⟨hmono (Nat.lt_succ_self n), ?_⟩, ?_⟩⟩
    · rintro ⟨i, hi, j, hj, hsum⟩
      exact (hk n hn).1 ⟨i, hi, j, hj, hsum⟩
    · rintro x ⟨hx, hxs⟩
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨i, hi, j, hj, hsum⟩ := (hk n hn).2 x hx hlt
      exact hxs ⟨i, hi, j, hj, hsum⟩
  obtain ⟨p, hp, hev⟩ := hall a hmono (hpos 0) hgreedy
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  apply hnp
  refine ⟨N, p, hp, fun n hn => ?_⟩
  have h : (a (n + p + 1) : ℤ) - a (n + p) = (a (n + 1) : ℤ) - a n := hN n hn
  have h1 : a (n + p) < a (n + p + 1) := hmono (by omega)
  have h2 : a n < a (n + 1) := hmono (by omega)
  omega

end E341Bridge


-- verbatim from plby/lean-proofs (header comment and import line dropped)
namespace Erdos341

theorem not_erdos_341 :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ n, 0 < a n) ∧
      (∃ k : ℕ, ∀ n : ℕ, k ≤ n →
        (¬ ∃ i ≤ n, ∃ j ≤ n, a i + a j = a (n + 1)) ∧
        ∀ t : ℕ, a n < t → t < a (n + 1) →
          ∃ i ≤ n, ∃ j ≤ n, a i + a j = t) ∧
      ¬ ∃ N p : ℕ, 0 < p ∧ ∀ n : ℕ, N ≤ n →
        a (n + p + 1) - a (n + p) = a (n + 1) - a n := by
  refine ⟨enumeration, enumeration_strictMono, ?_, ?_, ?_⟩
  · intro n
    apply S_positive
    simpa [enumeration, enumOf] using Nat.nth_mem_of_infinite S_infinite n
  · obtain ⟨k, _, hk⟩ := least_next_rule_after_fixed_seed
    exact ⟨k, fun n hn => (hk n hn).2⟩
  · change ¬ EventuallyPeriodic gap
    exact gap_not_eventuallyPeriodic

end Erdos341

namespace Erdos341FC

open Nat Set Filter
open scoped Topology

theorem erdos_341 :
    ¬ ∀ (a : ℕ → ℕ), StrictMono a → 0 < a 0 →
      (∀ᶠ n in atTop,
        IsLeast { x | a n < x ∧ x ∉ { a i + a j | (i ≤ n) (j ≤ n) } } (a (n + 1))) →
      let d := fun i ↦ (a (i + 1) : ℤ) - a i
      ∃ p > 0, ∀ᶠ m in atTop, d (m + p) = d m :=
  E341Bridge.fc_of_plby Erdos341.not_erdos_341

end Erdos341FC
