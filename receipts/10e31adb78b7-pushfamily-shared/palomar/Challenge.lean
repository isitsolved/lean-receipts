module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 10e31adb78b7; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Block.big
--   Block.other
--   Block.short
--   Block.n
--   Block.ls
--   Push.Grp
--   Push.Action
--   Push.Normal
--   Push.Visit
--   Push.Simple

theorem Block.shared :
    ∀ (s x : Nat), 1 < s → s ∣ Block.big → s ∣ x → x = Block.other ∨ x ∈ Block.short → s = 3 ∨ s = 19 := by
  sorry

theorem Block.reject :
    ∀ (k : Nat),
      k ∣ Block.n → 3 ≤ k ∧ Block.big * k ≤ 3 * Block.n ∨ 19 ≤ k ∧ (Block.big + Block.other) * k ≤ 19 * Block.n → False := by
  sorry

theorem Block.isolate :
    List.filter (fun x => x % 11 == 0) Block.ls = [363] ∧
      List.filter (fun x => x % 25 == 0) Block.ls = [425] := by
  sorry

theorem Push.six :
    ∀ {P X : Type} [inst : Push.Grp P] (A : Push.Action P X) (N : P → Prop) (x : X),
      Push.Normal N →
        ∀ (T : Fin 6 → P) (seed : X),
          (∀ (y : X), Push.Visit A T seed y) →
            (∀ (i : Fin 6), ↑i < 4 → A.act (T i) x = x) →
              ∀ (delta : P), A.act delta x = x → N (T 4 * delta⁻¹) → N (T 5) → ∀ (y z : X), ∃ n, N n ∧ A.act n y = z := by
  sorry

theorem Push.stabilizerImage :
    ∀ {P X L : Type} [inst : Push.Grp P] [inst_1 : Push.Grp L] (A : Push.Action P X) (N : P → Prop)
      (x : X),
      Push.Normal N →
        ∀ (rho : P → L),
          (∀ (g h : P), A.act g x = x → A.act h x = x → rho (g * h) = rho g * rho h) →
            (∀ (l : L), ∃ g, A.act g x = x ∧ rho g = l) →
              Push.Simple L → (∃ n, N n ∧ A.act n x = x ∧ rho n ≠ 1) → ∀ (l : L), ∃ n, N n ∧ A.act n x = x ∧ rho n = l := by
  sorry

end