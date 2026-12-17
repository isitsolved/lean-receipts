module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt c087cc2d94be; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Nussbaum.Formula
--   Nussbaum.State
--   Nussbaum.Formula.eval
--   Nussbaum.transform

theorem Nussbaum.period_bound :
    ∀ {n p : ℕ} [NeZero p] (f : Fin n → Nussbaum.Formula n) (x : ZMod p → Nussbaum.State n),
      Function.Injective x → (∀ (t : ZMod p) (i : Fin n), x (t + 1) i = Nussbaum.Formula.eval (x t) (f i)) → p ≤ 2 ^ n := by
  sorry

theorem Nussbaum.least_period_bound :
    ∀ {n : ℕ} (f : Fin n → Nussbaum.Formula n) (x : Nussbaum.State n),
      Function.minimalPeriod (Nussbaum.transform f) x ≤ 2 ^ n := by
  sorry

theorem Nussbaum.maximum_attained :
    ∀ (n : ℕ), ∃ f x, Function.minimalPeriod (Nussbaum.transform f) x = 2 ^ n := by
  sorry

theorem Nussbaum.face_packing :
    ∀ {G : Type} [inst : AddCommGroup G] [inst_1 : Fintype G] {n : ℕ}
      (F : G → Fin n → Option Bool),
      Function.Injective F →
        (∀ (a b t : G),
            (∀ (i : Fin n) (p q : Bool), F a i = some p → F b i = some q → p = q) →
              ∀ (i : Fin n) (p q : Bool), F (a + t) i = some p → F (b + t) i = some q → p = q) →
          ∀ (V : Finset (Fin n → Bool)),
            (∀ (g : G) (x : Fin n → Bool), (∀ (i : Fin n) (b : Bool), F g i = some b → x i = b) → x ∈ V) →
              Fintype.card G ≤ V.card := by
  sorry

end