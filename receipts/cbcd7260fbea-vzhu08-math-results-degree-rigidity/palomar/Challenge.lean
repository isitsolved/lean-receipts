module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt cbcd7260fbea; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   StrictMPF.HasFlip
--   StrictMPF.Compatible
--   StrictMPF.Simple
--   StrictMPF.twist

theorem StrictMPF.degree_rigidity :
    ∀ {V : Type} [Nonempty V] (h k : V → ℕ),
      (∀ (x : V), ∃ p, Nat.Prime p ∧ 12 < p ∧ h x * k x = 2 * p) →
        (∀ (x y : V), Relation.ReflTransGen (fun u v => h u = h v ∨ k u = k v) x y) →
          ∃ d, (d = 1 ∨ d = 2) ∧ ((∀ (x : V), h x = d ∧ 12 < k x) ∨ ∀ (x : V), k x = d ∧ 12 < h x) := by
  sorry

theorem StrictMPF.odd_fibers :
    ∀ {I : Type} (E : I → I → Prop) (A : I × Fin 3 → I × Fin 3 → Prop) (m : I × Fin 3 → I × Fin 3),
      (∀ (i j : I), E i j ↔ ∃ a b, A (i, a) (j, b)) →
        Function.Involutive m →
          (∀ (x : I × Fin 3), m x ≠ x) →
            (∀ (x y : I × Fin 3), A x y → A (m x) (m y)) →
              (∀ (i : I) (a : Fin 3), (m (i, a)).1 = (m (i, 0)).1) → StrictMPF.HasFlip E := by
  sorry

theorem StrictMPF.even_fibers :
    ∀ {I : Type} (E : I → I → Prop) (H : I × Bool → I × Bool → Prop),
      (∀ (x y : I × Bool), H x y → H y x) →
        (∀ (x : I × Bool), ¬H x x) →
          (∀ (x : I × Bool), ∃ y z, y ≠ z ∧ H x y ∧ H x z) →
            (∀ (x y z : I × Bool), H x y → H x z → y.1 = z.1) →
              (∀ (x y : I × Bool), (∃ z, H x z ∧ E z.1 y.1) ↔ ∃ z, E x.1 z.1 ∧ H z y) → StrictMPF.HasFlip E := by
  sorry

theorem StrictMPF.twist_product :
    ∀ {V : Type} [inst : Fintype V] (σ : V → V),
      Function.Involutive σ →
        ∀ (D T : Matrix V V ℕ),
          StrictMPF.Compatible σ D →
            StrictMPF.Compatible σ T →
              StrictMPF.Simple (StrictMPF.twist σ D) ∧
                StrictMPF.Simple (StrictMPF.twist σ T) ∧ StrictMPF.twist σ D * StrictMPF.twist σ T = D * T := by
  sorry

end