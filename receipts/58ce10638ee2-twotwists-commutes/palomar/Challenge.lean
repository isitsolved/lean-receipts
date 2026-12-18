module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 58ce10638ee2; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem Selector.commutes :
    ∀ {K : Type} [inst : Lean.Grind.Field K] [Lean.Grind.IsCharP K 2] {H : Type} (z : K) (d : Nat),
      Trace47.Allowed d →
        Trace47.Primitive47 z →
          ∀ (conj : Nat → H → H),
            (∀ (h : H), conj 0 h = h) →
              ∀ (pair : H → H → K),
                (∀ (x y : H), (∀ (t : H), pair x t = pair y t) → x = y) →
                  (∀ (x t : H), pair x t ^ 2 ^ (6 * d) = pair x t) →
                    (∀ (x t : H), ∃ a b c, ∀ (i : Nat), pair (conj i x) t = a + b * (z ^ 2) ^ i + c * (z ^ 45) ^ i) →
                      ∀ (x : H) (i : Nat), conj i x = x := by
  sorry

theorem Selector.noSquare :
    ∀ {K : Type} [inst : Lean.Grind.Field K] (z : K) (d : Nat),
      Trace47.Allowed d → Trace47.Primitive47 z → ∀ (j : Fin 47), ↑j ≠ 0 → ((z ^ ↑j) ^ 2) ^ 2 ^ (6 * d) ≠ (z ^ ↑j) ^ 2 := by
  sorry

theorem Selector.select :
    ∀ {K : Type} [inst : Lean.Grind.Field K] [Lean.Grind.IsCharP K 2] [DecidableEq K] (t u : K),
      t * u = 1 →
        ∀ (q : Nat),
          (t ^ 2) ^ q ≠ t ^ 2 →
            ∀ (l r a b : List K),
              (∀ (x : K), x ∈ l → x ^ q = x) →
                (∀ (x : K), x ∈ r → x ^ q = x ∧ x ≠ 0) →
                  (∀ (x : K), x ∈ a → x ^ q = x) →
                    (∀ (x : K), x ∈ b → x ^ q = x ∧ x ≠ 0) →
                      (List.map (fun x => u * x) l ++ List.map (fun x => t * x) r).Perm
                          (List.map (fun x => u * x) a ++ List.map (fun x => t * x) b) →
                        l.Perm a := by
  sorry

end