module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 9eb8c246876e; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos708Exact2n.listProd
--   Erdos708Exact2n.tau
--   Erdos708Exact2n.mults
--   Erdos708Exact2n.primeDeficitPhi
--   Erdos708Exact2n.bigOmega
--   Erdos708Exact2n.IsPrime
--   Erdos708Exact2n.piStar
--   Erdos708Exact2n.piStarOdd

theorem Erdos708Exact2n.erdos708_exact_2n_n1684 :
    ∃ N0,
      ∀ (L x : Nat) (A : List Nat),
        A.length ≥ N0 →
          x ≥ 1 →
            A.Nodup →
              (∀ (a : Nat), a ∈ A → 1 ≤ a ∧ a ≤ L) →
                A.length ^ 1684 ≤ L ^ 1000 →
                  ∃ B,
                    B.Nodup ∧
                      (∀ (b : Nat), b ∈ B → b ∈ List.range' x L) ∧
                        B.length ≤ 2 * A.length ∧ Erdos708Exact2n.listProd A ∣ Erdos708Exact2n.listProd B := by
  sorry

theorem Erdos708Exact2n.erdos708_exact_2n_subquad_general :
    ∀ (L x : Nat) (A : List Nat) (T_max K_peel L23 etaDen : Nat),
      x ≥ 1 →
        A.length ≥ 1 →
          L ≥ 8 →
            A.Nodup →
              (∀ (a : Nat), a ∈ A → 1 ≤ a ∧ a ≤ L) →
                T_max ≥ 1 →
                  K_peel ≥ 1 →
                    etaDen ≥ 10 →
                      (∀ (m : Nat), 1 ≤ m → m ≤ L → Erdos708Exact2n.tau m ≤ T_max) →
                        L * L < (L23 + 1) * (L23 + 1) * (L23 + 1) →
                          16 * etaDen ≤ K_peel →
                            512 * etaDen * A.length * T_max * T_max * K_peel < L →
                              128 * etaDen * A.length * L23 * L23 < L * L →
                                64 * etaDen * A.length * (16 * A.length * T_max * K_peel) *
                                      (16 * A.length * T_max * K_peel) <
                                    L * L →
                                  128 * etaDen * A.length * (16 * A.length * T_max * K_peel) * L23 ≤ L * L →
                                    4 * etaDen * L23 ≤ L →
                                      (∀ (g : Nat) (A_i I_fresh : List Nat) (sup_len : Nat),
                                          L / (16 * A.length * T_max * K_peel) + 1 ≤ g →
                                            g ≤ L23 →
                                              L / g ≥ 1 →
                                                L / g ≤ 2 * A.length →
                                                  A_i.Nodup →
                                                    (∀ (a : Nat), a ∈ A_i → 1 ≤ a ∧ a ≤ L ∧ g ∣ a) →
                                                      I_fresh.Nodup →
                                                        (∀ (b : Nat), b ∈ I_fresh → b ∈ Erdos708Exact2n.mults x L g) →
                                                          sup_len * L ≤ 4 * A.length * L23 →
                                                            K_peel *
                                                                  (List.filter (fun b => !decide (b ∈ I_fresh))
                                                                      (Erdos708Exact2n.mults x L g)).length ≤
                                                                L / g + K_peel * sup_len →
                                                              etaDen * Erdos708Exact2n.primeDeficitPhi L A_i I_fresh ≤
                                                                (etaDen - 2) * (L / g)) →
                                        ∃ B,
                                          B.Nodup ∧
                                            (∀ (b : Nat), b ∈ B → b ∈ List.range' x L) ∧
                                              B.length ≤ 2 * A.length ∧
                                                Erdos708Exact2n.listProd A ∣ Erdos708Exact2n.listProd B := by
  sorry

theorem Erdos708Exact2n.erdos708_2n_of_fourth_root_rough :
    ∀ (L x : Nat),
      x ≥ 1 →
        ∀ (A : List Nat),
          A.Nodup →
            (∀ (a : Nat), a ∈ A → 2 ≤ a ∧ a ≤ L) →
              (∀ (a : Nat),
                  a ∈ A → Erdos708Exact2n.bigOmega a ≥ 3 → ∀ (p : Nat), Erdos708Exact2n.IsPrime p → p ∣ a → L ≤ p ^ 4) →
                ∃ B,
                  B.Nodup ∧
                    (∀ (b : Nat), b ∈ B → b ∈ List.range' x L) ∧
                      B.length ≤ 2 * A.length ∧ Erdos708Exact2n.listProd A ∣ Erdos708Exact2n.listProd B := by
  sorry

theorem Erdos708Exact2n.erdos708_2n_of_alpha_016_rough :
    ∃ L0,
      ∀ (L x : Nat) (A : List Nat),
        L ≥ L0 →
          x ≥ 1 →
            A.Nodup →
              (∀ (a : Nat), a ∈ A → 2 ≤ a ∧ a ≤ L) →
                (∀ (a : Nat),
                    a ∈ A →
                      Erdos708Exact2n.bigOmega a ≥ 3 → ∀ (p : Nat), Erdos708Exact2n.IsPrime p → p ∣ a → L ^ 16 ≤ p ^ 100) →
                  ∃ B,
                    B.Nodup ∧
                      (∀ (b : Nat), b ∈ B → b ∈ List.range' x L) ∧
                        B.length ≤ 2 * A.length ∧ Erdos708Exact2n.listProd A ∣ Erdos708Exact2n.listProd B := by
  sorry

theorem Erdos708Exact2n.erdos708_2n_of_sixth_root_rough :
    ∃ L0,
      ∀ (L x : Nat) (A : List Nat),
        L ≥ L0 →
          x ≥ 1 →
            A.Nodup →
              (∀ (a : Nat), a ∈ A → 2 ≤ a ∧ a ≤ L) →
                (∀ (a : Nat),
                    a ∈ A → Erdos708Exact2n.bigOmega a ≥ 3 → ∀ (p : Nat), Erdos708Exact2n.IsPrime p → p ∣ a → L ≤ p ^ 6) →
                  ∃ B,
                    B.Nodup ∧
                      (∀ (b : Nat), b ∈ B → b ∈ List.range' x L) ∧
                        B.length ≤ 2 * A.length ∧ Erdos708Exact2n.listProd A ∣ Erdos708Exact2n.listProd B := by
  sorry

theorem Erdos708Exact2n.erdos708_2n_of_cube_root_smooth_omega3 :
    ∀ (L x : Nat),
      x ≥ 1 →
        ∀ (A : List Nat),
          A.Nodup →
            (∀ (a : Nat), a ∈ A → 2 ≤ a ∧ a ≤ L) →
              (∀ (a : Nat), a ∈ A → Erdos708Exact2n.bigOmega a ≤ 3) →
                (∀ (a : Nat),
                    a ∈ A → Erdos708Exact2n.bigOmega a = 3 → ∀ (p : Nat), Erdos708Exact2n.IsPrime p → p ∣ a → p ^ 3 ≤ L) →
                  ∃ B,
                    B.Nodup ∧
                      (∀ (b : Nat), b ∈ B → b ∈ List.range' x L) ∧
                        B.length ≤ 2 * A.length ∧ Erdos708Exact2n.listProd A ∣ Erdos708Exact2n.listProd B := by
  sorry

theorem Erdos708Exact2n.erdos708_2n_omega3_4_n32 :
    ∃ L0,
      ∀ (L x : Nat) (A : List Nat),
        L ≥ L0 →
          x ≥ 1 →
            A.Nodup →
              (∀ (a : Nat), a ∈ A → 2 ≤ a ∧ a ≤ L ∧ Erdos708Exact2n.bigOmega a ≤ 3) →
                16 * A.length ^ 3 ≤ L ^ 2 →
                  ∃ B,
                    B.Nodup ∧
                      (∀ (b : Nat), b ∈ B → x ≤ b ∧ b < x + L) ∧
                        B.length ≤ 2 * A.length ∧ Erdos708Exact2n.listProd A ∣ Erdos708Exact2n.listProd B := by
  sorry

theorem Erdos708Exact2n.erdos708_2n_sqf_omega3_4_n13_9 :
    ∃ L0,
      ∀ (L x : Nat) (A : List Nat),
        L ≥ L0 →
          x ≥ 1 →
            A.Nodup →
              (∀ (a : Nat),
                  a ∈ A →
                    2 ≤ a ∧ a ≤ L ∧ Erdos708Exact2n.bigOmega a ≤ 3 ∧ ∀ (p : Nat), Erdos708Exact2n.IsPrime p → ¬p * p ∣ a) →
                4 ^ 9 * A.length ^ 13 ≤ L ^ 9 →
                  ∃ B,
                    B.Nodup ∧
                      (∀ (b : Nat), b ∈ B → x ≤ b ∧ b < x + L) ∧
                        B.length ≤ 2 * A.length ∧ Erdos708Exact2n.listProd A ∣ Erdos708Exact2n.listProd B := by
  sorry

theorem Erdos708Exact2n.erdos708_exact_d_descent :
    ∀ (L x d : Nat),
      x ≥ 1 →
        d ≥ 1 →
          ∀ (A : List Nat),
            A.Nodup →
              (∀ (a : Nat), a ∈ A → 1 ≤ a ∧ a ≤ L) →
                (∀ (m y : Nat) (A' : List Nat),
                    m ≤ L / d →
                      y ≥ 1 →
                        A'.Nodup →
                          (∀ (a : Nat), a ∈ A' → 1 ≤ a ∧ a ≤ m) →
                            ∃ B',
                              B'.Nodup ∧
                                (∀ (b : Nat), b ∈ B' → b ∈ List.range' y m) ∧
                                  B'.length ≤ 2 * A'.length ∧ Erdos708Exact2n.listProd A' ∣ Erdos708Exact2n.listProd B') →
                  have A_d := List.filter (fun a => decide (d ∣ a)) A;
                  ∃ B,
                    B.Nodup ∧
                      (∀ (b : Nat), b ∈ B → b ∈ List.range' x L) ∧
                        B.length ≤ 2 * A_d.length + (L - L / d) + Erdos708Exact2n.piStar L ∧
                          Erdos708Exact2n.listProd A ∣ Erdos708Exact2n.listProd B := by
  sorry

theorem Erdos708Exact2n.erdos708_2n_of_odd_set :
    ∀ (L x : Nat),
      x ≥ 1 →
        ∀ (A : List Nat),
          A.Nodup →
            (∀ (a : Nat), a ∈ A → 1 ≤ a ∧ a ≤ L) →
              (∀ (a : Nat), a ∈ A → a % 2 = 1) →
                L + 1 + 2 * Erdos708Exact2n.piStarOdd L ≤ 4 * A.length →
                  ∃ B,
                    B.Nodup ∧
                      (∀ (b : Nat), b ∈ B → b ∈ List.range' x L) ∧
                        B.length ≤ 2 * A.length ∧ Erdos708Exact2n.listProd A ∣ Erdos708Exact2n.listProd B := by
  sorry

theorem Erdos708Exact2n.erdos708_semiprime_2forest_bound :
    ∀ (L x : Nat),
      x ≥ 1 →
        ∀ (A : List Nat),
          A.Nodup →
            (∀ (a : Nat), a ∈ A → 1 ≤ a ∧ a ≤ L) →
              (∀ (a : Nat), a ∈ A → Erdos708Exact2n.bigOmega a = 2) →
                ∃ B,
                  B.Nodup ∧
                    (∀ (b : Nat), b ∈ B → b ∈ List.range' x L) ∧
                      Erdos708Exact2n.listProd A ∣ Erdos708Exact2n.listProd B ∧
                        B.length ≤ 2 * A.length ∧
                          4 * (6 * A.length + 30) ≤
                            (2 * (2 * A.length - B.length) + 11) * (2 * (2 * A.length - B.length) + 11) := by
  sorry

theorem Erdos708Exact2n.erdos708_2n_of_4_n2_le_L :
    ∀ (L x : Nat),
      x ≥ 1 →
        ∀ (A : List Nat),
          A.Nodup →
            (∀ (a : Nat), a ∈ A → 1 ≤ a ∧ a ≤ L) →
              4 * A.length * A.length ≤ L →
                ∃ B,
                  B.Nodup ∧
                    (∀ (b : Nat), b ∈ B → b ∈ List.range' x L) ∧
                      B.length ≤ 2 * A.length ∧ Erdos708Exact2n.listProd A ∣ Erdos708Exact2n.listProd B := by
  sorry

theorem Erdos708Exact2n.erdos708_g7_ge_9 :
    ∃ A L x,
      A.Nodup ∧
        A.length = 7 ∧
          (∀ (a : Nat), a ∈ A → 2 ≤ a ∧ a ≤ L) ∧
            L ∈ A ∧
              x ≥ 1 ∧
                ∀ (B : List Nat),
                  B.Nodup →
                    (∀ (b : Nat), b ∈ B → b ∈ List.range' x L) →
                      Erdos708Exact2n.listProd A ∣ Erdos708Exact2n.listProd B → 9 ≤ B.length := by
  sorry

theorem Erdos708Exact2n.erdos708_g9_ge_12 :
    ∃ A L x,
      A.Nodup ∧
        A.length = 9 ∧
          (∀ (a : Nat), a ∈ A → 2 ≤ a ∧ a ≤ L) ∧
            L ∈ A ∧
              x ≥ 1 ∧
                ∀ (B : List Nat),
                  B.Nodup →
                    (∀ (b : Nat), b ∈ B → b ∈ List.range' x L) →
                      Erdos708Exact2n.listProd A ∣ Erdos708Exact2n.listProd B → 12 ≤ B.length := by
  sorry

theorem Erdos708Exact2n.erdos708_g11_ge_15 :
    ∃ A L x,
      A.Nodup ∧
        A.length = 11 ∧
          (∀ (a : Nat), a ∈ A → 2 ≤ a ∧ a ≤ L) ∧
            L ∈ A ∧
              x ≥ 1 ∧
                ∀ (B : List Nat),
                  B.Nodup →
                    (∀ (b : Nat), b ∈ B → b ∈ List.range' x L) →
                      Erdos708Exact2n.listProd A ∣ Erdos708Exact2n.listProd B → 15 ≤ B.length := by
  sorry

theorem Erdos708Exact2n.erdos708_g13_ge_18 :
    ∃ A L x,
      A.Nodup ∧
        A.length = 13 ∧
          (∀ (a : Nat), a ∈ A → 2 ≤ a ∧ a ≤ L) ∧
            L ∈ A ∧
              x ≥ 1 ∧
                ∀ (B : List Nat),
                  B.Nodup →
                    (∀ (b : Nat), b ∈ B → b ∈ List.range' x L) →
                      Erdos708Exact2n.listProd A ∣ Erdos708Exact2n.listProd B → 18 ≤ B.length := by
  sorry

end