module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 928addfd3451; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos311Lower.gap
--   Erdos311Lower.scale
--   Erdos311Lower.residues
--   Erdos311Lower.modulus
--   Erdos311Lower.pivots
--   Erdos311Witnesses.rows
--   Erdos311Witnesses.error
--   Erdos311Witnesses.Row.n
--   Erdos311Residues.subsetSums
--   Erdos311Residues.locallyAdmissible
--   Erdos311Residues.commonDen
--   Erdos311Residues.representedModuloOne
--   Erdos311Residues.firstDigits
--   Erdos311Residues.onGrid
--   Erdos311Residues.harmonic

theorem Erdos311Lower.lower_200 :
    ∀ A ⊆ Finset.Icc 1 200,
      ∑ j ∈ A, (↑j)⁻¹ ≠ 1 → ↑Erdos311Lower.gap / ↑Erdos311Lower.scale ≤ |∑ j ∈ A, (↑j)⁻¹ - 1| := by
  sorry

theorem Erdos311Lower.computed :
    ((Erdos311Lower.residues Erdos311Lower.scale Erdos311Lower.modulus Erdos311Lower.pivots).all
        fun r => decide (r = 0 ∨ Erdos311Lower.gap ≤ r ∧ r + Erdos311Lower.gap ≤ Erdos311Lower.modulus)) =
      true := by
  sorry

theorem Erdos311Witnesses.table_sound :
    ∀ r ∈ Erdos311Witnesses.rows,
      ∃ A ⊆ Finset.Icc 1 r.n, 0 < Erdos311Witnesses.error r ∧ |∑ j ∈ A, (↑j)⁻¹ - 1| = Erdos311Witnesses.error r := by
  sorry

theorem Erdos311Witnesses.table_range :
    List.map Erdos311Witnesses.Row.n Erdos311Witnesses.rows = List.range' 1 200 := by
  sorry

theorem Erdos311Certificates.exact_of_gap :
    ∀ (N : ℕ) (d : ℚ),
      0 < d →
        (∃ x ∈ Erdos311Residues.subsetSums N, |x - 1| = d) →
          (∀ (u : ℕ),
              Erdos311Residues.locallyAdmissible N u →
                ↑u / ↑(Erdos311Residues.commonDen N) ≠ 1 → d ≤ |↑u / ↑(Erdos311Residues.commonDen N) - 1|) →
            IsLeast {y | ∃ x ∈ Erdos311Residues.subsetSums N, x ≠ 1 ∧ y = |x - 1|} d := by
  sorry

theorem Erdos311Residues.necessary :
    ∀ (N u : ℕ),
      ↑u / ↑(Erdos311Residues.commonDen N) ∈ Erdos311Residues.subsetSums N → Erdos311Residues.locallyAdmissible N u := by
  sorry

theorem Erdos311Residues.top_digits_necessary :
    ∀ (N u : ℕ),
      Erdos311Residues.representedModuloOne N u → Erdos311Residues.firstDigits N u := by
  sorry

theorem Erdos311Residues.central_lift :
    ∀ (N m D : ℕ),
      0 < m →
        ∀ (x : ℚ) (T F C : Finset ℕ),
          T ∪ F ∪ C ⊆ Finset.Icc 1 N →
            Disjoint T F →
              Disjoint (T ∪ F) C →
                Erdos311Residues.onGrid (m * D) (x - Erdos311Residues.harmonic T) →
                  (∀ j ∈ F, Erdos311Residues.onGrid (m * D) (↑j)⁻¹) →
                    1 / 3 / ↑m ≤ x - Erdos311Residues.harmonic T →
                      x - Erdos311Residues.harmonic T - 1 / ↑m ≤ Erdos311Residues.harmonic F →
                        (∀ j ∈ F, (↑j)⁻¹ ≤ 1 / ↑m - 1 / 3 / ↑m) →
                          (∀ (v : ℚ),
                              Erdos311Residues.onGrid D v →
                                1 / 3 ≤ v → v ≤ 1 → ∃ B ⊆ C, Erdos311Residues.harmonic B = v / ↑m) →
                            x ∈ Erdos311Residues.subsetSums N := by
  sorry

theorem Erdos311Residues.glue :
    ∀ {ι : Type u_1} {κ : Type u_2} {G : Type u_3} [inst : DecidableEq ι] [DecidableEq κ]
      [inst_2 : AddCommMonoid G] (I : Finset κ) (block take : κ → Finset ι) (w : ι → G) (target : G) (R : κ → Type u_4)
      [inst_3 : (i : κ) → AddCommMonoid (R i)] (project : (i : κ) → G →+ R i),
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (block i) (block j)) →
        (∀ i ∈ I, take i ⊆ block i) →
          (∀ i ∈ I, ∀ j ∉ block i, (project i) (w j) = 0) →
            (∀ i ∈ I, (project i) (∑ j ∈ take i, w j) = (project i) target) →
              ∀ i ∈ I, (project i) (∑ j ∈ I.biUnion take, w j) = (project i) target := by
  sorry

theorem Erdos311Residues.subset_hit :
    ∀ {ι : Type u_1} (S : Finset ι) (w : ι → ℚ) (lo hi z : ℚ),
      lo ≤ z → z - hi ≤ ∑ j ∈ S, w j → (∀ j ∈ S, w j ≤ hi - lo) → ∃ F ⊆ S, lo ≤ z - ∑ j ∈ F, w j ∧ z - ∑ j ∈ F, w j ≤ hi := by
  sorry

theorem Erdos311Digits.one_digit :
    ∀ {p : ℕ} [inst : Fact (Nat.Prime p)] (a k c : ℕ),
      ¬p ∣ c →
        (∀ (t : ℕ), 0 < t → t < p → t ∣ c) →
          ∀ (digit : ZMod p),
            digit ≠ 0 → ∃ t, 0 < t ∧ t < p ∧ ↑(c / t) = digit ∧ p ^ (a + k) * c / (p ^ a * t) = p ^ k * (c / t) := by
  sorry

theorem Erdos311Digits.lift_power :
    ∀ {p : ℕ} (k : ℕ) (residualValue nextWeight digitValue : ℤ),
      residualValue = ↑p ^ k * digitValue →
        ∀ (digitWeight : ℤ),
          nextWeight = ↑p ^ k * digitWeight → ↑p ∣ digitValue - digitWeight → ↑p ^ (k + 1) ∣ residualValue - nextWeight := by
  sorry

theorem Erdos311Digits.small_divisors_in_unit :
    ∀ (N p e c : ℕ),
      Nat.Prime p → p ≤ N → (Finset.Icc 1 N).lcm id = p ^ e * c → ∀ (t : ℕ), 0 < t → t < p → t ∣ c := by
  sorry

end