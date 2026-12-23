module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt d11d871cd835; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Rows.orbit
--   Rows.recursive
--   Rows.Mask
--   Rows.BW
--   Rows.wt
--   Rows.turn
--   Rows.Subsets
--   Rows.direct
--   Rows.Necklaces
--   Rows.Codec
--   Rows.Cyc
--   Rows.decodeRow
--   Rows.transfer
--   Rows.stepCodec
--   Rows.period
--   Rows.T
--   Rows.LocalData
--   Rows.Table
--   Rows.W
--   Rows.rebuild
--   Rows.res
--   Rows.prep
--   Rows.initRows
--   Rows.Frame
--   Rows.Flat
--   Rows.weave
--   Rows.distinctRows
--   Rows.sameRows
--   Rows.charge
--   Rows.Bridge
--   Wheel.Seq
--   Wheel.level
--   Wheel.jet
--   Rows.budget

theorem Rows.main_bijection :
    ∀ (n k r : ℕ) [inst : NeZero n],
      Function.Bijective fun a => ⟨Rows.orbit ((Rows.recursive n).send (Rows.Mask ↑a)), ⋯⟩ := by
  sorry

theorem Rows.iff_unique_preimage :
    ∀ {n : ℕ} [inst : NeZero n] (x : Rows.BW n) (k r : ℕ),
      Rows.wt x = k ∧ r ≡ k.choose 2 [MOD n / Function.minimalPeriod (Rows.turn 1) x] ↔
        ∃! a, ∃ t, Rows.turn t ((Rows.recursive n).send (Rows.Mask ↑a)) = x := by
  sorry

theorem Rows.inverse_forward :
    ∀ {n : ℕ} [inst : NeZero n] {k r : ℕ} (a : Rows.Subsets n k r),
      (Rows.direct n k r).symm ((Rows.direct n k r) a) = a := by
  sorry

theorem Rows.forward_inverse :
    ∀ {n : ℕ} [inst : NeZero n] {k r : ℕ} (b : Rows.Necklaces n k r),
      (Rows.direct n k r) ((Rows.direct n k r).symm b) = b := by
  sorry

theorem Rows.decode_cyclic :
    ∀ {n : ℕ} [inst : NeZero n] (c : Rows.Codec n) {x y : Rows.BW n} (q : ZMod n),
      Rows.Cyc x y → Rows.decodeRow c x q = Rows.decodeRow c y q := by
  sorry

theorem Rows.recursive_step :
    ∀ (n : ℕ) [inst : NeZero n] (h : n ≠ 1),
      have x := ⋯;
      have x_1 := ⋯;
      Rows.recursive n = Rows.transfer ⋯ (Rows.stepCodec n.minFac (Rows.recursive (n / n.minFac))) := by
  sorry

theorem Rows.peel_step :
    ∀ {p : ℕ} [inst : Fact (Nat.Prime p)] {m : ℕ} [inst_1 : NeZero m] (c : Rows.Codec m)
      (r : ZMod (p * m)) (y : Rows.BW (p * m)),
      ↑(Rows.period y) * (r - ↑(Rows.T (Rows.wt y))) = 0 → ∃ C v, Rows.LocalData c r y C v := by
  sorry

theorem Rows.inverse_step :
    ∀ {p : ℕ} [inst : Fact (Nat.Prime p)] {m : ℕ} [inst_1 : NeZero m] {c : Rows.Codec m}
      {r : ZMod (p * m)} {y : Rows.BW (p * m)} {C : Rows.Table p m} {v : Rows.W p m},
      Rows.LocalData c r y C v → Rows.decodeRow (Rows.stepCodec p c) y (r - ↑(Rows.T (Rows.wt y))) = Rows.rebuild c r C v := by
  sorry

theorem Rows.local_unique :
    ∀ {p : ℕ} [inst : Fact (Nat.Prime p)] {m : ℕ} [inst_1 : NeZero m] {c : Rows.Codec m}
      {r : ZMod (p * m)} {y : Rows.BW (p * m)} {C C' : Rows.Table p m} {v v' : Rows.W p m},
      Rows.LocalData c r y C v → Rows.LocalData c r y C' v' → C = C' ∧ Rows.Cyc v v' := by
  sorry

theorem Rows.prep_read :
    ∀ {p : ℕ} [inst : Fact (Nat.Prime p)] {m : ℕ} [inst_1 : NeZero m] {x y : Rows.BW (p * m)},
      Rows.res x = Rows.res y → Rows.Cyc (Rows.prep (Rows.initRows x)) (Rows.prep (Rows.initRows y)) → x = y := by
  sorry

theorem Rows.distinct_read :
    ∀ {p : ℕ} [inst : Fact (Nat.Prime p)] {m : ℕ} [inst_1 : NeZero m] {w w' : Rows.BW (p * m)}
      {C X X' : Rows.Table p m} {c : Rows.Codec m},
      Rows.Frame c w C X →
        Rows.Frame c w' C X' →
          ¬Rows.Flat C →
            Rows.res w = Rows.res w' →
              Rows.Cyc (Rows.weave (Rows.distinctRows C X)) (Rows.weave (Rows.distinctRows C X')) → w = w' := by
  sorry

theorem Rows.same_read :
    ∀ {p : ℕ} [inst : Fact (Nat.Prime p)] {m : ℕ} [inst_1 : NeZero m] {c : Rows.Codec m}
      {w w' : Rows.BW (p * m)} {C X X' : Rows.Table p m},
      Rows.Frame c w C X →
        Rows.Frame c w' C X' →
          Rows.Flat C →
            Rows.res w = Rows.res w' →
              Rows.Cyc (Rows.weave (Rows.sameRows w C X)) (Rows.weave (Rows.sameRows w' C X')) → w = w' := by
  sorry

theorem Rows.same_ann :
    ∀ {p : ℕ} [inst : Fact (Nat.Prime p)] {m : ℕ} [inst_1 : NeZero m] {c : Rows.Codec m}
      {w : Rows.BW (p * m)} {C X : Rows.Table p m},
      Rows.Frame c w C X →
        Rows.Flat C →
          ∀ (s : ZMod (p * m)),
            Rows.turn s (Rows.weave (Rows.sameRows w C X)) = Rows.weave (Rows.sameRows w C X) → s * Rows.charge w = 0 := by
  sorry

theorem Rows.bridge_read :
    ∀ {p : ℕ} [inst : Fact (Nat.Prime p)] {d m : ℕ} [inst_1 : NeZero d] [NeZero m]
      {f : ZMod d →+ ZMod m},
      Function.Injective ⇑f →
        ∀ {σ : ZMod (p * m)} {v w z z' : Rows.W p d},
          Rows.Bridge f σ v z → Rows.Bridge f σ w z' → Rows.Cyc z z' → Rows.Cyc v w := by
  sorry

theorem Wheel.uniqueRotation :
    ∀ {p : ℕ} [inst : Fact (Nat.Prime p)] (w : Wheel.Seq p),
      (∀ (i : ℕ), w (i + p) = w i) →
        (∃ t, w t ≠ w 0) →
          ∃ j,
            j + 1 < p ∧
              (∀ (t : ℕ), Wheel.level w (j + 1) t = Wheel.jet w (j + 1)) ∧
                Wheel.jet w (j + 1) ≠ 0 ∧ ∃! t, Wheel.jet (fun i => w (t.val + i)) j = 0 := by
  sorry

theorem Rows.budget_bound :
    ∀ (f B : ℕ → ℕ),
      Monotone B → (∀ (n : ℕ), 0 < n → f n ≤ n ^ 2 * B n) → ∀ (n : ℕ), 0 < n → Rows.budget f n ≤ 2 * n ^ 2 * B n := by
  sorry

end