module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt f950a6c0a3df; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   LF.Law
--   LF.W
--   LF.good
--   LF.CommAt
--   LF.Cfg
--   LF.Tail
--   LF.pos
--   LF.Laws
--   LF.Params
--   LF.small
--   LF.Step
--   LF.gate
--   LF.pt
--   LF.it
--   LF.permutations
--   LF.legal
--   LF.inversions
--   LF.inv
--   LF.S
--   LF.jointAt
--   LF.piScore
--   LF.Four
--   LF.fiber4
--   LF.Six
--   LF.fiber
--   LF.forward
--   LF.backward
--   LF.histories
--   LF.record
--   LF.ht
--   LF.alphabet

theorem LF.comm :
    ∀ (L : LF.Law) (s : LF.W), LF.good s → LF.CommAt L s := by
  sorry

theorem LF.identities :
    ∀ {L : LF.Law} {p : LF.Cfg} (r : LF.Tail L p) {s : LF.W}, LF.good s → LF.pos s → p.d = 0 → LF.Laws r s := by
  sorry

theorem LF.pt_step :
    ∀ (v : LF.Params) {s : LF.W} {m n : Nat},
      LF.good s →
        LF.small n s →
          LF.small m (n :: s) → 0 < m → LF.Step v.x v.z (LF.gate v.c n v.t) m n (LF.pt v (n :: s)) (LF.pt v (m :: n :: s)) := by
  sorry

theorem LF.it_step :
    ∀ (v : LF.Params) {m n : Nat} {s : LF.W},
      m < n → LF.good (n :: s) → LF.Step v.x v.z (LF.gate v.c n v.t) m n (LF.it v n s) (LF.it v m (n :: s)) := by
  sorry

theorem LF.joint :
    ∀ (v : LF.Params) {m : Nat} {s : LF.W}, LF.good (m :: s) → 0 < m → LF.pt v (m :: s) = LF.it v m s := by
  sorry

theorem LF.perms_ok :
    ∀ (n : Nat),
      (LF.permutations n).Nodup ∧ ∀ (w : LF.W), w ∈ LF.permutations n ↔ List.Perm w (List.range' 1 n) ∧ LF.legal 0 w := by
  sorry

theorem LF.inv_ok :
    ∀ (n : Nat), (LF.inversions n).Nodup ∧ ∀ (w : List Nat), w ∈ LF.inversions n ↔ LF.inv (List.range n) w := by
  sorry

theorem LF.mex_spec :
    ∀ (n c : Nat) (w : LF.W), c ≤ (LF.S n w).u ↔ c ≤ n ∧ ∀ (j : Nat), j < c → j ∈ w := by
  sorry

theorem LF.distribution :
    ∀ (n : Nat), LF.jointAt (LF.permutations n) (LF.inversions n) (LF.piScore n) (LF.S n) := by
  sorry

theorem LF.conjecture42 :
    ∀ (n : Nat) (a : LF.Four),
      (LF.fiber4 (LF.permutations n) (LF.piScore n) a).length = (LF.fiber4 (LF.inversions n) (LF.S n) a).length := by
  sorry

theorem LF.six_statistics :
    ∀ (n : Nat) (a : LF.Six),
      (LF.fiber (LF.permutations n) (LF.piScore n) a).length = (LF.fiber (LF.inversions n) (LF.S n) a).length := by
  sorry

theorem LF.forward_inverse :
    ∀ (n : Nat) (w : LF.W),
      w ∈ LF.permutations n →
        LF.forward n w ∈ LF.inversions n ∧ LF.S n (LF.forward n w) = LF.piScore n w ∧ LF.backward n (LF.forward n w) = w := by
  sorry

theorem LF.backward_inverse :
    ∀ (n : Nat) (w : LF.W),
      w ∈ LF.inversions n →
        LF.backward n w ∈ LF.permutations n ∧ LF.piScore n (LF.backward n w) = LF.S n w ∧ LF.forward n (LF.backward n w) = w := by
  sorry

theorem LF.history_ok :
    ∀ {m : Nat} {s : LF.W},
      LF.good (m :: s) →
        (LF.histories (m :: s)).Nodup ∧
          ∀ (w : LF.W),
            w ∈ LF.histories (m :: s) →
              have a := LF.record (m :: s) w;
              0 < a.a.k ∧ a.a.k ≤ (m :: s).length ∧ m ≤ a.u := by
  sorry

theorem LF.ht_step :
    ∀ (v : LF.Params) {s : LF.W} {n : Nat},
      LF.good (n :: s) →
        0 < n → ∀ (m : Nat), LF.Step v.x v.z (LF.gate v.c n v.t) m n (LF.ht v (n :: s)) (LF.ht v (m :: n :: s)) := by
  sorry

theorem LF.callan_histories :
    ∀ (d : Nat) (a : LF.Six),
      have l := LF.alphabet (d + 1);
      (LF.fiber (LF.histories l) (LF.record l) a).length =
        (LF.fiber (LF.permutations (d + 1)) (LF.piScore (d + 1)) a).length := by
  sorry

end