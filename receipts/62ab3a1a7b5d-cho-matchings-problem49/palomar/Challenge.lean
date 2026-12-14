module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 62ab3a1a7b5d; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Cho.W
--   Cho.inBox
--   Cho.tau
--   Cho.complement
--   Cho.Match
--   Cho.score
--   Cho.S
--   Cho.R
--   Cho.deg
--   Cho.shape
--   Cho.H
--   Cho.encode
--   Cho.decode
--   Cho.scoreFrom
--   Cho.code
--   Cho.val
--   Cho.Dot
--   Cho.price
--   Cho.pull
--   Cho.lowCell
--   Cho.base
--   Cho.sides
--   Cho.targetW
--   Cho.bridge
--   Cho.sourceW
--   Cho.Good
--   Cho.mirror
--   Cho.plus
--   Cho.parts
--   Cho.dual
--   Cho.cap
--   Cho.sites
--   Cho.total
--   Cho.single
--   Cho.Aexp
--   Cho.Cexp
--   Cho.downs
--   Cho.Site
--   Cho.Colored
--   Cho.colorSwap

theorem Cho.problem49 :
    ∀ (n k : Nat) (x : Cho.W),
      Cho.inBox k ((n - k) / 2) x →
        Cho.tau n k x = Cho.tau n k x.sw ∧ Cho.tau n k x = Cho.tau n k (Cho.complement k ((n - k) / 2) x) := by
  sorry

theorem Cho.symmetry :
    ∀ {n k : Nat} (x : Cho.Match n k), Cho.score (Cho.S x) = (Cho.score x).sw := by
  sorry

theorem Cho.reciprocal :
    ∀ {n k : Nat} (x : Cho.Match n k),
      (Cho.score x).a + (Cho.score (Cho.R x)).a = (n - k) / 2 ∧
        (Cho.score x).c + (Cho.score (Cho.R x)).c = (n - k) / 2 ∧
          (Cho.score x).w + (Cho.score (Cho.R x)).w = Cho.deg k ((n - k) / 2) ∧ Cho.shape (Cho.R x).val = Cho.shape x.val := by
  sorry

theorem Cho.commuting :
    ∀ {n k : Nat} (x : Cho.Match n k), Cho.S (Cho.R x) = Cho.R (Cho.S x) := by
  sorry

theorem Cho.encode_decode :
    ∀ {n k : Nat} (x : Cho.H n k), Cho.encode (Cho.decode x) = x := by
  sorry

theorem Cho.decode_encode :
    ∀ {n k : Nat} (y : Cho.Match n k), Cho.decode (Cho.encode y) = y := by
  sorry

theorem Cho.direct :
    ∀ {n k : Nat} (p : Cho.H n k) (s : Nat),
      Cho.scoreFrom (Cho.code p) s = (Cho.val p).raise (2 * s * (Cho.val p).c) := by
  sorry

theorem Cho.point_weight :
    ∀ {n h : Nat} (x : Cho.Dot n h), Cho.price (Cho.pull x) = Cho.lowCell Cho.base x := by
  sorry

theorem Cho.bridge_law :
    ∀ {n h : Nat} (x : Cho.sides n h), Cho.targetW ((Cho.bridge n h).f x) = Cho.sourceW x := by
  sorry

theorem Cho.mirror_law :
    ∀ (n k : Nat), Cho.Good (Cho.mirror n k) := by
  sorry

theorem Cho.multivariate :
    ∀ {n k : Nat} (p : Cho.H n k) (s : Nat),
      List.zipWith Cho.plus (Cho.parts p s) (Cho.parts (Cho.dual p) s) = List.map Cho.cap (Cho.sites p s) := by
  sorry

theorem Cho.parts_total :
    ∀ {n k : Nat} (p : Cho.H n k) (s : Nat),
      Cho.total (Cho.parts p s) = (Cho.val p).raise (2 * s * (Cho.val p).c) := by
  sorry

theorem Cho.fixed_criterion :
    ∀ {n k : Nat} (p : Cho.H n k),
      (∀ (w : Nat), Cho.single (Cho.sites p 0) Cho.Aexp w = Cho.single (Cho.sites p 0) Cho.Cexp w) ↔
        Cho.downs p ≤ 1 ∧ ∀ (x : Cho.Site), x ∈ Cho.sites p 0 → x.fst = 2 * x.snd := by
  sorry

theorem Cho.colors :
    ∀ {n k : Nat} {α β : Type} (x : Cho.Colored α β n k),
      Cho.colorSwap (Cho.colorSwap x) = x ∧
        (Cho.score (Cho.colorSwap x).obj).w = (Cho.score x.obj).w ∧
          (Cho.colorSwap x).ls = x.rs ∧ (Cho.colorSwap x).rs = x.ls := by
  sorry

end