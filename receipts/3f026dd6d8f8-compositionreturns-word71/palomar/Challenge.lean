module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 3f026dd6d8f8; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   FL.Word
--   FL.Seq
--   FL.Positive
--   FL.Under
--   FL.sums
--   FL.walkFlip
--   FL.start
--   FL.heights
--   FL.val
--   FL.floors
--   FL.widths
--   FL.other
--   FL.returns
--   FL.Boundary
--   FL.Bounded
--   FL.transform
--   FL.Restriction
--   FL.joint
--   FL.full
--   FL.blockReturn
--   FL.sample
--   FL.Strict
--   FL.ordinary
--   FL.Palette
--   FL.Weak
--   FL.Path
--   FL.outside
--   FL.coords
--   FL.roof
--   FL.Fits
--   FL.rebuild
--   FL.Rise
--   FL.reflect
--   FL.zeros
--   FL.hits
--   FL.chain
--   FL.run
--   FL.flip
--   FL.ret
--   FL.Below

theorem FL.word71 :
    ∀ {B P : FL.Word} {l : FL.Seq},
      FL.Positive l →
        FL.Under B P →
          have C := FL.sums l;
          have T := FL.walkFlip C B;
          (∀ (k : Nat),
              k ≤ FL.start C (FL.heights P) ↔
                k ≤ List.length C ∧ ∀ (i : Nat), i < k → FL.val C i ∈ FL.floors (FL.heights P)) ∧
            FL.Under B (T P) ∧
              T (T P) = P ∧
                FL.widths (FL.heights (T P)) = FL.widths (FL.heights P) ∧
                  FL.other C (FL.heights (T P)) = FL.other C (FL.heights P) ∧
                    FL.start C (FL.heights (T P)) = FL.returns C (FL.heights B) (FL.heights P) ∧
                      FL.returns C (FL.heights B) (FL.heights (T P)) = FL.start C (FL.heights P) := by
  sorry

theorem FL.problem71 :
    ∀ {b s c : FL.Seq},
      FL.Positive c →
        FL.Boundary b →
          FL.Bounded b s →
            have C := FL.sums c;
            have T := FL.transform C b;
            (∀ (k : Nat), k ≤ FL.start C s ↔ k ≤ List.length C ∧ ∀ (i : Nat), i < k → FL.val C i ∈ FL.floors s) ∧
              FL.Bounded b (T s) ∧
                FL.widths (T s) = FL.widths s ∧
                  FL.other C (T s) = FL.other C s ∧
                    T (T s) = s ∧ FL.start C (T s) = FL.returns C b s ∧ FL.returns C b (T s) = FL.start C s := by
  sorry

theorem FL.classes :
    ∀ {c b : FL.Seq},
      FL.Positive c →
        FL.Boundary b →
          ∀ (F : FL.Restriction) (i j : Nat), (FL.joint (FL.sums c) b F i j).length = (FL.joint (FL.sums c) b F j i).length := by
  sorry

theorem FL.full_paths :
    ∀ {H : Nat} {b s : FL.Seq},
      FL.Boundary b →
        FL.Bounded b s →
          (∀ (a : Nat), a ∈ b → a ≤ H) →
            FL.returns (FL.full H) b s = FL.blockReturn (FL.sample b (FL.widths s)) (FL.floors s) := by
  sorry

theorem FL.ordinary_return :
    ∀ {b s : FL.Seq} {H : Nat},
      FL.Boundary b →
        FL.Bounded b s →
          (∀ (a : Nat), a ∈ b → a ≤ H) →
            FL.Strict (FL.sample b (FL.widths s)) →
              FL.returns (FL.sums (List.replicate H 1)) b s = FL.ordinary (FL.sample b (FL.widths s)) (FL.floors s) := by
  sorry

theorem FL.maximum :
    ∀ {c g p : FL.Seq},
      FL.Palette c →
        FL.Weak g →
          FL.Path g p →
            (∃ q, FL.Path g q ∧ FL.outside c q = FL.outside c p ∧ FL.coords c q = FL.roof c g p) ∧
              ∀ (q : FL.Seq), FL.Path g q → FL.outside c q = FL.outside c p → FL.Fits 0 (FL.roof c g p) (FL.coords c q) := by
  sorry

theorem FL.realize :
    ∀ {c g p y : FL.Seq},
      FL.Palette c →
        FL.Weak g →
          FL.Path g p →
            FL.Fits 0 (FL.roof c g p) y →
              FL.Path g (FL.rebuild c p y) ∧
                FL.outside c (FL.rebuild c p y) = FL.outside c p ∧
                  FL.coords c (FL.rebuild c p y) = y ∧ FL.roof c g (FL.rebuild c p y) = FL.roof c g p := by
  sorry

theorem FL.reflect_ok :
    ∀ {u x : FL.Seq},
      FL.Rise 0 u →
        FL.Fits 0 u x →
          FL.Fits 0 u (FL.reflect u x) ∧
            FL.reflect u (FL.reflect u x) = x ∧
              FL.zeros (FL.reflect u x) = FL.hits u x ∧ FL.hits u (FL.reflect u x) = FL.zeros x := by
  sorry

theorem FL.distribution :
    ∀ {c b : FL.Seq},
      FL.Palette c →
        FL.Boundary b → ∀ (F : FL.Restriction) (i j : Nat), (FL.joint c b F i j).length = (FL.joint c b F j i).length := by
  sorry

theorem FL.chain_iff :
    ∀ {H : Nat} {g p : FL.Seq},
      FL.Weak g →
        FL.Path g p →
          (∀ (a : Nat), a ∈ g → a ≤ H) →
            ∀ {i : Nat},
              i < List.length p →
                (FL.chain g p i = true ↔ FL.val (FL.coords (FL.full H) p) i = FL.val (FL.roof (FL.full H) g p) i) := by
  sorry

theorem FL.run_exact :
    ∀ {c p : FL.Seq},
      FL.Strict c → FL.Strict p → ∀ (k : Nat), k ≤ FL.run c p ↔ k ≤ List.length c ∧ ∀ (i : Nat), i < k → FL.val c i ∈ p := by
  sorry

theorem FL.symmetry :
    ∀ {b s c : FL.Seq},
      FL.Palette c →
        FL.Boundary b →
          FL.Bounded b s →
            FL.Bounded b (FL.transform c b s) ∧
              FL.widths (FL.transform c b s) = FL.widths s ∧
                FL.other c (FL.transform c b s) = FL.other c s ∧
                  FL.transform c b (FL.transform c b s) = s ∧
                    FL.start c (FL.transform c b s) = FL.returns c b s ∧ FL.returns c b (FL.transform c b s) = FL.start c s := by
  sorry

theorem FL.fiber :
    ∀ {c g p : FL.Seq},
      FL.Palette c →
        FL.Weak g →
          FL.Path g p →
            FL.Path g (FL.flip c g p) ∧
              FL.outside c (FL.flip c g p) = FL.outside c p ∧
                FL.flip c g (FL.flip c g p) = p ∧
                  FL.run c (FL.flip c g p) = FL.ret c g p ∧ FL.ret c g (FL.flip c g p) = FL.run c p := by
  sorry

theorem FL.sample_iff :
    ∀ {b p l : FL.Seq},
      FL.Weak b →
        FL.Positive l →
          List.sum l = List.length b →
            List.length p = List.length l → (FL.Below (FL.expand l p) b ↔ FL.Below p (FL.sample b l)) := by
  sorry

theorem FL.encode :
    ∀ {c x : FL.Seq}, FL.Strict c → FL.Selected c x → FL.Code c (FL.pack c x) ∧ FL.readBack c (FL.pack c x) = x := by
  sorry

theorem FL.decode :
    ∀ {c y : FL.Seq},
      FL.Strict c → FL.Code c y → FL.Selected c (FL.readBack c y) ∧ FL.pack c (FL.readBack c y) = y := by
  sorry

end