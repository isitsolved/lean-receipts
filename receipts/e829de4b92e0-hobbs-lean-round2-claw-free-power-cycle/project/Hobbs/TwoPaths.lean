
import Hobbs.FirstGap
import Hobbs.Joined

/-! Two internally disjoint paths and their simple cycle. -/
open SimpleGraph
namespace Hobbs.Chain
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ} {n m : ℕ}

def start (A : Chain G n) := A.v 0
def finish (A : Chain G n) := A.v (Fin.last n)

theorem rev_start (A : Chain G n) : A.rev.start = A.finish := by
  simp [rev, start, finish]

theorem rev_finish (A : Chain G n) : A.rev.finish = A.start := by
  simp [rev, start, finish]

def init (A : Chain G (n+1)) : Chain G n where
  v j := A.v j.castSucc
  inj := A.inj.comp (Fin.castSucc_injective _)
  adj i := A.adj i.castSucc

def tail (A : Chain G (n+1)) : Chain G n where
  v j := A.v j.succ
  inj := A.inj.comp (Fin.succ_injective _)
  adj i := A.adj i.succ

theorem cost_init (A : Chain G (n+1)) (w : V → V → ℕ) :
    A.cost w = A.init.cost w + w A.init.finish A.finish := by
  unfold cost
  rw [Fin.sum_univ_castSucc]
  rfl

theorem cost_tail (A : Chain G (n+1)) (w : V → V → ℕ) :
    A.cost w = w A.start A.tail.start + A.tail.cost w := by
  unfold cost
  rw [Fin.sum_univ_succ]
  rfl

def Outside (A : Chain G n) (B : Chain G m) : Prop :=
  ∀ (s : Fin (n+1)) (t : Fin (m+1)), 0 < s.val → s.val < n → A.v s ≠ B.v t

theorem two_paths (hw : Weights w) (A : Chain G n) (B : Chain G m)
    (ha : 2 ≤ n) (hb : 1 ≤ m) (x : A.start = B.start) (y : A.finish = B.finish)
    (dis : A.Outside B) :
    ∃ Z : Ring G (n+m), Z.mass w = A.cost w + B.cost w := by
  cases n with
  | zero => omega
  | succ n =>
    cases m with
    | zero => omega
    | succ m =>
      have sep : ∀ i j, A.init.v i ≠ B.tail.rev.v j := by
        intro i j eq
        change A.v i.castSucc = B.v j.rev.succ at eq
        by_cases h : i.val = 0
        · have e : i.castSucc = 0 := Fin.ext h
          rw [e] at eq
          have b : (0 : Fin (m+1+1)) = j.rev.succ := B.inj (x.symm.trans eq)
          have := congrArg Fin.val b
          simp at this
        · exact dis _ _ (by simp [Nat.pos_of_ne_zero h]) (by rw [Fin.val_castSucc]; omega) eq
      have e : G.Adj A.init.finish B.tail.rev.start := by
        rw [rev_start, show B.tail.finish = B.finish from rfl, ← y]
        exact A.adj (Fin.last n)
      have f : G.Adj B.tail.rev.finish A.init.start := by
        rw [rev_finish, show A.init.start = A.start from rfl, x]
        exact (B.adj 0).symm
      obtain ⟨Z, eq⟩ := A.init.joined B.tail.rev w (by omega) sep e f
      change Z.mass w = A.init.cost w + B.tail.rev.cost w +
        w A.init.finish B.tail.rev.start + w B.tail.rev.finish A.init.start at eq
      rw [cost_rev _ hw, rev_start, rev_finish, show B.tail.finish = B.finish from rfl,
        show A.init.start = A.start from rfl, ← y, x, hw.symm B.tail.start B.start] at eq
      refine ⟨Z, ?_⟩
      rw [cost_init A, cost_tail B]
      omega

/-- Either a ring is outside the short range, or it is one of the marked cases.
In the weight-ten case both component paths consist entirely of weight-two edges. -/
theorem pair_test (hw : Weights w) (ha : Avoids G w) (A : Chain G n) (B : Chain G m)
    (hn : 2 ≤ n) (hm : 1 ≤ m) (x : A.start = B.start) (y : A.finish = B.finish)
    (dis : A.Outside B) :
    A.cost w + B.cost w = 9 ∨
    (A.cost w + B.cost w = 10 ∧ A.cost w = 2*n ∧ B.cost w = 2*m) ∨
    17 ≤ A.cost w + B.cost w := by
  obtain ⟨Z, mass⟩ := two_paths hw A B hn hm x y dis
  by_cases h : Z.mass w ≤ 16
  · have := short_cases hw ha Z h
    have := A.cost_le hw
    have := B.cost_le hw
    omega
  · omega

end Hobbs.Chain

