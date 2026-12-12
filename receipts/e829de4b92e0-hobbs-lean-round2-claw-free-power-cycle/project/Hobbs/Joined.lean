
import Hobbs.Arc
import Mathlib.Algebra.BigOperators.Fin

/-! Joining two disjoint directed arcs in either orientation. -/
open SimpleGraph
namespace Hobbs
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → V → ℕ} {n m : ℕ}

structure Chain (G : SimpleGraph V) (n : ℕ) where
  v : Fin (n+1) → V
  inj : Function.Injective v
  adj : ∀ i : Fin n, G.Adj (v i.castSucc) (v i.succ)

namespace Chain
variable (A : Chain G n) (B : Chain G m)

def cost (w : V → V → ℕ) : ℕ := ∑ i : Fin n, w (A.v i.castSucc) (A.v i.succ)

def rev : Chain G n where
  v i := A.v i.rev
  inj := A.inj.comp (fun _ _ h => by simpa using congrArg Fin.rev h)
  adj i := by simpa [Fin.rev_castSucc, Fin.rev_succ] using (A.adj i.rev).symm

theorem cost_rev (hw : Weights w) : A.rev.cost w = A.cost w := by
  unfold cost
  refine Fintype.sum_equiv (Fin.revPerm : Equiv.Perm (Fin n)) _ _ ?_
  intro i
  change w (A.v i.castSucc.rev) (A.v i.succ.rev) = w (A.v i.rev.castSucc) (A.v i.rev.succ)
  rw [Fin.rev_castSucc, Fin.rev_succ, hw.symm]

theorem cost_le (hw : Weights w) : A.cost w ≤ 2*n := by
  have h (i : Fin n) : w (A.v i.castSucc) (A.v i.succ) ≤ 2 := by
    rcases hw.cases (A.v i.castSucc) (A.v i.succ) with h | h <;> omega
  simpa [cost, Nat.mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

private theorem step₁ (i : Fin n) :
    nxt (Fin.castAdd (m+1) i.castSucc) = Fin.castAdd (m+1) i.succ := by
  apply Fin.ext
  rw [val_nxt]
  simp only [Fin.val_castAdd, Fin.val_castSucc, Fin.val_succ]
  rw [if_pos (by omega)]

private theorem step₂ (i : Fin m) :
    nxt (Fin.natAdd (n+1) i.castSucc) = Fin.natAdd (n+1) i.succ := by
  apply Fin.ext
  rw [val_nxt]
  simp only [Fin.val_natAdd, Fin.val_castSucc, Fin.val_succ]
  rw [if_pos (by omega), Nat.add_assoc]

private theorem cross₁ :
    nxt (Fin.castAdd (m+1) (Fin.last n)) = Fin.natAdd (n+1) (0 : Fin (m+1)) := by
  apply Fin.ext
  rw [val_nxt]
  simp only [Fin.val_castAdd, Fin.val_last, Fin.val_natAdd, Fin.val_zero, Nat.add_zero]
  rw [if_pos (by omega)]

private theorem cross₂ :
    nxt (Fin.natAdd (n+1) (Fin.last m)) = Fin.castAdd (m+1) (0 : Fin (n+1)) := by
  apply Fin.ext
  rw [val_nxt]
  simp only [Fin.val_castAdd, Fin.val_zero, Fin.val_natAdd, Fin.val_last]
  rw [if_neg (by omega)]

theorem joined (w : V → V → ℕ) (long : 1 ≤ n + m)
    (disj : ∀ i j, A.v i ≠ B.v j)
    (e : G.Adj (A.v (Fin.last n)) (B.v 0))
    (f : G.Adj (B.v (Fin.last m)) (A.v 0)) :
    ∃ Y : Ring G (n+1+(m+1)),
      Y.mass w = A.cost w + B.cost w +
        w (A.v (Fin.last n)) (B.v 0) + w (B.v (Fin.last m)) (A.v 0) := by
  let v := Fin.append A.v B.v
  have left (i : Fin (n+1)) : v (Fin.castAdd (m+1) i) = A.v i := by simp [v]
  have right (i : Fin (m+1)) : v (Fin.natAdd (n+1) i) = B.v i := by simp [v]
  have inj : Function.Injective v := by
    intro i j
    refine Fin.addCases (m := n+1) (n := m+1) ?_ ?_ i <;> intro r <;>
      refine Fin.addCases (m := n+1) (n := m+1) ?_ ?_ j <;> intro s <;>
      simp only [left, right] <;> intro h
    · exact congrArg (Fin.castAdd _) (A.inj h)
    · exact (disj r s h).elim
    · exact (disj s r h.symm).elim
    · exact congrArg (Fin.natAdd _) (B.inj h)
  have adj : ∀ i, G.Adj (v i) (v (nxt i)) := by
    intro i
    refine Fin.addCases (m := n+1) (n := m+1) ?_ ?_ i <;> intro r
    · refine Fin.lastCases ?_ ?_ r
      · rw [cross₁, left, right]
        exact e
      · intro t
        rw [step₁, left, left]
        exact A.adj t
    · refine Fin.lastCases ?_ ?_ r
      · rw [cross₂, right, left]
        exact f
      · intro t
        rw [step₂, right, right]
        exact B.adj t
  refine ⟨⟨by omega, v, inj, adj⟩, ?_⟩
  change (∑ i, w (v i) (v (nxt i))) = _
  rw [Fin.sum_univ_add, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc
    (fun i : Fin (m+1) => w (v (Fin.natAdd (n+1) i)) (v (nxt (Fin.natAdd (n+1) i))))]
  simp only [step₁, step₂, cross₁, cross₂, left, right, cost]
  omega

end Chain

namespace Ring
variable (Y : Ring G n) (i j : Fin n)

def path : Chain G (gap i j) where
  v t := Y.v (seg i j t)
  inj := Y.inj.comp (seg_inj ..)
  adj t := by
    have e : nxt t.castSucc = t.succ := by
      apply Fin.ext
      rw [val_nxt, Fin.val_castSucc, if_pos (by omega), Fin.val_succ]
    rw [← e, seg_nxt _ t.isLt]
    exact Y.adj _

@[simp] theorem path_first : (Y.path i j).v 0 = Y.v i := by
  change Y.v (seg i j 0) = _
  rw [seg_first _ rfl]

@[simp] theorem path_last : (Y.path i j).v (Fin.last _) = Y.v j := by
  change Y.v (seg i j (Fin.last _)) = _
  rw [seg_last _ rfl]

theorem path_cost (w : V → V → ℕ) : (Y.path i j).cost w = Y.arc w i j := by
  unfold Chain.cost arc
  refine Finset.sum_bij (fun t _ => seg i j t.castSucc) ?_ ?_ ?_ ?_
  · intro t _
    rw [mem_arcSet, gap_seg, Fin.val_castSucc]
    exact t.isLt
  · intro t _ u _ h
    exact Fin.castSucc_injective _ (seg_inj i j h)
  · intro x hx
    refine ⟨⟨gap i x, mem_arcSet.mp hx⟩, Finset.mem_univ _, ?_⟩
    apply gap_injective i
    rw [gap_seg]
    rfl
  · intro t _
    change w (Y.v (seg i j t.castSucc)) (Y.v (seg i j t.succ)) = _
    have e : nxt t.castSucc = t.succ := by
      apply Fin.ext
      rw [val_nxt, Fin.val_castSucc, if_pos (by omega), Fin.val_succ]
    rw [← e, seg_nxt _ t.isLt]
    rfl

end Ring
end Hobbs
