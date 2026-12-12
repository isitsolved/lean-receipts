import Hobbs.R2.HRules

/-! Scalar interpretation of the circular list of gaps and bridge distances. -/
namespace Hobbs.RimWord.Model
open Hobbs.Expressions
structure Reads (z : Word) (x : Nat → Int) (pval : Nat) (A U : Nat → Nat)
    (E : Nat → Nat → Nat) (Y : Nat → Nat) : Prop where
  pval_eq : p.eval x = (pval:Int)
  aval : ∀ i, i < z.order.length → (a i).eval x = (A i : Int)
  uval : ∀ i, i < z.order.length → (u z i).eval x = (U i : Int)
  eval : ∀ i j, i < z.order.length → j < z.order.length → i ≠ j →
    (e z i j).eval x = (E i j : Int)
  yval : ∀ i, i < z.kinds.length → (y z i).eval x = (Y i : Int)

variable {z : Word} {x : Nat → Int} {v : Nat} {A U Y : Nat → Nat} {E : Nat → Nat → Nat}

theorem eval_sum {α : Type} (L : List α) {f : α → Expr} {g : α → Nat}
    (h : ∀ i ∈ L, (f i).eval x = (g i : Int)) :
    (Expr.sum (L.map f)).eval x = ((L.map g).sum : Int) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change (f a).eval x + (Expr.sum (L.map f)).eval x = _
    rw [h a List.mem_cons_self,ih (fun i m => h i (List.mem_cons_of_mem _ m))]
    simp

theorem span_bound {i j k : Nat} (hj : j < z.order.length) (hk : k ∈ span z i j) :
    k < z.order.length := by
  unfold span at hk
  split at hk
  · have := List.mem_range.mp (List.mem_of_mem_drop hk)
    omega
  · rcases List.mem_append.mp hk with m|m
    · exact List.mem_range.mp (List.mem_of_mem_drop m)
    · exact Nat.lt_trans (List.mem_range.mp m) hj

namespace Reads
variable (h : Reads z x v A U E Y)
include h

theorem arc_eq {i j : Nat} (_hi : i < z.order.length) (hj : j < z.order.length) :
    (arc z i j).eval x = (((span z i j).map A).sum : Int) :=
  eval_sum _ (fun r m => h.aval r (span_bound hj m))

theorem twice_eq {i j : Nat} (hi : i < z.order.length) (hj : j < z.order.length) :
    (twice z i j).eval x = ((((span z i j).map A).sum + ((span z i j).map U).sum : Nat) : Int) := by
  change (arc z i j).eval x + (Expr.sum ((span z i j).map (u z))).eval x = _
  rw [h.arc_eq hi hj,eval_sum _ (g := U) (fun r m => h.uval r (span_bound hj m)),Int.natCast_add]

theorem circ_eq : (circ z).eval x = (((all z).map A).sum : Int) :=
  eval_sum _ (fun r m => h.aval r (List.mem_range.mp m))

theorem units_eq : (units z).eval x = (((all z).map U).sum : Int) :=
  eval_sum _ (fun r m => h.uval r (List.mem_range.mp m))

end Reads
end Hobbs.RimWord.Model
