import N18.Triple.Dispatch

/-! # Checking the angle recurrence and the prefix tree together -/

namespace N18.Triple
open Quadrature Quadrature.Exact Finset
noncomputable section

/-- The last two pairs of lower and upper ordinates. Both initial pairs
enclose the value one. The inequalities for the resulting sequence are
checked independently, including any rounding in this recurrence. -/
def window (B L H : ℕ) : ℕ → Point × Point :=
  Nat.rec (motive := fun _ => Point × Point) ((B,B),(B,B))
    (fun _ q => (q.2, (L * q.2.1 / B - q.1.2, (H*q.2.2 + B - 1) / B - q.1.1)))

def approx (B L H i : ℕ) : ℕ := ((window B L H i).2.2 * dim + B - 1) / B

structure Certified (r : Rule) where
  y : ℕ → ℕ
  pos : 0 < r.n
  upper : ∀ i < r.n, node r.n i ≤ read dim (y i)
  cost : ∀ B V, (∑ i ∈ range r.n, (B*y i - V)) ≤ r.query B V

def Certified.grid {r : Rule} (h : Certified r) : Grid :=
  ⟨r.n,fun i => read dim (h.y i),h.pos,h.upper⟩

def certify {r : Rule} {B L H k : ℕ}
    (hn : 0 < r.n) (hB : 0 < B) (hc : bracket B r.n L H)
    (hf : ∀ i : Fin (r.n-1), feasible B L H
       (fun j => (window B L H j).1.1) (fun j => (window B L H j).1.2) i.val)
    (hy : ∀ i : Fin r.n, (window B L H (i.val+1)).1.2 * dim ≤ approx B L H i.val * B)
    (ht : r.Table k)
    (he : r.tree.full.nodes = (List.range r.n).map (approx B L H)) :
    Certified r where
  y := approx B L H
  pos := hn
  upper := nodes_checked (l := fun j => (window B L H j).1.1)
    (h := fun j => (window B L H j).1.2)
    hn hB (by decide) hc ⟨rfl,rfl,rfl,rfl⟩ hf hy
  cost := by
    intro b v
    refine le_trans (le_of_eq ?_) (Rule.majorant ht b v)
    rw [Tree.cost ht.1,he,Coupled.Tree.pay,List.map_map]
    simp only [Function.comp_def]
    generalize r.n = n
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,← ih,sum_range_succ]; simp

#print axioms certify
end
end N18.Triple
