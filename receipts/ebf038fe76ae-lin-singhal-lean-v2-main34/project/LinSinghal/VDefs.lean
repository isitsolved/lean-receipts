import LinSinghal.Defs
/-!
# Rule V for `d = 2`: the computable side

The list `V42lit` and the Boolean rule `extraV` used by the `(5,2)` certificate.  They depend only
on `Defs`, so the finite certificates do not depend on the hypothesis packages `Facts` and
`VFacts`.  The logical side is in `LinSinghal.V`.
-/
namespace LS

/-- The Hilbert functions (trailing zeros removed) that pass the `(4,2)` certificate; the theorem
`V42.mem_V42lit` shows that every algebra of the class with at most four variables (`d = 2`) has
its Hilbert function in this list. -/
def V42lit : List (List Nat) :=
  [[1],[1,1],[1,2],[1,2,1],[1,3],[1,3,1],[1,3,2],[1,3,3],[1,3,3,1],[1,4],[1,4,1],[1,4,2],[1,4,3],[1,4,3,1],[1,4,4],[1,4,4,1],[1,4,5],[1,4,5,1],[1,4,5,2],[1,4,6],[1,4,6,1],[1,4,6,2],[1,4,6,3],[1,4,6,4],[1,4,6,4,1]]

/-- Pieces of a Veronese split must be certified `(4,2)` Hilbert functions (or zero). -/
def pieceOK42 (q : List Nat) : Bool := (strip q).isEmpty || decide (strip q ∈ V42lit)

/-- Rule V with the second piece searched among the candidates `cands`. -/
def vsplitL (cands : List (List Nat)) (pieceOK : List Nat → Bool) (m : Nat) (a : List Nat) : Bool :=
  cands.any fun q1 =>
    splitOK pieceOK m a ((List.range a.length).map fun t => get a t - sh q1 t) q1

/-- The extra rule V for `2 ≤ m ≤ 5`: the second piece is zero or a certified `(4,2)` function. -/
def extraV (m : Nat) (a : List Nat) : Bool :=
  m < 2 || 5 < m || m - 1 < get a 2 || vsplitL ([] :: V42lit) pieceOK42 m (pad a (m+1))

end LS
