import Hobbs.R2.TProof

/-! Part G. The system for a new ear. All coefficients, cycle bounds,
alternative short cycles and excluded outcomes are constructed in Lean. -/
namespace Hobbs.MiddleGraph
open Hobbs.Expressions

abbrev Band := List Nat
abbrev Family := List Band

structure Plan where
  n : Nat
  old : Family
  low : Family
  fresh : Family
  targets : List Family
deriving Repr

namespace Plan
open Expr
def weight (c : Band) : Expr := Expr.sum (c.map Expr.var)
def total (n : Nat) (c : Band) : Expr :=
  weight c + Expr.sum (c.map (fun i => Expr.var (n+i)))

def unitRows (n i : Nat) : Clause := [1 - var i,var i - .scale 2 (var (n+i))]

def previous (z : Plan) (c : Band) : Clause :=
  if c ∈ z.low then [17-weight c,weight c-20,total z.n c-31]
  else [33-weight c,weight c-42]

def bounds (c : Band) : Clause := [17-weight c,weight c-42]

def kinds (n : Nat) (c : Band) : Choices :=
  [[weight c-20,total n c-31],[33-weight c]]

def found (cs : Family) : Choices := cs.map (fun c => [weight c-20])

def mismatch (cs target : Family) : Choices :=
  cs.map (fun c => [if c ∈ target then 33-weight c else weight c-20])

def basics (z : Plan) : Clause :=
  (List.range z.n).flatMap (unitRows z.n) ++ z.old.flatMap z.previous ++ z.fresh.flatMap bounds

def choices (z : Plan) : List Choices :=
  z.fresh.map (kinds z.n) ++ [found z.fresh] ++ z.targets.map (mismatch z.fresh)

def test (z : Plan) : Test Nat :=
  ⟨2*z.n,z.basics,fun k => z.choices[k]?.getD [[]]⟩

end Plan

end Hobbs.MiddleGraph
