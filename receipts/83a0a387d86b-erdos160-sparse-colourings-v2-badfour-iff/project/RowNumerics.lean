import Lean.Elab.Tactic.Omega

namespace RowObstructions

abbrev Row := Nat × Nat
abbrev Entry := Nat × Nat

def colour (word pos : Nat) : Fin 7 := ⟨((word >>> (3 * pos)) % 8) % 7, Nat.mod_lt _ (by decide)⟩

def badFour (a b c d : Fin 7) : Bool :=
  (a == b && (c == d || a == c || a == d)) ||
  (a == c && (b == d || a == d)) ||
  (a == d && b == c) || (b == c && b == d)

def bad (w : Nat) (r : Row) : Bool :=
  let (s, d) := r
  badFour (colour w s) (colour w (s+d)) (colour w (s+2*d)) (colour w (s+3*d))

def mass : List Entry → Nat
  | [] => 0
  | e::es => e.2 + mass es

def load : List Entry → Row → Nat
  | [], _ => 0
  | e::es, r => (if bad e.1 r then e.2 else 0) + load es r


end RowObstructions
