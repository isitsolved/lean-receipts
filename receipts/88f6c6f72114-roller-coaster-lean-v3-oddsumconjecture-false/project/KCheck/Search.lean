import KCheck.Tab

/-!
# The search (plain Lean, no Mathlib)

This file contains only code that Lean can run. The Lean kernel runs this code in the files in
`Cert/`. `RollerCoaster/KSound.lean` proves what the code means.

A state is a list of pairs `(p, d)`. The list contains the positions of the prefix, sorted by
value. `d` is the sum of `2 ^ i` over the positions `i < p` with a value above the value of `p`.
-/

namespace RC

abbrev St := List (Nat × Nat)

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- The number of elements of the list that are smaller than `x`. -/
def cntLt (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: t => (if y < x then 1 else 0) + cntLt x t

/-- The index of a key in the table. -/
def lehmer : List Nat → Nat
  | [] => 0
  | x :: t => cntLt x t * fact t.length + lehmer t

/-- The key of the positions `≥ a` of a state. -/
def win (a : Nat) : St → List Nat
  | [] => []
  | (p, _) :: t => if a ≤ p then (p - a) :: win a t else win a t

/-- Read the table. -/
def lookupRaw (key : List Nat) (q : Nat) : Option Nat :=
  if key.length ≤ 7 ∧ q ≤ 15 then
    (if (tab key.length q >>> (20 * lehmer key)) % 1048576 = 0 then none
     else some ((tab key.length q >>> (20 * lehmer key)) % 1048576 - 1))
  else none

/-- Read the table. The empty key uses the entry for the key `[0, 1]`. -/
def lookup (key : List Nat) (q : Nat) : Option Nat :=
  match key with
  | [] => if q < 2 then some 0 else lookupRaw [0, 1] (q - 2)
  | _ :: _ => lookupRaw key q

/-- The first number is the sum of the masked `u` values. The second number is the maximum
over all slots. -/
def ms (a : Nat) : St → Nat × Nat
  | [] => (0, 0)
  | (p, d) :: t =>
    ((2 ^ p - 1 - d) % 2 ^ a + (ms a t).1,
     max ((2 ^ p - 1 - d) % 2 ^ a + (ms a t).1) (d % 2 ^ a + (ms a t).2))

/-- Try to close a node. Use the table entry for the last `r` positions of the prefix. -/
def boundOK (N m : Nat) (st : St) (budget r : Nat) : Bool :=
  if r < m then
    match lookup (win (m - r) st) (N - m) with
    | none => false
    | some v =>
      decide ((ms (m - r) st).2 * (2 ^ (N - m) - 1)
        + (2 ^ (m - r) - 1) * (2 ^ (N - m) - (N - m) - 1) + 2 ^ (m - r) * v ≤ budget)
  else false

/-- The search closes the node and makes no branch. -/
def closed (N m : Nat) (st : St) (budget : Nat) : Bool :=
  decide (N ≤ m) || boundOK N m st budget 7 || boundOK N m st budget 6
    || boundOK N m st budget 5 || boundOK N m st budget 4 || boundOK N m st budget 3
    || boundOK N m st budget 2 || boundOK N m st budget 1 || boundOK N m st budget 0

def sumU : St → Nat
  | [] => 0
  | (p, d) :: t => (2 ^ p - 1 - d) + sumU t

/-- One pair for each slot of the next position `m`. The pair contains the cost of the slot
and the new state. `pre` contains the elements below the slot, in reverse order. -/
def kl (c m : Nat) : St → St → Nat → Nat → List (Nat × St)
  | pre, [], g, dn => [(c * g, pre.reverseAux [(m, dn)])]
  | pre, (p, d) :: t, g, dn =>
    (c * g, pre.reverseAux ((m, dn) :: (p, d) :: t))
      :: kl c m ((p, d) :: pre) t (g - (2 ^ p - 1 - d) + d) (dn - 2 ^ p)

def kidList (N m : Nat) (st : St) : List (Nat × St) :=
  kl (2 ^ (N - 1 - m)) m [] st (sumU st) (2 ^ m - 1)

/-- The search. `true` means that the remaining weight is `≤ budget` for every sequence
that starts with this prefix. -/
def search (N : Nat) : Nat → Nat → St → Nat → Bool
  | 0, m, st, budget => closed N m st budget
  | fuel + 1, m, st, budget =>
    closed N m st budget ||
      (kidList N m st).all (fun x => decide (x.1 ≤ budget) && search N fuel (m + 1) x.2 (budget - x.1))

/-- A node of the search: the number of positions, the state and the budget. -/
abbrev Node := Nat × St × Nat

/-- Open each pair of the list with `rec`. Collect the nodes that remain.
`none` means that a slot costs more than the budget. -/
def collect (budget : Nat) (rec : St → Nat → Option (List Node)) :
    List (Nat × St) → Option (List Node)
  | [] => some []
  | x :: xs =>
    match collect budget rec xs with
    | none => none
    | some L =>
      if x.1 ≤ budget then
        (match rec x.2 (budget - x.1) with
         | none => none
         | some L1 => some (L1 ++ L))
      else none

/-- Open the search tree to the depth `d`. The result is the list of the nodes that remain. -/
def expand (N : Nat) : Nat → Nat → St → Nat → Option (List Node)
  | 0, m, st, budget => if closed N m st budget then some [] else some [(m, st, budget)]
  | d + 1, m, st, budget =>
    if closed N m st budget then some []
    else collect budget (expand N d (m + 1)) (kidList N m st)

/-- `sumTo n F = F 0 + … + F (n-1)`. -/
def sumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, F => sumTo n F + F n

/-- The state of a key. -/
def mkSt (key : List Nat) : St :=
  key.map (fun p => (p, sumTo p (fun i => if key.idxOf i < key.idxOf p then 0 else 2 ^ i)))

/-- Put `x` in slot `s`. -/
def insertAt (l : List Nat) (s x : Nat) : List Nat := l.take s ++ x :: l.drop s

/-- All keys of length `r`. -/
def allOrds : Nat → List (List Nat)
  | 0 => [[]]
  | m + 1 => (allOrds m).flatMap (fun ord => (List.range (m + 1)).map (fun s => insertAt ord s m))

/-- Check one table entry. -/
def checkEntry (q : Nat) (key : List Nat) : Bool :=
  match lookupRaw key q with
  | none => true
  | some v => search (key.length + q) q key.length (mkSt key) v

end RC
