import Hobbs.R2.WTable

/-! Certifying single-bridge insertions. A certificate supplies a table
index, an orientation and cut, and the old identifier for every retained
symbol. A row using the violation may only account for the whole word. -/
namespace Hobbs.RimWord

def extend (k : Nat) (older : List Nat → List (List Nat)) : List Nat → List (List Nat)
  | [] => (older []).map (k :: ·)
  | i::l => (older (i::l)).map (k :: ·) ++ (extend k older l).map (i :: ·)

def inserts (k : Nat) : Nat → List Nat → List (List Nat)
  | 0 => fun l => [l]
  | n+1 => extend k (inserts k n)

def child (v : Word) (t : Nat) (o : List Nat) : Word := ⟨v.kinds ++ [t],o⟩

def options (v : Word) :=
  [1,2,3,4].filter fun t => v.kinds.all (fun a => decide (t ≤ a))

def atRow (i : Nat) : Option (Word × Bool) :=
  layers[i/40]?.bind fun l => l[i%40]?

def readLabels : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => (x%16) :: readLabels n (x/16)

def roll (flip : Bool) (offset : Nat) (v : List Nat) :=
  let l := if flip then v.reverse else v
  l.drop offset ++ l.take offset

def matchesRow (u v : Word) (f : Bool) (A : List Nat) (rev : Bool) (offset : Nat) : Bool :=
  (decide A.Nodup) && A.all (fun i => decide (i < u.kinds.length)) &&
  (A.map u.kind == v.kinds) && v.order.all (fun i => decide (i < v.kinds.length)) &&
  (roll rev offset (u.order.filter (fun a => a ∈ A)) == v.order.map (name A)) &&
  (!f || u.kinds.length == v.kinds.length)

def probe (u : Word) (code : Nat) : Bool :=
  match atRow (code%1024) with
  | none => false
  | some (v,f) => matchesRow u v f (readLabels v.kinds.length (code/65536))
      (code/1024%2 == 1) (code/2048%32)

def checkWords (u : Word) (t : Nat) : List (List Nat) → Nat → Bool
  | [], _ => true
  | l::ls, codes => probe (child u t l) (codes % (2^64)) &&
      checkWords u t ls (codes / (2^64))

def checkOptions (u : Word) : List Nat → List Nat → Bool
  | [], _ => true
  | t::ts, c::cs => checkWords u t (inserts u.kinds.length (degree t) u.order) c &&
      checkOptions u ts cs
  | _, _ => false

def checkBatch : List (Word × Bool) → List (List Nat) → Bool
  | [], _ => true
  | (u,f)::rs, c::cs => (!f || checkOptions u (options u) c) && checkBatch rs cs
  | _, _ => false

theorem joinBatches {l r : List (Word × Bool)} {a b : List (List Nat)}
    (x : checkBatch l a = true) (y : checkBatch r b = true) (h : l.length = a.length) :
    checkBatch (l++r) (a++b) = true := by
  induction l generalizing a with
  | nil =>
    cases a with
    | nil => exact y
    | cons => simp at h
  | cons row rows ih =>
    obtain ⟨u,f⟩ := row
    cases a with
    | nil => simp at h
    | cons c cs =>
      rw [checkBatch,Bool.and_eq_true] at x
      rw [List.cons_append,List.cons_append,checkBatch,Bool.and_eq_true]
      exact ⟨x.1,ih x.2 (by simpa using h)⟩

def empty : Word := ⟨[],[]⟩

end Hobbs.RimWord

