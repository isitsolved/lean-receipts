import Mathlib.Tactic

namespace Carpet

abbrev Block := ℤ × ℤ
abbrev Dir := Fin 4
abbrev Port := Block × Dir

inductive Loc where
  | mid (s : Dir)
  | corner (s : Dir)
deriving DecidableEq, Fintype

abbrev Vertex := Block × Loc

/-- Directions are north, east, south and west. Corner i begins side i clockwise. -/
def nbr (b : Block) (s : Dir) : Block :=
  match s with
  | 0 => (b.1 - 1, b.2)
  | 1 => (b.1, b.2 + 1)
  | 2 => (b.1 + 1, b.2)
  | 3 => (b.1, b.2 - 1)

def closed : Vertex → Finset Vertex
  | (b, .mid s) => {(b, .mid s), (b, .corner s), (b, .corner (s+1)), (nbr b s, .mid (s+2))}
  | (b, .corner s) => {(b, .corner s), (b, .mid s), (b, .mid (s+3)),
      (nbr b s, .corner (s+3)), (nbr b (s+3), .corner (s+1))}

def Dominates (B : Finset Block) (D : Finset Vertex) : Prop :=
  (∀ v ∈ D, v.1 ∈ B) ∧ ∀ b ∈ B, ∀ l : Loc, (closed (b,l) ∩ D).Nonempty

def ports (B : Finset Block) : Finset Port := B ×ˢ Finset.univ

def selectedEnds (B : Finset Block) (D : Finset Vertex) : Finset Port :=
  (ports B).filter fun p => (p.1,Loc.mid p.2) ∈ D ∧ nbr p.1 p.2 ∉ B

def cov (D : Finset Vertex) (p : Port) : ℕ := (closed (p.1, .mid p.2) ∩ D).card

def dup (D : Finset Vertex) (p : Port) : ℕ := cov D p - 1

/-- The n-th carpet has 8^n macro-cells, each later replaced by a scaled 8-cycle. -/
def blocks : ℕ → Finset Block
  | 0 => {(0,0)}
  | k+1 => (blocks k).biUnion fun b =>
      ((Finset.Icc (0 : ℤ) 2 ×ˢ Finset.Icc (0 : ℤ) 2).erase (1,1)).image
        fun a => (3*b.1+a.1, 3*b.2+a.2)

def edge (N : ℕ) (s : Dir) (i : ℤ) : Block :=
  match s with
  | 0 => (0, i)
  | 1 => (i, (N:ℤ)-1)
  | 2 => ((N:ℤ)-1, (N:ℤ)-1-i)
  | 3 => ((N:ℤ)-1-i, 0)

end Carpet
