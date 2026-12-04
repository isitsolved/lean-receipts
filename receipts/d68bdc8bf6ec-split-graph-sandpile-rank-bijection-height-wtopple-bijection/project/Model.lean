import Mathlib

/-!
The gap below the maximum stable height is used as the coordinate of a vertex.
After the sink burns, an unburnt clique vertex with gap x is eligible exactly
when x ≤ P + Q, and an independent vertex with gap y when y ≤ P. Here P,Q
count previously burnt vertices of the two kinds. No generating function or
wave product occurs in the finite configuration model below.
-/

namespace SplitSandpile

inductive Order where
  | cti
  | itc
  deriving DecidableEq, Repr

abbrev Gaps (n d : ℕ) := (Fin n → Fin (n+d)) × (Fin d → Fin (n+1))

def Sorted {n d : ℕ} (g : Gaps n d) : Prop := Monotone g.1 ∧ Monotone g.2

instance {n d : ℕ} (g : Gaps n d) : Decidable (Sorted g) := by
  unfold Sorted Monotone
  infer_instance

abbrev Counts := ℕ × ℕ

def below {m h : ℕ} (x : Fin m → Fin h) (cap : ℕ) : ℕ :=
  (Finset.univ.filter fun i => (x i).val < cap).card

/-- Both capacities are exclusive. They are computed in the order prescribed by o. -/
def caps {n d : ℕ} (o : Order) (g : Gaps n d) (a : Counts) : Counts :=
  match o with
  | .cti => let c := a.1+a.2+1
            (c, below g.1 c + 1)
  | .itc => let b := a.1+1
            (a.1+below g.2 b+1, b)

def step {n d : ℕ} (o : Order) (g : Gaps n d) (a : Counts) : Counts :=
  let c := caps o g a
  (below g.1 c.1, below g.2 c.2)

def afterRound {n d : ℕ} (o : Order) (g : Gaps n d) : ℕ → Counts
  | 0 => (0,0)
  | i+1 => step o g (afterRound o g i)

def finishes {n d : ℕ} (o : Order) (g : Gaps n d) : Prop :=
  afterRound o g (n+d) = (n,d)

instance {n d : ℕ} (o : Order) (g : Gaps n d) : Decidable (finishes o g) := by
  unfold finishes
  infer_instance

def level {n d : ℕ} (g : Gaps n d) : ℕ :=
  (n.choose 2+n*d) - ((∑ i, (g.1 i).val) + ∑ j, (g.2 j).val)

def wave {n d : ℕ} (o : Order) (g : Gaps n d) (i : ℕ) : Counts :=
  let a := afterRound o g i
  let b := afterRound o g (i+1)
  (b.1-a.1,b.2-a.2)

def delay {n d : ℕ} (o : Order) (g : Gaps n d) : ℕ :=
  ∑ i ∈ Finset.range (n+d), i*((wave o g i).1+(wave o g i).2)

/-- Coefficient of q^ell t^r for the actual sorted recurrent configurations. -/
def joint (o : Order) (n d ell r : ℕ) : ℕ :=
  (Finset.univ.filter fun g : Gaps n d =>
    Sorted g ∧ finishes o g ∧ level g = ell ∧ delay o g = r).card

end SplitSandpile
