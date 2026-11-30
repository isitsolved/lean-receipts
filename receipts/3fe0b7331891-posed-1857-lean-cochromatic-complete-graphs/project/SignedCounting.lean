import SignedExamples

namespace SignedExample

/-- A set of vertices assigned one nonzero absolute color can choose its
positive-sign subset in this many ways. -/
def pairChoices (s : Signing) (T : Finset V) : ℕ :=
  (T.powerset.filter (fun P => ∀ i∈T, ∀ j∈T, i≠j → s i j = decide ((i∈P) ↔ (j∈P)))).card

def base (odd : Bool) (U : Finset V) : ℕ := if U.card ≤ odd.toNat then 1 else 0

def transition (s : Signing) (g : Finset V → ℕ) (U : Finset V) : ℕ :=
  ∑ T ∈ U.powerset.filter Finset.Nonempty, pairChoices s T * g (U\T)

def count (s : Signing) (odd : Bool) : ℕ → Finset V → ℕ
  | 0,U => base odd U
  | m+1,U => count s odd m U + transition s (count s odd m) U

end SignedExample
