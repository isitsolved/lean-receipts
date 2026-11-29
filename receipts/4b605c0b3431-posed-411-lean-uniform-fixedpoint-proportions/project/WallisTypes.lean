import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Lattice.Fold

namespace WallisGap

abbrev SubsetOfSize (n m : ℕ) := {s : Finset (Fin n) // s.card = m}

abbrev Triple (n m : ℕ) := SubsetOfSize n m × SubsetOfSize n m × Fin n

def DisjointTriple {n m : ℕ} (t : Triple n m) : Prop :=
  Disjoint t.1.val t.2.1.val ∧ t.2.2 ∉ t.1.val ∧ t.2.2 ∉ t.2.1.val

def MatchingRank {n m : ℕ} (t : Triple n m) : Prop :=
  (t.1.val.filter (· < t.2.2)).card = (t.2.1.val.filter (· < t.2.2)).card

instance {n m : ℕ} (t : Triple n m) : Decidable (DisjointTriple t) := by
  unfold DisjointTriple
  infer_instance

instance {n m : ℕ} (t : Triple n m) : Decidable (MatchingRank t) := by
  unfold MatchingRank
  infer_instance

end WallisGap
