import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Frankl78.Foundations
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/- Exact extracts in an independent project. The corresponding declarations
   of the historical full project are not imported into this build. -/
namespace Frankl78
open scoped BigOperators
variable {α β σ : Type*} [DecidableEq α] [DecidableEq β] [Fintype σ] [DecidableEq σ]
def crownRankSum (F : Family α) : ℕ := ∑ T ∈ F, T.card
def CrownMeetClosedV29 (exempt P : Family α) : Prop :=
  ∀ A∈P,∀ B∈P, A∩B≠∅ → A∩B∉exempt → A∩B∈P
def exactAllowedV28 (pairs : Bool) (D : Family α) (A : Finset α) : Prop :=
  A.card≤(if pairs then 2 else 1) ∨ A∈D

instance (pairs : Bool) (D : Family α) (A : Finset α) : Decidable (exactAllowedV28 pairs D A) := by
  unfold exactAllowedV28; infer_instance

def exactAdmissibleV28 (X : Finset α) (D : Family α) (pairs : Bool) : Family α :=
  X.powerset.filter (fun A=>1≤A.card ∧ A.card+2≤X.card ∧
    ∀ T∈D, exactAllowedV28 pairs D (A∩T))

def exactPoolV28 (X : Finset α) (D : Family α) (pairs : Bool) (B : Finset α) (p : ℕ) : Family α :=
  (exactAdmissibleV28 X D pairs).filter (fun A=>A.card≤p ∧ exactAllowedV28 pairs D (A∩B))
structure GroundRelabelV29 (X : Finset α) (Y : Finset β) where
  f : α → β
  inj : Set.InjOn f (↑X : Set α)
  ground : X.image f = Y
def signatureCellV34 (X : Finset α) (sig : α→σ) (s : σ) : Finset α :=
  X.filter (fun x=>sig x=s)
end Frankl78
