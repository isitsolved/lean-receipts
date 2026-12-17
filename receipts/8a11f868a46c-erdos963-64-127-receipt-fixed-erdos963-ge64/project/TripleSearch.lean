import AnchorFast
import Distribution

open Finset
namespace H17Proof

def classNumber (i : Class) : ℕ := 2*i.val+1
def edge3 (x y z : Class) : Bool :=
  fastAnchor (classNumber x) (classNumber y) (classNumber z)

def prune (a : Class) (fixed left : List Class) : List Class :=
  left.filter fun b => fixed.all fun c => !edge3 a b c

/-- True means every selection of at least limit candidates leads to an edge,
    given the classes already fixed. A depleted fuel budget rejects the check. -/
def checkTriples : ℕ → ℕ → List Class → List Class → Bool
  | 0, _, _, _ => false
  | fuel+1, limit, fixed, left =>
    if left.length < limit then true
    else if limit = 0 then false
    else match left with
      | [] => false
      | a::xs => checkTriples fuel limit fixed xs &&
          checkTriples fuel (limit-1) (a::fixed) (prune a fixed xs)

def Avoids (S : Finset Class) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, edge3 x y z = false

theorem checkTriples_sound (fuel limit : ℕ) (fixed left : List Class)
    (check : checkTriples fuel limit fixed left = true) (S T : Finset Class)
    (avoids : Avoids S) (fixedIn : ∀ i ∈ fixed, i ∈ S) (sub : T ⊆ S)
    (candidates : ∀ i ∈ T, i ∈ left) (size : limit ≤ T.card) : False := by
  induction fuel generalizing limit fixed left T with
  | zero => contradiction
  | succ fuel ih =>
    simp only [checkTriples] at check
    split at check
    · rename_i short
      have inc : T ⊆ left.toFinset := fun i hi => List.mem_toFinset.mpr (candidates i hi)
      have bound := (card_le_card inc).trans (List.toFinset_card_le left)
      omega
    · split at check
      · contradiction
      · rename_i ne
        cases left with
        | nil => contradiction
        | cons a xs =>
          simp only [Bool.and_eq_true] at check
          obtain ⟨skip,keep⟩ := check
          by_cases h : a ∈ T
          · refine ih (limit-1) (a::fixed) (prune a fixed xs) keep (T.erase a) ?_ (Subset.trans (erase_subset _ _) sub) ?_ ?_
            · intro i hi
              rcases List.mem_cons.mp hi with rfl|hi
              · exact sub h
              · exact fixedIn i hi
            · intro i hi
              obtain ⟨eq,mem⟩ := mem_erase.mp hi
              apply List.mem_filter.mpr
              refine ⟨(List.mem_cons.mp (candidates i mem)).resolve_left eq,?_⟩
              apply List.all_eq_true.mpr
              intro j hj
              simp [avoids a (sub h) i (sub mem) j (fixedIn j hj)]
            · have e := card_erase_add_one h
              omega
          · exact ih _ _ _ skip T fixedIn sub
              (fun i hi => (List.mem_cons.mp (candidates i hi)).resolve_left
                (fun e => h (e ▸ hi))) size

def otherClasses : List Class := (List.finRange 32).filter (· != 0)

end H17Proof



