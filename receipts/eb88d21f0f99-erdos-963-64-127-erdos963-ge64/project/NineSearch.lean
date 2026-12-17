import TripleLift
open Finset
namespace H17Proof

def specialTail : List Class := [1,2,3,19,20,21,22,23]

/-- True means every selection of at least limit candidates leads to an edge,
    given the classes already fixed. A depleted fuel budget rejects the check. -/
def checkNine : ℕ → ℕ → List Class → List Class → Bool
  | 0, _, _, _ => false
  | fuel+1, limit, fixed, left =>
    if left.length < limit then true
    else if limit = 0 then specialTail.all (fun i => decide (i ∈ fixed))
    else match left with
      | [] => false
      | a::xs => checkNine fuel limit fixed xs &&
          checkNine fuel (limit-1) (a::fixed) (prune a fixed xs)


theorem checkNine_sound (fuel limit : ℕ) (fixed left : List Class)
    (check : checkNine fuel limit fixed left = true) (S T : Finset Class)
    (outside : ¬specialTail.toFinset ⊆ S) (avoids : Avoids S) (fixedIn : ∀ i ∈ fixed, i ∈ S) (sub : T ⊆ S)
    (candidates : ∀ i ∈ T, i ∈ left) (size : limit ≤ T.card) : False := by
  induction fuel generalizing limit fixed left T with
  | zero => contradiction
  | succ fuel ih =>
    simp only [checkNine] at check
    split at check
    · rename_i short
      have inc : T ⊆ left.toFinset := fun i hi => List.mem_toFinset.mpr (candidates i hi)
      have bound := (card_le_card inc).trans (List.toFinset_card_le left)
      omega
    · split at check
      · exact outside (fun i hi => fixedIn i (of_decide_eq_true (List.all_eq_true.mp check i (List.mem_toFinset.mp hi))))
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


end H17Proof

