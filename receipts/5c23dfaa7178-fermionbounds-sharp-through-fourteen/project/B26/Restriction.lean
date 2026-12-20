import B26.Maximum

/-! Restriction to a subset of the orbitals, with its induced order. -/
namespace B26.Fock
open Finset
noncomputable section
variable {ι : Type*} [LinearOrder ι]

def embedSites (s : Finset ι) : s ↪ ι := Function.Embedding.subtype (· ∈ s)

def shrink (s : Finset ι) (x : State ι) : State s :=
  fun t => x (t.map (embedSites s))

omit [LinearOrder ι] in
lemma shrink_deg {p : ℕ} {x : State ι} (hx : Degree p x) (s : Finset ι) :
    Degree p (shrink s x) := by
  intro t ht
  exact hx _ (by rwa [card_map])

lemma embed_powerset {α β : Type*} (e : α ↪ β) (s : Finset α) :
    (s.map e).powerset = s.powerset.map (mapEmbedding e).toEmbedding := by
  symm
  apply eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := mem_map.mp ht
    exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hu))
  · simp

lemma shrink_sign (s : Finset ι) (a b : Finset s) :
    sign (a.map (embedSites s)) (b.map (embedSites s)) = sign a b := by
  rw [sign,prod_map,sign]
  refine prod_congr rfl fun i _ => ?_
  rw [phase,filter_map,card_map]; rfl

lemma shrink_product (s : Finset ι) (x y : State ι) :
    shrink s (wedge x y) = wedge (shrink s x) (shrink s y) := by
  funext t
  rw [shrink,wedge,embed_powerset,sum_map,wedge]
  refine sum_congr rfl fun a _ => ?_
  change sign (a.map (embedSites s)) (t.map (embedSites s) \ a.map (embedSites s)) *
    x (a.map (embedSites s)) * y (t.map (embedSites s) \ a.map (embedSites s)) = _
  rw [← map_sdiff,shrink_sign]; rfl

omit [LinearOrder ι] in
lemma embed_subset (s : Finset ι) (t : Finset s) : t.map (embedSites s) ⊆ s := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_map.mp hi
  exact j.property

omit [LinearOrder ι] in
lemma shrink_sq (s : Finset ι) (x : State ι) :
    sq (shrink s x) = ∑ t ∈ s.powerset, ‖x t‖^2 := by
  have h : (univ : Finset s).map (embedSites s) = s := attach_map_val
  rw [sq_eq]
  conv_rhs => lhs; rw [← h,embed_powerset,powerset_univ]
  rw [sum_map]; rfl

variable [Fintype ι]

omit [LinearOrder ι] in
lemma shrink_le (s : Finset ι) (x : State ι) : sq (shrink s x) ≤ sq x := by
  rw [shrink_sq,sq_eq]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

omit [LinearOrder ι] in
lemma shrink_full (s : Finset ι) (x : State ι) (h : ∀ t, ¬t ⊆ s → x t = 0) :
    sq (shrink s x) = sq x := by
  rw [shrink_sq,sq_eq]
  exact sum_subset (subset_univ _) fun t _ ht => by simp [h t (mt mem_powerset.mpr ht)]

end
end B26.Fock
