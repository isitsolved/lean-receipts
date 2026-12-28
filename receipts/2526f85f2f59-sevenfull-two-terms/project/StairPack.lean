import StairUnpack

namespace Stair
open Finset
set_option maxHeartbeats 4000000

variable {P : Pair} {X : Quad} {s : Profile} {k : Cuts} {c b : Bool} {i j : ℕ}
variable {q r : ℕ}

theorem shape_down (h : Label q r s X) (hx : (c,b,i,j) ∈ X) {a d : ℕ}
    (ha : a ≤ i) (hd : d ≤ s c-i+j) : pt c b a d ∈ shape s X := by
  have hi := width h.young hx
  have := h.fits c
  by_cases h' : a+d < s c
  · exact mem_union.mpr (Or.inl ((pt_mem _ _ _ _ _).mpr h'))
  have he : s c - a + (a+d-s c) = d := by omega
  refine mem_union.mpr (Or.inr (mem_image.mpr ⟨(c,b,a,a+d-s c),
    h.young _ _ _ _ _ _ hx ha (by omega),?_⟩))
  rw [pt_at,he]

theorem ferrers_shape (h : Label q r s X) : Ferrers (shape s X) := by
  intro c i j a d hh ha hd
  rcases mem_union.mp hh with hc|he
  · rw [core_mem] at hc
    exact mem_union.mpr (Or.inl ((core_mem _ _ _ _).mpr (by omega)))
  obtain ⟨⟨e,b,u,v⟩,hx,eq⟩ := mem_image.mp he
  cases b <;> simp only [atCell,Prod.mk.injEq] at eq
  · obtain ⟨he,h₁,h₂⟩ := eq
    subst e i j
    exact shape_down h hx ha hd
  · obtain ⟨he,h₁,h₂⟩ := eq
    subst e i j
    exact shape_down h hx hd ha

theorem mark_limit (h : Label q r s X) (hk : Split (shape s X) s k)
    (hx : (c,b,i,j) ∈ X) : i < k c b := by
  by_contra! hi
  have ht := hk.total c b
  have := h.fits c
  have := width h.young hx
  have hp := h.young _ _ _ _ _ 0 hx hi (by omega)
  exact hk.gap c b (shape_down h hp (le_refl _) (by omega))

theorem predecessor_longer (h : Label q r s X) (hk : Split (shape s X) s k)
    (hi : i < k c b) (hp : pt c b (i+1) j ∈ shape s X) :
    pt c b i (j+1) ∈ shape s X := by
  rcases mem_union.mp hp with hc|he
  · rw [pt_mem] at hc
    exact mem_union.mpr (Or.inl ((pt_mem _ _ _ _ _).mpr (by omega)))
  obtain ⟨⟨e,f,u,v⟩,hx,eq⟩ := mem_image.mp he
  rw [pt_at] at eq
  have hc : e=c := by
    have := congrArg Prod.fst eq
    simpa [pt,apply_ite] using this
  subst e
  have ht := hk.total c b
  have hs := mark_limit h hk hx
  have he₁ := congrArg (row b) eq
  have he₂ := congrArg (col b) eq
  by_cases hf : f=b
  · subst f
    simp only [row_pt,col_pt] at he₁ he₂
    have hx' := h.young _ _ _ _ i v hx (by omega) (by omega)
    exact shape_down h hx' (le_refl _) (by omega)
  · have hf' : f = !b := by cases b <;> cases f <;> simp_all
    subst f
    simp only [pt_flip,row_pt,col_pt] at he₁ he₂
    omega

theorem shape_tip (h : Label q r s X) (hk : Split (shape s X) s k) (hi : i < k c b) :
    ∃ j, k c (!b) ≤ j ∧ pt c b i j ∈ tips (shape s X) c := by
  let F := shape s X
  let J := (F.filter (fun t => t.1 = c ∧ row b t = i)).image (col b)
  have hc : ∀ j, j ∈ J ↔ pt c b i j ∈ F := by
    intro j
    constructor
    · intro he
      obtain ⟨t,ht,hj⟩ := mem_image.mp he
      obtain ⟨h₀,h₁,h₂⟩ := mem_filter.mp ht
      rw [←h₁,←h₂,←hj,pt_row_col]
      exact h₀
    · intro he
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨he,by cases b <;> rfl,row_pt _ _ _ _⟩,col_pt _ _ _ _⟩
  have ht := hk.total c b
  have h₀ : k c (!b) ∈ J := (hc _).mpr
    (mem_union.mpr (Or.inl ((pt_mem _ _ _ _ _).mpr (by omega))))
  have hJ : J.Nonempty := ⟨_,h₀⟩
  let j := J.max' hJ
  have h₁ : pt c b i j ∈ F := (hc _).mp (max'_mem J hJ)
  have h₂ : pt c b i (j+1) ∉ F := by
    intro hj
    have : j+1 ≤ j := le_max' J _ ((hc _).mpr hj)
    omega
  exact ⟨j,le_max' J _ h₀,(tip_iff _ _ _ _ _).mpr
    ⟨h₁,fun h' => h₂ (predecessor_longer h hk hi h'),h₂⟩⟩

theorem shape_cuts (h : Label q r s X) : ∃ k, Split (shape s X) s k := by
  apply find_cuts subset_union_left
  intro c
  change (shape s X).card ≤ bill s + s c
  rw [shape_size h,←h.size]
  exact Nat.add_le_add_left (h.fits c) _

theorem profile_shape (h : Label q r s X) : profile (shape s X) = s := by
  obtain ⟨k,hk⟩ := shape_cuts h
  funext c
  have ht := hk.total c false
  simp only [Bool.not_false] at ht
  have he : ((tips (shape s X) c).image (address false (k c false))) = range (s c) := by
    apply Subset.antisymm
    · rw [ht];exact gap_bound (ferrers_shape h) (hk.gap c false)
    intro u hu
    rw [mem_range] at hu
    by_cases hl : u < k c false
    · obtain ⟨j,_,hj⟩ := shape_tip h hk hl
      exact mem_image.mpr ⟨_,hj,by simp [address,hl]⟩
    · obtain ⟨j,hj,hj'⟩ := shape_tip (b:=true) (c:=c) (i:=u-k c false) h hk (by omega)
      simp only [Bool.not_true] at hj
      refine mem_image.mpr ⟨_,hj',?_⟩
      simp [address,pt,row,col,if_neg (show ¬j<k c false by omega)]
      omega
  have hh := congrArg Finset.card he
  rw [addresses_exact (ferrers_shape h),card_range] at hh
  exact hh

#print axioms ferrers_shape
#print axioms profile_shape
end Stair

