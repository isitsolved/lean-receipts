import StairCorners

namespace Stair
open Finset
set_option maxHeartbeats 3500000

abbrev Cuts := Bool → Bool → ℕ

structure Split (P : Pair) (s : Profile) (k : Cuts) : Prop where
  total : ∀ c b, s c = k c b + k c (!b)
  gap : ∀ c b, pt c b (k c b) (k c (!b)) ∉ P

variable {P : Pair} {X : Quad} {s : Profile} {k : Cuts} {c b : Bool} {i j : ℕ}

theorem find_cuts (hP : core s ⊆ P) (h : ∀ c, P.card ≤ bill s + s c) :
    ∃ k, Split P s k := by
  have h₁ (c : Bool) : ∃ i : ℕ, i ≤ s c ∧ (c,i,s c-i) ∉ P := by
    by_contra! hn
    have hs : core (bump s c) ⊆ P := by
      rw [core_bump]
      apply union_subset hP
      rintro ⟨d,i,j⟩ he
      rw [diag_mem] at he
      obtain ⟨hd,hij⟩ := he
      subst c
      rw [show j=s d-i by omega]
      exact hn _ (by omega)
    have h₂ := card_le_card hs
    rw [core_size,bump_size] at h₂
    have := h c
    omega
  let u := fun c => Classical.choose (h₁ c)
  have hu : ∀ c, u c ≤ s c ∧ (c,u c,s c-u c) ∉ P := fun c => Classical.choose_spec (h₁ c)
  let k : Cuts := fun c b => if b then s c - u c else u c
  refine ⟨k,?_,?_⟩
  · intro c b
    have := (hu c).1
    cases b <;> simp [k] <;> omega
  · intro c b
    cases b <;> exact (hu c).2

theorem outside_strip (hp : Ferrers P) (hk : Split P s k)
    (h : pt c b i j ∈ P) (_he : s c ≤ i+j) :
    i < k c b ∨ j < k c (!b) := by
  by_cases h₁ : i < k c b
  · exact Or.inl h₁
  by_cases h₂ : j < k c (!b)
  · exact Or.inr h₂
  exact False.elim (hk.gap c b (hp.down h (by omega) (by omega)))

def markOf (s : Profile) (k : Cuts) (t : Cell) : Mark :=
  let c := t.1
  let i := t.2.1
  let j := t.2.2
  if i < k c false then (c,false,i,i+j-s c) else (c,true,j,i+j-s c)

def unpack (s : Profile) (k : Cuts) (P : Pair) : Quad :=
  (P \ core s).image (markOf s k)

theorem unpack_iff (hp : Ferrers P) (hk : Split P s k) :
    (c,b,i,j) ∈ unpack s k P ↔ i < k c b ∧ pt c b i (s c-i+j) ∈ P := by
  have hk' := hk.total c b
  constructor
  · intro h
    obtain ⟨⟨d,u,v⟩,he,hm⟩ := mem_image.mp h
    obtain ⟨hh,ho⟩ := mem_sdiff.mp he
    rw [core_mem] at ho
    have hstrip := outside_strip (c:=d) (b:=false) (i:=u) (j:=v) hp hk hh (by omega)
    simp only [Bool.not_false] at hstrip
    simp only [markOf] at hm
    split at hm
    · simp only [Prod.mk.injEq] at hm
      obtain ⟨hd,hb,hi,hj⟩ := hm
      subst c b i j
      have ht := hk.total d false
      rw [show s d-u+(u+v-s d) = v by omega]
      exact ⟨by omega,hh⟩
    · simp only [Prod.mk.injEq] at hm
      obtain ⟨hd,hb,hi,hj⟩ := hm
      subst c b i j
      have ht := hk.total d true
      rw [show s d-v+(u+v-s d) = u by omega]
      exact ⟨by omega,hh⟩
  · rintro ⟨hi,hp'⟩
    refine mem_image.mpr ⟨pt c b i (s c-i+j),
      mem_sdiff.mpr ⟨hp',by rw [pt_mem];omega⟩,?_⟩
    cases b <;> simp [markOf,pt] at hk' hi ⊢ <;> split_ifs <;> simp <;> omega

theorem unpack_young (hp : Ferrers P) (hk : Split P (profile P) k) :
    Young (unpack (profile P) k P) := by
  intro c b i j u v h hu hv
  rw [unpack_iff hp hk] at h ⊢
  have ht := hk.total c b
  exact ⟨by omega,push_cell hp (hk.gap c b) ht h.1 h.2 hu (by omega)⟩

theorem unpack_shape (hp : Ferrers P) (hk : Split P (profile P) k) :
    shape (profile P) (unpack (profile P) k P) = P := by
  apply Subset.antisymm
  · apply union_subset (core_sub hp)
    intro t ht
    obtain ⟨⟨c,b,i,j⟩,he,rfl⟩ := mem_image.mp ht
    rw [pt_at]
    exact ((unpack_iff hp hk).mp he).2
  · rintro ⟨c,i,j⟩ hh
    apply mem_union.mpr
    by_cases he : i+j < profile P c
    · exact Or.inl ((core_mem _ _ _ _).mpr he)
    right
    have ht := hk.total c false
    simp only [Bool.not_false] at ht
    rcases outside_strip (c:=c) (b:=false) (i:=i) (j:=j) hp hk hh (by omega) with hi|hj
    · have heq : profile P c-i+(i+j-profile P c) = j := by omega
      refine mem_image.mpr ⟨(c,false,i,i+j-profile P c),
        (unpack_iff hp hk).mpr ⟨hi,by rw [heq];exact hh⟩,?_⟩
      simp [atCell,heq]
    · simp only [Bool.not_false] at hj
      have heq : profile P c-j+(i+j-profile P c) = i := by omega
      refine mem_image.mpr ⟨(c,true,j,i+j-profile P c),
        (unpack_iff hp hk).mpr ⟨hj,by rw [heq];exact hh⟩,?_⟩
      simp [atCell,heq]

theorem unpack_label (hp : Ferrers P) (hfit : ∀ c, P.card ≤ bill (profile P) + profile P c) :
    ∃ X, Label P.card (corners (profile P)) (profile P) X ∧ shape (profile P) X = P := by
  obtain ⟨k,hk⟩ := find_cuts (core_sub hp) hfit
  have hx := unpack_young hp hk
  have he := unpack_shape hp hk
  have hf : ∀ c, (unpack (profile P) k P).card ≤ profile P c := by
    intro c
    have h := card_sdiff_add_card_eq_card (core_sub hp)
    rw [core_size] at h
    have := hfit c
    exact card_image_le.trans (by omega)
  refine ⟨_,⟨hx,hf,?_,rfl⟩,he⟩
  have hh := congrArg Finset.card he
  rw [shape,card_union_of_disjoint (separate _ _),core_size,extra_size _ hx hf] at hh
  exact hh

#print axioms unpack_label
end Stair

