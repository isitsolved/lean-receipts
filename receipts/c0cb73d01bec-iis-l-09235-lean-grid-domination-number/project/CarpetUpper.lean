import CarpetGeometry

namespace Carpet

/-- A surviving block away from the northeast corner has a neighbor towards
that corner. The only child for which this cannot be decided within the same
3-by-3 block is the northeast child; there the induction hypothesis applies. -/
theorem north_east (k : ℕ) (x y : ℤ) (h : (x,y) ∈ blocks k) :
    (x=0 ∧ y=(3:ℤ)^k-1) ∨ (x-1,y) ∈ blocks k ∨ (x,y+1) ∈ blocks k := by
  induction k generalizing x y with
  | zero => simp [blocks] at h; left; simp [h.1,h.2]
  | succ k ih =>
    obtain ⟨hp,hc⟩ := (mem_blocks_succ_iff k x y).1 h
    rw [mem_blocks_succ_iff,mem_blocks_succ_iff,pow_succ]
    by_cases corner : x%3=0 ∧ y%3=2
    · rcases ih (x/3) (y/3) hp with h₀ | hN | hE
      · left; omega
      · right; left; constructor
        · convert hN using 2; omega
        · omega
      · right; right; constructor
        · convert hE using 2; omega
        · omega
    · right
      by_cases north : x%3≠0 ∧ ¬ ((x-1)%3=1 ∧ y%3=1)
      · left; refine ⟨?_,north.2⟩
        convert hp using 2; omega
      · right; constructor
        · convert hp using 2; omega
        · omega

theorem south_west (k : ℕ) (x y : ℤ) (h : (x,y) ∈ blocks k) :
    (x=(3:ℤ)^k-1 ∧ y=0) ∨ (x+1,y) ∈ blocks k ∨ (x,y-1) ∈ blocks k := by
  induction k generalizing x y with
  | zero => simp [blocks] at h; left; simp [h.1,h.2]
  | succ k ih =>
    obtain ⟨hp,hc⟩ := (mem_blocks_succ_iff k x y).1 h
    rw [mem_blocks_succ_iff,mem_blocks_succ_iff,pow_succ]
    by_cases corner : x%3=2 ∧ y%3=0
    · rcases ih (x/3) (y/3) hp with h₀ | hS | hW
      · left; omega
      · right; left; constructor
        · convert hS using 2; omega
        · omega
      · right; right; constructor
        · convert hW using 2; omega
        · omega
    · right
      by_cases south : x%3≠2 ∧ ¬ ((x+1)%3=1 ∧ y%3=1)
      · left; refine ⟨?_,south.2⟩
        convert hp using 2; omega
      · right; constructor
        · convert hp using 2; omega
        · omega

private def digits : Finset Block :=
  ((Finset.Icc (0 : ℤ) 2 ×ˢ Finset.Icc (0 : ℤ) 2).erase (1,1))

private def child (b d : Block) : Block := (3*b.1+d.1, 3*b.2+d.2)

theorem blocks_card (k : ℕ) : (blocks k).card = 8^k := by
  induction k with
  | zero => simp [blocks]
  | succ k ih =>
    change ((blocks k).biUnion fun b => digits.image (child b)).card = _
    have hinj (b : Block) : Function.Injective (child b) := by
      rintro ⟨i,j⟩ ⟨i',j'⟩ h
      simp [child] at h ⊢; exact h
    have hdis : (blocks k).toSet.PairwiseDisjoint (fun b => digits.image (child b)) := by
      intro b hb c hc hne
      apply Finset.disjoint_left.mpr
      intro z hz hw
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨d,hd,eq⟩ := Finset.mem_image.mp hw
      have hA := (Finset.mem_product.mp (Finset.mem_erase.mp ha).2)
      have hD := (Finset.mem_product.mp (Finset.mem_erase.mp hd).2)
      simp only [Finset.mem_Icc] at hA hD
      simp only [child, Prod.mk.injEq] at eq
      exact hne (Prod.ext (by omega) (by omega))
    have hd : digits.card=8 := by decide +kernel
    rw [Finset.card_biUnion hdis]
    simp [Finset.card_image_of_injective _ (hinj _), hd, ih, pow_succ]

/-- Select the northwest and southeast corners in every macro-cell, together
with the northeast and southwest corners of the entire carpet. -/
theorem upper (k : ℕ) : ∃ D : Finset Vertex,
    Dominates (blocks k) D ∧ D.card ≤ 2*(blocks k).card+2 := by
  let NE : Block := (0,(3:ℤ)^k-1)
  let SW : Block := ((3:ℤ)^k-1,0)
  let choices : Finset Loc := {.corner 0,.corner 2}
  let extra : Finset Vertex := {(NE,.corner 1),(SW,.corner 3)}
  let D := (blocks k ×ˢ choices) ∪ extra
  have hN : NE ∈ blocks k := by
    have := edge_mem k 1 0 (by omega) (by positivity)
    simpa [edge,NE] using this
  have hS : SW ∈ blocks k := by
    have := edge_mem k 3 0 (by omega) (by positivity)
    simpa [edge,SW] using this
  have regular (b : Block) (h : b ∈ blocks k) (s : Dir) (hs : s=0 ∨ s=2) :
      (b,Loc.corner s) ∈ D := by
    apply Finset.mem_union_left; apply Finset.mem_product.mpr; refine ⟨h,?_⟩
    rcases hs with rfl|rfl <;> simp [choices]
  have ne_special : (NE,Loc.corner 1) ∈ D := Finset.mem_union_right _ (by simp [extra])
  have sw_special : (SW,Loc.corner 3) ∈ D := Finset.mem_union_right _ (by simp [extra])
  refine ⟨D,⟨?_,?_⟩,?_⟩
  · intro v hv
    rcases Finset.mem_union.mp hv with h|h
    · exact (Finset.mem_product.mp h).1
    · simp only [extra,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl
      · exact hN
      · exact hS
  · rintro ⟨x,y⟩ hb l
    have witness {w : Vertex} (h₁ : w ∈ closed ((x,y),l)) (h₂ : w ∈ D) :
        (closed ((x,y),l) ∩ D).Nonempty := ⟨w,Finset.mem_inter.mpr ⟨h₁,h₂⟩⟩
    cases l with
    | mid s =>
      fin_cases s
      · exact witness (by simp [closed]) (regular _ hb 0 (Or.inl rfl))
      · exact witness (by simp [closed]) (regular _ hb 2 (Or.inr rfl))
      · exact witness (by simp [closed]) (regular _ hb 2 (Or.inr rfl))
      · exact witness (by simp [closed]) (regular _ hb 0 (Or.inl rfl))
    | corner s =>
      fin_cases s
      · exact witness (by simp [closed]) (regular _ hb 0 (Or.inl rfl))
      · rcases north_east k x y hb with ⟨rfl,rfl⟩ | h | h
        · exact witness (by simp [NE,closed]) ne_special
        · exact witness (by simp [closed,nbr]) (regular _ h 2 (Or.inr rfl))
        · exact witness (by simp [closed,nbr]) (regular _ h 0 (Or.inl rfl))
      · exact witness (by simp [closed]) (regular _ hb 2 (Or.inr rfl))
      · rcases south_west k x y hb with ⟨rfl,rfl⟩ | h | h
        · exact witness (by simp [SW,closed]) sw_special
        · exact witness (by simp [closed,nbr]) (regular _ h 0 (Or.inl rfl))
        · exact witness (by simp [closed,nbr]) (regular _ h 2 (Or.inr rfl))
  · have c : choices.card=2 := by decide +kernel
    have e : extra.card≤2 := by
      change (insert (NE,Loc.corner 1) ({(SW,Loc.corner 3)} : Finset Vertex)).card≤2
      exact (Finset.card_insert_le _ _).trans (by simp)
    have h := Finset.card_union_le (blocks k ×ˢ choices) extra
    rw [Finset.card_product,c] at h
    dsimp only [D]; omega

#print axioms upper
end Carpet
