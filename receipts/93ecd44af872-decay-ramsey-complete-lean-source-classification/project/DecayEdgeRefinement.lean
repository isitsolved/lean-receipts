import Mathlib.Tactic

namespace DecayEdgeRefinement

/-- Slots assigned to a provisional color. The second coordinate numbers the
allowed edges of an actual color starting at zero. -/
def slots (pool : Finset ℕ) (cap : ℕ → ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  pool.sigma fun i => Finset.range (cap i)

theorem assign_one {α : Type*} [DecidableEq α] (s : Finset α) (pool : Finset ℕ)
    (cap : ℕ → ℕ) (enough : s.card ≤ ∑ i ∈ pool, cap i) :
    ∃ f : α → ℕ × ℕ, Set.InjOn f (s : Set α) ∧
      ∀ x ∈ s, (f x).1 ∈ pool ∧ (f x).2 < cap (f x).1 := by
  classical
  have count : Fintype.card (↥s) ≤ Fintype.card (↥(slots pool cap)) := by
    simpa [slots, Finset.card_sigma] using enough
  let emb := (Function.Embedding.nonempty_of_card_le count).some
  let f (x : α) : ℕ × ℕ :=
    if h : x ∈ s then ((emb ⟨x,h⟩).val.1, (emb ⟨x,h⟩).val.2) else (0,0)
  refine ⟨f, ?_, ?_⟩
  · intro x hx y hy hxy
    change x ∈ s at hx
    change y ∈ s at hy
    have eqv : (emb ⟨x,hx⟩).val = (emb ⟨y,hy⟩).val := by
      have hp := congrArg (fun v : ℕ × ℕ => (⟨v.1,v.2⟩ : Σ _ : ℕ, ℕ)) hxy
      simpa [f, hx, hy] using hp
    exact congrArg Subtype.val (emb.injective (Subtype.ext eqv))
  · intro x hx
    have hm := Finset.mem_sigma.mp (emb ⟨x,hx⟩).property
    simpa [f, hx] using hm

/-- Split a coloring of any finite edge set across disjoint palettes. This
produces actual color labels and proves every finite integer cap. -/
theorem recolor {α : Type*} [DecidableEq α] (E : Finset α) (c : α → ℕ)
    (A : ℕ → Finset ℕ) (cap : ℕ → ℕ)
    (dis : ∀ j h, j ≠ h → Disjoint (A j) (A h))
    (enough : ∀ j, (E.filter (fun e => c e = j)).card ≤ ∑ i ∈ A j, cap i) :
    ∃ c' : α → ℕ, (∀ e ∈ E, c' e ∈ A (c e)) ∧
      (∀ i, (E.filter (fun e => c' e = i)).card ≤ cap i) ∧
      ∀ x ∈ E, ∀ y ∈ E, c' x = c' y → c x = c y := by
  classical
  choose F hinj hmem using
    fun j => assign_one (E.filter fun e => c e = j) (A j) cap (enough j)
  let pos (e : α) := F (c e) e
  have hm : ∀ e ∈ E, (pos e).1 ∈ A (c e) ∧ (pos e).2 < cap (pos e).1 :=
    fun e he => hmem (c e) e (Finset.mem_filter.mpr ⟨he,rfl⟩)
  have parent : ∀ x ∈ E, ∀ y ∈ E, (pos x).1 = (pos y).1 → c x = c y := by
    intro x hx y hy hxy
    by_contra ne
    exact Finset.disjoint_left.mp (dis _ _ ne) (hm x hx).1 (hxy ▸ (hm y hy).1)
  refine ⟨fun e => (pos e).1, fun e he => (hm e he).1, ?_, parent⟩
  intro i
  calc
    (E.filter (fun e => (pos e).1 = i)).card ≤ (Finset.range (cap i)).card := by
      apply Finset.card_le_card_of_injOn (fun e => (pos e).2)
      · intro e he
        obtain ⟨he, hi⟩ := Finset.mem_filter.mp he
        exact Finset.mem_range.mpr (hi ▸ (hm e he).2)
      · intro x hx y hy hxy
        obtain ⟨hx, hi⟩ := Finset.mem_filter.mp hx
        obtain ⟨hy, hj⟩ := Finset.mem_filter.mp hy
        have heq := hi.trans hj.symm
        have hc := parent x hx y hy heq
        have both := Prod.ext heq hxy
        change F (c x) x = F (c y) y at both
        rw [← hc] at both
        exact hinj (c x) (Finset.mem_filter.mpr ⟨hx,rfl⟩)
          (Finset.mem_filter.mpr ⟨hy,hc.symm⟩) both
    _ = cap i := Finset.card_range _

end DecayEdgeRefinement
