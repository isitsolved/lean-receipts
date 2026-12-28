import CornerInsert

/-! Two-sided corner count via insertion and deletion. The difference
between four possible deletions and the actual number of excluded
permutations is bounded above by sixteen times (n-2)!. -/
open Finset Filter
noncomputable section
namespace Blockwise
namespace Adj

def side (n : ℕ) (b : Bool) : ℕ := if b then n else 0

theorem side_le (n : ℕ) (b : Bool) : side n b ≤ n := by unfold side; split <;> omega

theorem end_side (n : ℕ) (b : Bool) : side n b = 0 ∨ side n b = n := by
  unfold side; split <;> omega

theorem side_inj {n : ℕ} (hn : 0<n) {b c : Bool} (h : side n b=side n c) : b=c := by
  cases b <;> cases c <;> simp [side] at h ⊢ <;> omega

theorem side_surj {n x : ℕ} (h : x=0 ∨ x=n) : ∃ b, side n b=x := by
  rcases h with h|h
  · exact ⟨false,h.symm⟩
  · exact ⟨true,h.symm⟩

def growCorner {n : ℕ} (z : (Bool × Bool) × P n) : P (n+1) :=
  addAt z.2 (side_le n z.1.1) (side_le n z.1.2)

theorem grow_in_corners {n : ℕ} :
    (freeSet (n+1) \ cornersFree (n+1)) ⊆
      ((univ : Finset (Bool × Bool)) ×ˢ freeSet n).image growCorner := by
  intro σ h
  obtain ⟨hf,hn⟩ := mem_sdiff.mp h
  have he : ∃ x, x<n+1 ∧ (x=0 ∨ x=n) ∧ (val σ x=0 ∨ val σ x=n) := by
    by_contra! hh
    apply hn
    apply (safe_iff _).mpr
    refine ⟨hf,?_⟩
    intro x hx h'
    specialize hh x hx (by omega)
    omega
  obtain ⟨x,hx,hx',hy⟩ := he
  obtain ⟨a,ha⟩ := side_surj hx'
  obtain ⟨b,hb⟩ := side_surj hy
  subst x
  let π := dropAt σ (side_le n a)
  have heq : addAt π (side_le n a) (side_le n b) = σ := by
    have he := add_drop σ (side_le n a)
    apply val_ext
    intro i hi
    have hl := congrArg (fun τ => val τ i) he
    dsimp only at hl
    rw [val_addAt _ _ _ hi] at hl ⊢
    rw [hb]
    exact hl
  have hp : π ∈ freeSet n :=
    free_before π (side_le n a) (side_le n b) (end_side _ _) (end_side _ _) (by rwa [heq])
  exact mem_image.mpr ⟨((a,b),π),mem_product.mpr ⟨mem_univ _,hp⟩,heq⟩

theorem grow_out_corners {n : ℕ} :
    ((univ : Finset (Bool × Bool)) ×ˢ cornersFree n).image growCorner ⊆
      (freeSet (n+1) \ cornersFree (n+1)) := by
  intro σ h
  obtain ⟨⟨⟨a,b⟩,π⟩,hm,rfl⟩ := mem_image.mp h
  have hp : π ∈ cornersFree n := (mem_product.mp hm).2
  have hj := side_le n a
  have hr := side_le n b
  have hx := end_side n a
  have hy := end_side n b
  apply Finset.mem_sdiff.mpr
  refine ⟨free_after π hj hr hx hy hp,?_⟩
  intro hh
  have hc := (safe_iff _).mp hh |>.2 (side n a) (by omega) (by omega)
  change val (addAt π hj hr) (side n a) ≠ 0 ∧ val (addAt π hj hr) (side n a)+1 ≠ n+1 at hc
  rw [val_add_here] at hc
  omega

theorem grow_injective {n : ℕ} (hn : 0<n) :
    Set.InjOn (growCorner (n:=n)) ↑((univ : Finset (Bool × Bool)) ×ˢ cornersFree n : Finset ((Bool × Bool) × P n)) := by
  rintro ⟨⟨a,b⟩,π⟩ hm ⟨⟨c,d⟩,τ⟩ _ h
  have hp : π ∈ cornersFree n := (mem_product.mp hm).2
  change addAt π (side_le n a) (side_le n b) = addAt τ (side_le n c) (side_le n d) at h
  have hv : val (addAt π (side_le n a) (side_le n b)) (side n c) = side n d := by
    rw [h,val_add_here]
  have hj := unique_corner π (side_le n a) (side_le n b)
    hp (end_side n c) (by rw [hv]; exact end_side _ _)
  have he := side_inj hn hj
  subst c
  rw [val_add_here] at hv
  have he' := side_inj hn hv
  subst d
  have hπτ := congrArg (fun σ => dropAt σ (side_le n a)) h
  dsimp only at hπτ
  rw [drop_add,drop_add] at hπτ
  rw [hπτ]

theorem corner_bounds {n : ℕ} (hn : 0<n) :
    4*(cornersFree n).card ≤ (freeSet (n+1)).card - (cornersFree (n+1)).card ∧
    (freeSet (n+1)).card - (cornersFree (n+1)).card ≤ 4*(freeSet n).card := by
  have hsub : cornersFree (n+1) ⊆ freeSet (n+1) := filter_subset _ _
  have hl := card_le_card (grow_out_corners (n:=n))
  have hu := (card_le_card (grow_in_corners (n:=n))).trans card_image_le
  rw [card_image_of_injOn (grow_injective hn),card_product,card_sdiff_of_subset hsub] at hl
  rw [card_product,card_sdiff_of_subset hsub] at hu
  simpa [Fintype.card_prod] using And.intro hl hu

end Adj

theorem cornersEstimate :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      |((cornersFree n).card:ℝ) -
        (((freeSet n).card:ℝ) - 4*((freeSet (n-1)).card:ℝ))| ≤
        C*((n-2).factorial:ℝ) := by
  refine ⟨16,?_⟩
  filter_upwards [eventually_ge_atTop 3] with n hn
  have h₁ := Adj.corner_bounds (n:=n-1) (by omega)
  have h₂ := (Adj.corner_bounds (n:=n-2) (by omega)).2
  rw [Nat.sub_add_cancel (by omega : 1≤n)] at h₁
  rw [show n-2+1=n-1 by omega] at h₂
  have h₃ : (freeSet (n-2)).card ≤ (n-2).factorial := by
    simpa [P,Fintype.card_perm] using (card_le_univ (freeSet (n-2)))
  have h₄ : (cornersFree n).card ≤ (freeSet n).card := card_le_card (filter_subset _ _)
  have hl : (freeSet n).card ≤ (cornersFree n).card + 4*(freeSet (n-1)).card := by omega
  have hu : (cornersFree n).card + 4*(freeSet (n-1)).card ≤
      (freeSet n).card + 16*(n-2).factorial := by omega
  have hl' : ((freeSet n).card:ℝ) ≤ (cornersFree n).card + 4*((freeSet (n-1)).card:ℝ) :=
    by exact_mod_cast hl
  have hu' : ((cornersFree n).card:ℝ) + 4*((freeSet (n-1)).card:ℝ) ≤
      (freeSet n).card + 16*((n-2).factorial:ℝ) := by exact_mod_cast hu
  rw [abs_of_nonneg (by linarith only [hl'])]
  linarith only [hu']

end Blockwise
end
#print axioms Blockwise.cornersEstimate

