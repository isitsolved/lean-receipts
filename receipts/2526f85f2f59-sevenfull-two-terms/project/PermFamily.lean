import PermLower
namespace Blockwise
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
variable {n j k : ℕ}
def family (size : n+1=j+k) (hk : 0<k) (S : Finset (P j)) (T : Finset (P k)) : Finset (P n) :=
  ((S ×ˢ (univ : Finset (Fin j))) ×ˢ T).image
    (fun p => blow size hk p.1.1 p.1.2 p.2)
def goodFamily (size : n+1=j+k) (hk : 0<k) := family size hk (simples j) (simples k)
variable (size : n+1=j+k) (hk : 0<k)
include size hk
theorem fam_mem {π : P n} (S : Finset (P j)) (T : Finset (P k)) : π ∈ family size hk S T ↔
    ∃ (σ : P j) (i : Fin j) (α : P k), σ ∈ S ∧ α ∈ T ∧ π = blow size hk σ i α := by
  constructor
  · intro h
    obtain ⟨⟨⟨σ,i⟩,α⟩,hp,rfl⟩ := mem_image.mp h
    exact ⟨σ,i,α,(mem_product.mp (mem_product.mp hp).1).1,(mem_product.mp hp).2,rfl⟩
  · rintro ⟨σ,i,α,hs,ht,rfl⟩
    exact mem_image.mpr ⟨((σ,i),α),mem_product.mpr ⟨mem_product.mpr ⟨hs,mem_univ _⟩,ht⟩,rfl⟩

theorem family_bound (S : Finset (P j)) (T : Finset (P k)) :
    (family size hk S T).card ≤ S.card * j * T.card := by
  unfold family
  exact card_image_le.trans_eq (by simp)

theorem goodFamily_card (hj : 4 ≤ j) (hk' : 4 ≤ k) :
    (goodFamily size hk).card = (simples j).card * j * (simples k).card := by
  unfold goodFamily family
  rw [card_image_of_injOn]
  · simp
  · rintro ⟨⟨σ,i⟩,α⟩ hx ⟨⟨τ,t⟩,β⟩ _ he
    obtain ⟨hs,ht⟩ := mem_product.mp hx
    obtain ⟨rfl,rfl,rfl⟩ := blow_inj size hk σ i α hj (by omega)
        (mem_simples.mp (mem_product.mp hs).1) (mem_simples.mp ht) τ t β he
    rfl

theorem goodFamily_sub (hj : 4 ≤ j) (hk' : 4 ≤ k) : goodFamily size hk ⊆ event n := by
  intro π h
  obtain ⟨σ,i,α,hs,ht,rfl⟩ := (fam_mem size hk _ _).mp h
  exact blow_event _ _ _ _ _ hj hk' (mem_simples.mp hs) (mem_simples.mp ht)

theorem goodFamily_disjoint {r s : ℕ} (size' : n+1=r+s) (hs : 0<s)
    (hj : 4 ≤ j) (hr : 4 ≤ r) (hs' : 4 ≤ s) (hne : k ≠ s) :
    Disjoint (goodFamily size hk) (goodFamily size' hs) := by
  apply disjoint_left.mpr
  intro π h1 h2
  obtain ⟨σ,i,α,hσ,hα,rfl⟩ := (fam_mem size hk _ _).mp h1
  obtain ⟨τ,t,β,_,_,he⟩ := (fam_mem size' hs _ _).mp h2
  have hb := blow_band size' hs τ t β
  rw [←he] at hb
  exact hne (unique_band size hk σ i α hj (mem_simples.mp hσ) (mem_simples.mp hα)
    (by omega) (by omega) (by omega) (by omega) hb).1.symm

end
end Blockwise
