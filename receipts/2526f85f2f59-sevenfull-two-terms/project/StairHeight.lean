import StairCount
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators

namespace Stair
open Finset
set_option maxHeartbeats 3500000

abbrev Pigment := Bool × Bool
abbrev Key := Pigment × ℕ
abbrev Four (n : ℕ) := {X : Quad // Young X ∧ X.card=n}
variable {X Y : Quad} {a : Pigment} {i j n : ℕ} {u v : Key}

def tile (a : Pigment) (i j : ℕ) : Mark := (a.1,a.2,i,j)

theorem tile_inj {a b : Pigment} {i j k l : ℕ} :
    tile a i j = tile b k l ↔ a=b ∧ i=k ∧ j=l := by
  simp only [tile,Prod.ext_iff];tauto

theorem Young.close (h : Young X) {k l : ℕ} (he : tile a i j ∈ X)
    (hk : k ≤ i) (hl : l ≤ j) : tile a k l ∈ X := h _ _ _ _ _ _ he hk hl

theorem col_bound (h : Young X) (he : tile a i j ∈ X) : j < X.card := by
  let f := fun k => tile a 0 k
  have hi : Function.Injective f := fun _ _ e => (tile_inj.mp e).2.2
  have hs : (range (j+1)).image f ⊆ X := by
    intro t ht
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
    exact h.close he (by omega) (by rw [mem_range] at hk;omega)
  have h' := card_le_card hs
  rw [card_image_of_injective _ hi,card_range] at h'
  exact h'

instance fourFinite (n : ℕ) : Finite (Four n) := by
  let U : Quad := univ ×ˢ univ ×ˢ range n ×ˢ range n
  have hf (x : Four n) : x.val ∈ U.powerset := by
    apply mem_powerset.mpr
    rintro ⟨c,b,i,j⟩ ht
    have hi := width x.property.1 ht
    have hj := col_bound (a:=(c,b)) (i:=i) (j:=j) x.property.1 ht
    rw [x.property.2] at hi hj
    simp [U,hi,hj]
  let f := fun x : Four n => (⟨x.val,hf x⟩ : ↥U.powerset)
  exact Finite.of_injective f (fun x y he =>
    Subtype.ext (congrArg (fun t : ↥U.powerset => t.val) he))

noncomputable instance (n : ℕ) : Fintype (Four n) := Fintype.ofFinite _

def column (X : Quad) (a : Pigment) (j : ℕ) :=
  (X.filter (fun t => (t.1,t.2.1)=a ∧ t.2.2.2=j)).image (fun t => t.2.2.1)

def height (X : Quad) (a : Pigment) (j : ℕ) := (column X a j).card

theorem column_mem (X a i j) : i ∈ column X a j ↔ tile a i j ∈ X := by
  constructor
  · intro h
    obtain ⟨⟨c,b,k,l⟩,he,hi⟩ := mem_image.mp h
    obtain ⟨hx,ha,hj⟩ := mem_filter.mp he
    change (c,b)=a at ha
    change k=i at hi
    change l=j at hj
    subst a k l
    exact hx
  · intro h
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨h,rfl,rfl⟩,rfl⟩

theorem height_iff (h : Young X) (a : Pigment) (i j : ℕ) :
    tile a i j ∈ X ↔ i < height X a j := by
  have e : column X a j = range (height X a j) := by
    apply eq_of_subset_of_card_le _ (by rw [card_range];exact le_rfl)
    intro k hk
    rw [column_mem] at hk
    have hs : range (k+1) ⊆ column X a j := by
      intro r hr
      exact (column_mem _ _ _ _).mpr (h.close hk (by rw [mem_range] at hr;omega) (le_refl _))
    have hh := card_le_card hs
    rw [card_range] at hh
    exact mem_range.mpr hh
  rw [←column_mem,e,mem_range]

theorem height_mono (h : Young X) (a : Pigment) (hij : i≤j) :
    height X a j ≤ height X a i := by
  apply card_le_card
  intro k hk
  rw [column_mem] at hk ⊢
  exact h.close hk (le_refl _) hij

theorem height_ext (h : Young X) (h' : Young Y) (he : height X = height Y) : X=Y := by
  ext ⟨c,b,i,j⟩
  change tile (c,b) i j ∈ X ↔ tile (c,b) i j ∈ Y
  rw [height_iff h,height_iff h',he]

def keys (n : ℕ) : Finset Key := univ ×ˢ range n

def support (X : Quad) : Finset Key :=
  (keys X.card).filter (fun u => height X u.1 (u.2+1) < height X u.1 u.2)

theorem key_mem (h : Young X) (u : Key) : u ∈ support X ↔ height X u.1 (u.2+1)<height X u.1 u.2 := by
  constructor
  · exact fun hu => (mem_filter.mp hu).2
  · intro he
    have hh := (height_iff h u.1 0 u.2).mpr (by omega)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_range.mpr (col_bound h hh)⟩,he⟩

theorem support_empty (h : Young X) (he : support X = ∅) : X=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨c,b,i,j⟩ hx
  have hc : ∀ k, height X (c,b) k = height X (c,b) 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hn : ((c,b),k) ∉ support X := by rw [he];simp
      rw [key_mem h] at hn
      have hl := height_mono h (c,b) (show k ≤ k+1 by omega)
      simp only at hn
      omega
  have h₀ := (height_iff h (c,b) 0 0).mp (h.close (a:=(c,b)) (i:=i) (j:=j) hx (by omega) (by omega))
  have hh := (height_iff h (c,b) 0 X.card).mpr (by rw [hc];exact h₀)
  exact (lt_irrefl _ (col_bound h hh))

#print axioms height_iff
#print axioms support_empty
end Stair

