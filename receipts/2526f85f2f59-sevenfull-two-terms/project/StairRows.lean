import StairHeight

namespace Stair
open Finset
set_option maxHeartbeats 3800000

variable {X Y : Quad} {u v : Key} {i j n : ℕ}

def shiftBit (u : Key) (a : Pigment) (j : ℕ) := if a=u.1 ∧ j≤u.2 then 1 else 0

def pushRow (u : Key) (t : Mark) :=
  tile (t.1,t.2.1) (t.2.2.1 + shiftBit u (t.1,t.2.1) t.2.2.2) t.2.2.2

def popRow (u : Key) (t : Mark) :=
  tile (t.1,t.2.1) (t.2.2.1 - shiftBit u (t.1,t.2.1) t.2.2.2) t.2.2.2

def topRow (u : Key) := (range (u.2+1)).image (fun j => tile u.1 0 j)
def adjoin (X : Quad) (u : Key) := X.image (pushRow u) ∪ topRow u
def strip (X : Quad) (u : Key) := (X \ topRow u).image (popRow u)

theorem top_iff (a : Pigment) (i j : ℕ) :
    tile a i j ∈ topRow u ↔ i < shiftBit u a j := by
  simp only [topRow,mem_image,mem_range,tile_inj,shiftBit]
  constructor
  · rintro ⟨l,hl,rfl,rfl,rfl⟩
    simp [show l≤u.2 by omega]
  · split
    · next h =>
      intro hi
      exact ⟨j,by omega,h.1.symm,by omega,rfl⟩
    · omega

theorem adjoin_size (X : Quad) (u : Key) : (adjoin X u).card = X.card + (u.2+1) := by
  have hi : Function.Injective (pushRow u) := by
    rintro ⟨a,b,i,j⟩ ⟨c,d,l,m⟩ e
    have h := tile_inj.mp e
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨⟨rfl,rfl⟩,e,rfl⟩ := h
    exact ⟨rfl,rfl,Nat.add_right_cancel e,rfl⟩
  have hd : Disjoint (X.image (pushRow u)) (topRow u) := by
    apply disjoint_left.mpr
    intro t ht hs
    obtain ⟨t,_,rfl⟩ := mem_image.mp ht
    rw [pushRow,top_iff] at hs
    omega
  rw [adjoin,card_union_of_disjoint hd,card_image_of_injective _ hi,topRow,
    card_image_of_injective _ (fun _ _ h => (tile_inj.mp h).2.2),card_range]

theorem adjoin_mem (h : Young X) (a : Pigment) (i j : ℕ) :
    tile a i j ∈ adjoin X u ↔ i < height X a j + shiftBit u a j := by
  rw [adjoin,mem_union,top_iff]
  constructor
  · rintro (hm|ht)
    · obtain ⟨⟨c,b,k,l⟩,hk,he⟩ := mem_image.mp hm
      obtain ⟨ha,hi,hj⟩ := tile_inj.mp he
      change (c,b)=a at ha
      change l=j at hj
      subst a j
      have hh := (height_iff h (c,b) k l).mp hk
      simp only at hi
      omega
    · omega
  intro hi
  by_cases hl : i < shiftBit u a j
  · exact Or.inr hl
  left
  refine mem_image.mpr ⟨tile a (i-shiftBit u a j) j,(height_iff h _ _ _).mpr (by omega),?_⟩
  change tile a (i-shiftBit u a j+shiftBit u a j) j = _
  rw [Nat.sub_add_cancel (by omega)]

theorem strip_mem (h : Young X) (a : Pigment) (i j : ℕ) :
    tile a i j ∈ strip X u ↔ i + shiftBit u a j < height X a j := by
  constructor
  · intro hm
    obtain ⟨⟨c,b,k,l⟩,hk,he⟩ := mem_image.mp hm
    obtain ⟨ha,hi,hj⟩ := tile_inj.mp he
    change (c,b)=a at ha
    change l=j at hj
    subst a j
    have h' : tile (c,b) k l ∈ X \ topRow u := hk
    rw [mem_sdiff,height_iff h,top_iff] at h'
    simp only at hi
    omega
  intro hi
  refine mem_image.mpr ⟨tile a (i+shiftBit u a j) j,?_,?_⟩
  · rw [mem_sdiff,height_iff h,top_iff]
    exact ⟨hi,by omega⟩
  · change tile a (i+shiftBit u a j-shiftBit u a j) j = _
    rw [Nat.add_sub_cancel]

theorem adjoin_young (h : Young X) (u : Key) : Young (adjoin X u) := by
  intro c b i j k l hh hk hl
  change tile (c,b) i j ∈ adjoin X u at hh
  change tile (c,b) k l ∈ adjoin X u
  rw [adjoin_mem h] at hh ⊢
  have hm := height_mono h (c,b) hl
  by_cases he : (c,b)=u.1
  · simp [shiftBit,he] at hh hm ⊢
    split_ifs at hh ⊢ <;> omega
  · simp [shiftBit,he] at hh ⊢
    omega

theorem strip_young (h : Young X) (hu : u ∈ support X) : Young (strip X u) := by
  intro c b i j k l hh hk hl
  change tile (c,b) i j ∈ strip X u at hh
  change tile (c,b) k l ∈ strip X u
  rw [strip_mem h] at hh ⊢
  have hm := height_mono h (c,b) hl
  by_cases ha : (c,b)=u.1
  · rw [ha] at hh hm ⊢
    rw [key_mem h] at hu
    simp only [shiftBit,true_and] at hh ⊢
    by_cases hp : l≤u.2 ∧ u.2<j
    · have := height_mono h u.1 hp.1
      have := height_mono h u.1 (show u.2+1≤j from hp.2)
      split_ifs at hh ⊢ <;> omega
    split_ifs at hh ⊢ <;> omega
  · simp only [shiftBit,ha,false_and,if_false] at hh ⊢
    omega

theorem height_adjoin (h : Young X) (u : Key) (a : Pigment) (j : ℕ) :
    height (adjoin X u) a j = height X a j + shiftBit u a j := by
  have hh (k) : k < height (adjoin X u) a j ↔ k < height X a j + shiftBit u a j := by
    rw [←height_iff (adjoin_young h u),adjoin_mem h]
  have := hh (height (adjoin X u) a j)
  have := hh (height X a j + shiftBit u a j)
  omega

theorem support_adjoin (h : Young X) (u : Key) :
    support (adjoin X u) = insert u (support X) := by
  ext ⟨a,j⟩
  rw [key_mem (adjoin_young h u),height_adjoin h,height_adjoin h,mem_insert,key_mem h]
  obtain ⟨b,k⟩ := u
  have := height_mono h a (show j≤j+1 by omega)
  by_cases e : a=b
  · subst b
    simp [shiftBit]
    split_ifs <;> omega
  · simp [shiftBit,e]

theorem strip_adjoin (h : Young X) (u : Key) : strip (adjoin X u) u = X := by
  ext ⟨c,b,i,j⟩
  change tile (c,b) i j ∈ strip (adjoin X u) u ↔ tile (c,b) i j ∈ X
  rw [strip_mem (adjoin_young h u),height_adjoin h,height_iff h]
  omega

theorem adjoin_strip (h : Young X) (hu : u ∈ support X) : adjoin (strip X u) u = X := by
  ext ⟨c,b,i,j⟩
  change tile (c,b) i j ∈ adjoin (strip X u) u ↔ tile (c,b) i j ∈ X
  rw [adjoin_mem (strip_young h hu),height_iff h]
  by_cases hi : i < shiftBit u (c,b) j
  · unfold shiftBit at hi
    split at hi
    · next he =>
      rw [he.1]
      rw [key_mem h] at hu
      have := height_mono h u.1 he.2
      simp [shiftBit,he.2]
      omega
    · omega
  · have h' := (height_iff (strip_young h hu) (c,b) (i-shiftBit u (c,b) j) j).symm.trans
      (strip_mem h (c,b) _ j)
    rw [Nat.sub_add_cancel (by omega)] at h'
    omega

#print axioms adjoin_strip
#print axioms support_adjoin
end Stair

