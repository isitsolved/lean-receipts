import Mathlib

namespace CubeGrid

/-- Coordinate tuples, with the first coordinate displayed at each successor. -/
@[reducible] def Point : ℕ → Type
  | 0 => Unit
  | d+1 => ℕ × Point d

instance pointEq : (d : ℕ) → DecidableEq (Point d)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | d+1 => @instDecidableEqProd ℕ (Point d) inferInstance (pointEq d)

/-- The coordinate grid with entries from 0 through k-1. -/
def box : (d k : ℕ) → Finset (Point d)
  | 0, _ => {()}
  | d+1, k => ((Finset.range k) ×ˢ (box d k))

/-- All vertices of the cube with least vertex a and side h. -/
def vertices : (d h : ℕ) → Point d → Finset (Point d)
  | 0, _, _ => {()}
  | d+1, h, a => ({a.1, a.1+h} : Finset ℕ) ×ˢ (vertices d h a.2)

def anchors (S : Finset (Point 4)) (h : ℕ) : Finset (Point 4) :=
  (box 4 (4-h)).filter (fun a => vertices 4 h a ⊆ S)

def cubeCount (S : Finset (Point 4)) : ℕ :=
  (anchors S 1).card + (anchors S 2).card + (anchors S 3).card

def expansion (d : ℕ) (A : Finset (Point d)) : Finset (Point d) :=
  A.biUnion (vertices d 1)

theorem expansion_inside (S : Finset (Point 4)) (A : Finset (Point 4))
    (h : A ⊆ anchors S 1) : expansion 4 A ⊆ S := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := Finset.mem_biUnion.mp hx
  exact (Finset.mem_filter.mp (h ha)).2 hx

theorem box_card (d k : ℕ) : (box d k).card = k^d := by
  induction d with
  | zero => simp [box]
  | succ d ih =>
    change (((Finset.range k) ×ˢ (box d k))).card = k^(d+1)
    exact (Finset.card_product (Finset.range k) (box d k)).trans (by rw [Finset.card_range, ih, pow_succ, Nat.mul_comm])

def slice {α : Type} [DecidableEq α] (S : Finset (ℕ × α)) (i : ℕ) : Finset α :=
  (S.filter (fun p => p.1 = i)).image Prod.snd

@[simp] theorem mem_slice {α : Type} [DecidableEq α] {S : Finset (ℕ × α)} {i : ℕ} {x : α} :
    x ∈ slice S i ↔ (i,x) ∈ S := by
  constructor
  · intro h
    obtain ⟨⟨k,y⟩, hp, he⟩ := Finset.mem_image.mp h
    obtain ⟨hs,hk⟩ := Finset.mem_filter.mp hp
    change k = i at hk
    change y = x at he
    subst k; subst y; exact hs
  · intro h
    exact Finset.mem_image.mpr ⟨(i,x), Finset.mem_filter.mpr ⟨h,rfl⟩, rfl⟩

theorem slice_card {α : Type} [DecidableEq α] (S : Finset (ℕ × α)) (i : ℕ) :
    (slice S i).card = (S.filter (fun p => p.1 = i)).card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy h
  exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) h

theorem card_by_slices {α : Type} [DecidableEq α] (S : Finset (ℕ × α))
    (k : ℕ) (h : ∀ p ∈ S, p.1 < k) :
    ∑ i ∈ Finset.range k, (slice S i).card = S.card := by
  simp_rw [slice_card]
  exact (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (fun p hp => Finset.mem_range.mpr (h p hp))).symm

end CubeGrid
