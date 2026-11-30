import Mathlib

namespace RealCube
noncomputable section

@[reducible] def Point : ℕ → Type
  | 0 => Unit
  | d+1 => ℝ × Point d

instance pointDec : (d : ℕ) → DecidableEq (Point d)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | d+1 => @instDecidableEqProd ℝ (Point d) inferInstance (pointDec d)

def vertices : (d : ℕ) → ℝ → Point d → Finset (Point d)
  | 0, _, _ => {()}
  | d+1, h, a => ({a.1, a.1+h} : Finset ℝ) ×ˢ vertices d h a.2

def expansion (d : ℕ) (h : ℝ) (A : Finset (Point d)) : Finset (Point d) :=
  A.biUnion (vertices d h)

def levels {α : Type} (A : Finset (ℝ × α)) := A.image Prod.fst

def slice {α : Type} [DecidableEq α] (A : Finset (ℝ × α)) (x : ℝ) : Finset α :=
  (A.filter (fun p => p.1 = x)).image Prod.snd

@[simp] theorem mem_slice {α : Type} [DecidableEq α] {A : Finset (ℝ × α)} {t : ℝ} {x : α} :
    x ∈ slice A t ↔ (t,x) ∈ A := by
  constructor
  · intro h
    obtain ⟨⟨k,y⟩, hp, he⟩ := Finset.mem_image.mp h
    obtain ⟨hs,hk⟩ := Finset.mem_filter.mp hp
    change k = t at hk; change y = x at he
    subst k; subst y; exact hs
  · exact fun h => Finset.mem_image.mpr ⟨(t,x), Finset.mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem slice_card {α : Type} [DecidableEq α] (A : Finset (ℝ × α)) (t : ℝ) :
    (slice A t).card = (A.filter (fun p => p.1 = t)).card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb hs
  exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hs

theorem slices_total {α : Type} [DecidableEq α] (A : Finset (ℝ × α)) :
    ∑ t ∈ levels A, (slice A t).card = A.card := by
  simp_rw [slice_card]
  exact (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (fun x hx => Finset.mem_image_of_mem _ hx)).symm

theorem nonempty_slice {α : Type} [DecidableEq α] {A : Finset (ℝ × α)} {t : ℝ}
    (ht : t ∈ levels A) : (slice A t).Nonempty := by
  obtain ⟨⟨v,w⟩,hm,hv⟩ := Finset.mem_image.mp ht
  change v=t at hv
  subst t
  exact ⟨w,mem_slice.mpr hm⟩

theorem expansion_slice {d : ℕ} (A : Finset (Point (d+1))) (h t : ℝ) :
    expansion d h (slice A t) ⊆ slice (expansion (d+1) h A) t ∧
    expansion d h (slice A t) ⊆ slice (expansion (d+1) h A) (t+h) := by
  constructor <;> intro x hx <;> obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx <;>
    apply mem_slice.mpr <;> apply Finset.mem_biUnion.mpr <;>
    refine ⟨(t,p),mem_slice.mp hp,Finset.mem_product.mpr ⟨?_,hx⟩⟩ <;> simp

/-- Encode the ordinary cube family by distinct pairs of least vertex and positive side. -/
def supported (S : Finset (Point 4)) (C : Finset (Point 4 × ℝ)) : Prop :=
  ∀ c ∈ C, 0 < c.2 ∧ vertices 4 c.2 c.1 ⊆ S

def endpoint : Prop :=
  ∀ (S : Finset (Point 4)) (C : Finset (Point 4 × ℝ)),
    S.card ≤ 81 → supported S C → C.card ≤ 17

end
end RealCube
