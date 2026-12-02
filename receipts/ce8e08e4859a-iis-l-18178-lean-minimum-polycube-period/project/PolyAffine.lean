import PolyMinimum

namespace CubeCells
noncomputable section
open Classical

/-- Orbit of a cell under all affine cubical symmetries, allowing both
reflections and rotations, with unrestricted center. -/
def affineClass (S : Finset Pt) (x : Pt) : Finset Pt := S.filter (AffineEquivalent S x)

def affineCount (S : Finset Pt) : ℕ := (S.image (affineClass S)).card

theorem count_affine {S : Finset Pt} (hs : S.Nonempty) :
    nclasses (centered S) = affineCount S := by
  let move := fun z : Pt => z-bary S
  have inj : Function.Injective move := fun _ _ h => sub_left_inj.mp h
  have hclass (x : Pt) (hx : x∈S) :
      cellClass (centered S) (move x) = (affineClass S x).image move := by
    ext w
    constructor
    · intro hw
      obtain ⟨g,hg,he⟩ := mem_class.mp hw
      have hw' : w∈centered S := he ▸ hg _ (Finset.mem_image_of_mem _ hx)
      obtain ⟨y,hy,hy'⟩ := Finset.mem_image.mp hw'
      refine Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,?_⟩,hy'⟩
      apply (affine_iff_class hs x y).mpr
      rwa [hy']
    · rintro h
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      exact (affine_iff_class hs x y).mp (Finset.mem_filter.mp hy).2
  have he : classes (centered S)=(S.image (affineClass S)).image (Finset.image move) := by
    unfold classes centered
    rw [Finset.image_image,Finset.image_image]
    exact Finset.image_congr (fun x hx => hclass x hx)
  rw [nclasses,he,Finset.card_image_of_injective _ (Finset.image_injective inj)]
  rfl

/-- Source specification of the minimized orbit count, in terms of ordinary
affine symmetries of the polycube. -/
theorem minimum_spec (n : ℕ) :
    (∃ S : Finset Pt, Polycube S ∧ S.card=n+1 ∧ affineCount S=minimumClasses (n+1)) ∧
    (∀ S : Finset Pt, Polycube S → S.card=n+1 → minimumClasses (n+1) ≤ affineCount S) := by
  constructor
  · obtain ⟨S,hp,hc,he⟩ := reflects_minimum n
    have sn : S.Nonempty := by obtain ⟨x,hx,_⟩ := hp; exact ⟨x,hx⟩
    exact ⟨S,hp,hc,(count_affine sn).symm.trans he⟩
  · intro S hp hc
    have sn : S.Nonempty := by obtain ⟨x,hx,_⟩ := hp; exact ⟨x,hx⟩
    exact minimum_le ⟨S,hp,hc,count_affine sn⟩

end
end CubeCells
