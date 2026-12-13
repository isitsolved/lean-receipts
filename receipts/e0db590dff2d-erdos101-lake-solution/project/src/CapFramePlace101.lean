import CapCenters101
import CapActualEscape101
import CapCoordinates101
/-!
# The actual algebraic frame meets the lattice interface
The only remaining mixed-test condition in these consequences is the
one for residue hyperplanes, not the condition for actual subspaces.
-/
namespace CapLattice101
open CapVal101 Matrix CapBits101 CapRef101 CapDensity101 CapCluster101
  CapChosen101 CapMajority101 CapQuad101 CapEscape101 CapAD101 CapEntry101 Filter
  CapFoot101 CapSquare101 CapRoutes101 CapChart101 CapCoordinates101
  CapGaugedRows101 CapSeedField101 CapCanvas101 CapAnchorForms101 CapProtect101
noncomputable section
open Classical
variable {k V I:Type} [Field k] {r:ℕ}
  {ν:Code} {L M:Ref→Prop} {d D q K g c m p₀:ℕ} {P:ℕ→Place k→Prop}
  {s:Site} {a b p u:Ref} {v:Place k} {F:Series V I ℝ} {tests:ℕ→Tests I}

theorem frame_distinct (Z:Frame k ν L M r) : DistinctDiagram L Z.X := by
  intro a ha b hb hab
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (Z.nonzero b hb)
  change Z.X b j≠0 at hj
  by_contra! h
  apply Z.sep a ha b hb hab (Z.X a j / Z.X b j)
  ext i
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hj]
  exact sub_eq_zero.mp (h i j)

/-- Nontriviality need not give a norm-one or uniformizer condition. -/
def ActivePlaces (P:ℕ→Place k→Prop) :=
  ∀l v,P l v → ∃a:k,a≠0 ∧ 0<v.ord a

variable [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k]

theorem frame_quiet (aff:PhysicalAffine ℝ Ref) (H:Sample ν L M d q K)
    (T:Model F tests ν L M) (Z:Frame k ν L M r) :
    Quiet ν L M d (SubTests Z.X) :=
  CapActualEscape101.quiet aff H (CapAtlasChosen101.supported H T) Z.sep Z.pairs

theorem frame_eligible (aff:PhysicalAffine ℝ Ref) (H:Sample ν L M d q K)
    (T:Model F tests ν L M) (Z:Frame k ν L M r)
    (few:Joint ν L M d (ResidueTests P Z.X)) (ha:ActivePlaces P) (hu:AlmostUnit P)
    (hp:M p) :
    ∃m p₀:ℕ,Eligible P Z.X ν L 2 (CapEscape101.c d q) m p₀ p := by
  let : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp Z.positive
  exact eligible H Z.nonzero (frame_distinct Z) (CapGaugedRows101.supported H.core Z.pairs)
    Z.full (frame_quiet aff H T Z) few ha hu hp 2

theorem frame_centers (aff:PhysicalAffine ℝ Ref) (H:Sample ν L M d q K)
    (T:Model F tests ν L M) (Z:Frame k ν L M r)
    (few:Joint ν L M d (ResidueTests P Z.X)) (ha:ActivePlaces P) (c p₀:ℕ) :
    ∃D₀ p₁:ℕ,∀D≥D₀,∀l≥p₁,∀v,P l v →
      ∃U:Matrix (Fin r) (Fin r) k,U.det≠0 ∧
        ∀r,Centered P Z.X ν L M c D p₀ r → SplitFour v (act U Z.X) (corner ν r) := by
  let : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp Z.positive
  exact uniform_centers H Z.nonzero (CapGaugedRows101.supported H.core Z.pairs)
    Z.full (frame_quiet aff H T Z) few ha c p₀

end
end CapLattice101
