import CapContrastGauge101
/-!
# Large and exceptional places on one frame
-/
namespace CapShortGauge101
open Classical CapLattice101 CapBits101 CapRef101 CapDensity101 CapCluster101
  CapChosen101 CapMajority101 CapQuad101 CapEscape101 CapAD101 CapEntry101 Filter
  CapFoot101 CapSquare101 CapRoutes101 CapChart101 CapCoordinates101
  CapGaugedRows101 CapSeedField101 CapCanvas101 CapAnchorForms101 CapProtect101
open CapVal101 (Place)
noncomputable section
variable {k V I:Type} [Field k] {r:ℕ}
  {ν:Code} {L M:Ref→Prop} {d D q K g c m b p₀:ℕ} {P:ℕ→Place k→Prop}
  {F:Series V I ℝ} {tests:ℕ→Tests I}

theorem marked_frame (H:Sample ν L M d q K) (Z:Frame k ν L M r) (D:ℕ) :
    Marked (B ν L d D) (quads ν L M d D) Z.X := by
  have rows := CapActualEscape101.rows H Z.sep Z.pairs D
  exact ⟨⟨rows.apart,fun _ he => (quad_props H.core he).1,
    fun _ he => (quad_props H.core he).2⟩,rows.line,B_nodup,quad_nodup H.core,
    sub_unique H.core (List.Sublist.refl _)⟩

/-- Supply of the finite exceptional set, separate sparse-contrast
estimates there, and a finite-set conclusion for bounded scalars. -/
def Exceptional {α ι:Type} (P:ℕ→Place k→Prop)
    (X:α→ι→k) (U:ℕ→List (Quad α)) :=
  ∀p₁:ℕ,∃Ω:Type,Finite Ω ∧ ∃ψ:Ω→k→ℝ,
    Northcott P p₁ ψ ∧ ∀i,SparseCosts X U (ψ i)

variable [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k]

theorem frame_coefficients (aff:PhysicalAffine ℝ Ref) (H:Sample ν L M d q K)
    (T:Model F tests ν L M) (Z:Frame k ν L M r)
    (few:Joint ν L M d (ResidueTests P Z.X)) (ha:ActivePlaces P)
    (exc:Exceptional P Z.X (quads ν L M d))
    (hb:0<b) (hr:∃ᶠ D:ℕ in atTop,∃S:Finset Ref,D*D ≤ b*S.card ∧
      ∀e∈S,Centered P Z.X ν L M c D p₀ e) :
    ∃A:Set k,A.Finite ∧ ∃ᶠ D:ℕ in atTop,∃G:List (Quad Ref),G.Sublist (quads ν L M d D) ∧
      (B ν L d D).length^2 ≤ (4*(K^2*b))*G.length ∧
      ∃σ:Ref→k,(∀a,σ a≠0) ∧ Coefficients Z.X G σ A := by
  obtain ⟨D₀,p₁,h₁⟩ := frame_centers aff H T Z few ha c p₀
  obtain ⟨Ω,hΩ,ψ,hn,hψ⟩ := exc p₁
  apply finite_coefficients hb hn hψ
  apply (hr.and_eventually (eventually_ge_atTop (max D₀ d))).mono
  rintro D ⟨⟨S,hs,hh⟩,hd⟩
  let G := centeredQuads P Z.X ν L M d c D p₀
  have hg : G.Sublist (quads ν L M d D) := centered_sub
  have hcard : S.card ≤ G.length := centered_length H.core hh
  have hlen : D^2≤b*G.length := by
    rw [sq]
    exact hs.trans (Nat.mul_le_mul_left _ hcard)
  refine ⟨G,hg,(marked_frame H Z D).sub hg,?_,hlen,?_⟩
  · have hbound := Nat.pow_le_pow_left (H.upper D (le_of_max_le_right hd)) 2
    rw [mul_pow] at hbound
    rw [Nat.mul_assoc]
    exact hbound.trans (Nat.mul_le_mul_left _ hlen)
  intro l hl v hv
  obtain ⟨U,hU,hsep⟩ := h₁ D (le_of_max_le_left hd) l hl v hv
  exact ⟨U,hU,centered_split H.core hsep⟩

end
end CapShortGauge101

