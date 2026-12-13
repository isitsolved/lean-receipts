import CapAugment101
/-!
# The terminal criterion for one recurrent algebraic frame

The arithmetic hypotheses are residue escape, nontrivial places, and
exceptional-place sparsity with a scalar finiteness criterion. No separate
additive or multiplicative labels theorem is assumed here.
-/
namespace CapTerminalGauge101
open Classical CapLattice101 CapBits101 CapRef101 CapDensity101 CapCluster101
  CapChosen101 CapMajority101 CapQuad101 CapEscape101 CapAD101 CapEntry101 Filter
  CapFoot101 CapSquare101 CapRoutes101 CapChart101 CapCoordinates101
  CapGaugedRows101 CapSeedField101 CapCanvas101 CapAnchorForms101 CapProtect101
  CapAugment101 CapShortGauge101
open CapVal101 (Place FrameGraph ThinLines XYZ)
noncomputable section
variable {k V I α ι:Type} [Field k] [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k]
  {r:ℕ} {ν:Code} {L M:Ref→Prop} {d D q K g c m b p₀:ℕ} {P:ℕ→Place k→Prop}
  {F:Series V I ℝ} {tests:ℕ→Tests I}


/-- Every fixed palette of all corrected coefficients occurs on only
a negligible set of marks, uniformly over all nonzero vertex scalings. -/
theorem palette (aff:PhysicalAffine ℝ α) {A:Set k} (hf:A.Finite) (J:ℕ) :
    ∃N:ℕ,∀{s:List α} {E G:List (Quad α)} {X:α→ι→k} {Y:α→XYZ→ℝ} {σ:α→k},
      N≤s.length → FrameGraph s E Y → ThinLines s Y → Rows s E X k →
      G.Sublist E → (∀a,σ a≠0) → Coefficients X G σ A → J*G.length<s.length^2 := by
  have hp : 0<(profiles hf).length := by simp [profiles]
  obtain ⟨N,_,bound⟩ := actual_mixed aff (J:=(J+1)*((profiles hf).length*256))
    (by positivity)
  let : Infinite k := Infinite.of_injective _ (algebraMap ℚ k).injective
  refine ⟨N,?_⟩
  intro s E G X Y σ hn real thin rows hg hσ hc
  obtain ⟨U,role,z,hu,hsz,hrow,hpop⟩ :=
    one_pattern rows hσ real.g.properE real.g.vertices hg hc hf
  have he := hu.trans hg
  have hsub : FrameGraph s U Y := real.restrict (List.Sublist.refl _) he
    (fun _ he' => real.g.vertices _ (he.subset he'))
  have hh := bound (algebraic_plane k) hn hsub thin hrow (LinearMap.snd k (ι→k) k)
  rw [←hpop,mul_assoc] at hh
  exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_succ J) hsz) hh

theorem terminal (aff:PhysicalAffine ℝ Ref) (H:Sample ν L M d q K)
    (T:Model F tests ν L M) (Z:Frame k ν L M r)
    (few:Joint ν L M d (ResidueTests P Z.X)) (ha:ActivePlaces P)
    (exc:Exceptional P Z.X (quads ν L M d))
    (hb:0<b) (hr:∃ᶠ D:ℕ in atTop,∃S:Finset Ref,D*D ≤ b*S.card ∧
      ∀e∈S,Centered P Z.X ν L M c D p₀ e) : False := by
  obtain ⟨A,hf,hg⟩ := frame_coefficients aff H T Z few ha exc hb hr
  obtain ⟨N,hn⟩ := palette (ι:=Fin r) aff hf (4*(K^2*b))
  obtain ⟨D,⟨G,hs,hd,σ,hσ,hc⟩,hN⟩ := (hg.and_eventually
    (CapActualEscape101.B_large H N)).exists
  obtain ⟨Y,real,thin,_⟩ := (CapAtlasChosen101.supported H T D).2.2 0
  have rows := CapActualEscape101.rows H Z.sep Z.pairs D
  exact (not_lt_of_ge hd) (hn hN real thin rows hs hσ hc)

theorem from_recurrence (aff:PhysicalAffine ℝ Ref) (H:Sample ν L M d q K)
    (T:Model F tests ν L M) (Z:Frame k ν L M r)
    (few:Joint ν L M d (ResidueTests P Z.X)) (ha:ActivePlaces P)
    (exc:Exceptional P Z.X (quads ν L M d))
    (hr:∃c p₀ b:ℕ,0<c ∧ 0<p₀ ∧ 0<b ∧ ∃ᶠ D:ℕ in atTop,∃S:Finset Ref,D*D ≤ b*S.card ∧
      ∀e∈S,Centered P Z.X ν L M c D p₀ e) : False := by
  obtain ⟨_,_,_,_,_,hb,hh⟩ := hr
  exact terminal aff H T Z few ha exc hb hh

end
end CapTerminalGauge101

