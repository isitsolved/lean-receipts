import CapJointRows101

namespace CapJoint101
open CapAD101 CapVal101 CapBoundedResidue101 CapJointRows101 CapAnchorForms101
open CapProject101 CapBits101 CapRef101 CapCluster101 CapChosen101 CapCanvas101
open CapQuad101 CapCoordinates101 CapLattice101 Filter Matrix CapProtect101
open CapSeedField101 CapEscape101 CapEntry101
open CapBoundedCone101 (Units first)
noncomputable section
open Classical
set_option autoImplicit false
variable {k V I : Type} [Field k] {ν : Code} {L M : Ref → Prop} {d D q K r : ℕ}
    {F : Series V I ℝ} {tests : ℕ → Tests I} {P:ℕ→Place k→Prop}

theorem eventually_units [CharZero k] (almost:AlmostUnit P) (N:ℕ) :
    ∀ᶠ p:ℕ in atTop, ∀v,P p v → Units (first v) N := by
  have ct (m:ℕ) : CapWide101.cnt k m=(m:k) := by
    induction m with
    | zero => simp [CapWide101.cnt_zero]
    | succ m ih => rw [CapWide101.cnt_succ,ih,Nat.cast_succ]
  have all : ∀ᶠ p:ℕ in atTop, ∀ n : Fin (N+1), 0<n.val → ∀ v,P p v → v.ord (n.val:k)=0 := by
    apply eventually_all.mpr
    intro n
    by_cases hn:0<n.val
    · exact (almost _ (Nat.cast_ne_zero.mpr hn.ne')).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (hn h).elim
  filter_upwards [all] with p h v hv n hn hl
  change ¬At v (CapWide101.cnt k n) 1
  rw [ct]
  intro h'
  have z := h'.resolve_left (Nat.cast_ne_zero.mpr hn.ne')
  have h₁ : v.ord (n:k)=0 := h ⟨n,by omega⟩ hn v hv
  omega

theorem joint [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k] [CharZero k] [Countable k]
    (aff : PhysicalAffine ℝ Ref) (H : Sample ν L M d q K)
    (T : Model F tests ν L M) (Z : Frame k ν L M r) (almost : AlmostUnit P) :
    Joint ν L M d (ResidueTests P Z.X) := by
  intro h
  have hk:=H.pos
  obtain ⟨N,U,small⟩ := CapBoundedResidue101.uniform k aff (J:=K^2*(h+1)) (by positivity)
  obtain ⟨D₀,hd⟩ := eventually_atTop.mp ((eventually_ge_atTop d).and (CapActualEscape101.B_large H N))
  obtain ⟨p₀,hp⟩ := eventually_atTop.mp (eventually_units almost U)
  refine ⟨D₀,p₀,?_⟩
  rintro D hD p hp' χ ⟨v,hv,R,f,det,prim,rfl⟩
  obtain ⟨lo,size⟩:=hd D hD
  obtain ⟨Y,real,thin,graphs⟩:=real_graphs H T D
  have rows:=transfer det (CapActualEscape101.rows H Z.sep Z.pairs D)
  exact CapActualEscape101.radius_bound H lo
    (small size real thin graphs rows (collinear rows real.g.properE)
      (noflat_act det (noflat H Z D)) (hp p hp' v hv) prim)

theorem joint_number [NumberField k] (aff : PhysicalAffine ℝ Ref)
    (H : Sample ν L M d q K) (T : Model F tests ν L M)
    (Z : Frame k ν L M r) (almost : AlmostUnit P) :
    Joint ν L M d (ResidueTests P Z.X) := by
  let : Countable k := (Module.finBasis ℚ k).equivFun.injective.countable
  exact joint aff H T Z almost

theorem eligible_number [NumberField k] {p:Ref} (aff : PhysicalAffine ℝ Ref)
    (H : Sample ν L M d q K) (T : Model F tests ν L M)
    (Z : Frame k ν L M r) (ha: ActivePlaces P) (hu : AlmostUnit P) (hp : M p) :
    ∃m p₀:ℕ, Eligible P Z.X ν L 2 (CapEscape101.c d q) m p₀ p := by
  exact frame_eligible aff H T Z (joint_number aff H T Z hu) ha hu hp
end
end CapJoint101
#print axioms CapJoint101.eventually_units
#print axioms CapJoint101.joint
#print axioms CapJoint101.joint_number
#print axioms CapJoint101.eligible_number
