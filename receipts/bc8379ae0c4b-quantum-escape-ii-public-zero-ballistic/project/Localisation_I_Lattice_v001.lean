module
public import Localisation_I_Radius_v001
/-!
# Lattice instantiation and conditional conclusion of Theorem II
This file does not construct the infinite-volume evolution or trace model.
The remaining inputs are visible in the statements and their definitions.
-/
@[expose] public section
noncomputable section
namespace Ballistic
open MeasureTheory Filter Set
open scoped Topology lp ComplexInnerProductSpace
variable {ι J Ω E : Type*}

def permute (e : Equiv.Perm ι) (x : Space ι) : Space ι :=
  ⟨fun i => x (e i),memSquares.mpr (e.summable_iff.mpr (hasSquares x).summable)⟩

theorem permuteIP (e : Equiv.Perm ι) (x y : Space ι) :
    ⟪permute e x,permute e y⟫ = ⟪x,y⟫ := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  exact e.tsum_eq (fun i => ⟪x i,y i⟫)

def shift (e : Equiv.Perm ι) : Op ι :=
  LinearMap.mkContinuous (𝕜 := ℂ)
    { toFun := permute e
      map_add' := fun x y => lp.ext (funext fun _ => rfl)
      map_smul' := fun c x => lp.ext (funext fun _ => rfl) } 1
    (by
      intro x
      change ‖permute e x‖ ≤ 1*‖x‖
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),permuteIP,← norm_eq_sqrt_re_inner,one_mul])

theorem shiftAdj (e : Equiv.Perm ι) (x y : Space ι) : ⟪shift e x,y⟫ = ⟪x,shift e.symm y⟫ := by
  have eq : permute e (permute e.symm y) = y := by
    apply lp.ext; funext i
    change y (e.symm (e i)) = y i; rw [e.symm_apply_apply]
  change ⟪permute e x,y⟫ = ⟪x,permute e.symm y⟫
  simpa only [eq] using permuteIP e x (permute e.symm y)

abbrev Lattice (d : ℕ) := Fin d → ℤ
def coordinate {d : ℕ} (j : Fin d) (i : Lattice d) : ℝ := i j
def move {d : ℕ} (j : Fin d) : Equiv.Perm (Lattice d) :=
  Equiv.addRight (Pi.single j (1:ℤ))

def hopping (d : ℕ) : Op (Lattice d) :=
  ∑ j : Fin d, (shift (move j) + shift (move j).symm)

theorem hopSymm {d : ℕ} (x y : Space (Lattice d)) :
    ⟪hopping d x,y⟫ = ⟪x,hopping d y⟫ := by
  simp only [hopping,FunLike.coe_sum,Finset.sum_apply,sum_inner,inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  change ⟪shift (move j) x + shift (move j).symm x,y⟫ =
    ⟪x,shift (move j) y + shift (move j).symm y⟫
  rw [inner_add_left,inner_add_right,shiftAdj,shiftAdj,Equiv.symm_symm,add_comm]

/-- Actual coordinate expression of the unbounded Hamiltonian on its domain. -/
theorem andersonEq {d : ℕ} {c : ℝ} {ω : Lattice d → ℝ} {x : Space (Lattice d)}
    (hx : x ∈ dom (potential c ω)) (i : Lattice d) :
    ham (hopping d) c ω x i =
      (∑ j : Fin d, (x (i + Pi.single j 1) + x (i - Pi.single j 1))) +
      ((c * ω i : ℝ) : ℂ) * x i := by
  simp only [ham,FunLike.coe_add,Pi.add_apply,diag_apply hx,hopping,
    FunLike.coe_sum,Finset.sum_apply,potential,sub_eq_add_neg]
  rfl

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [Countable ι] [DecidableEq ι] [Fintype J]
  {X : J → ι → ℝ} {B : J → ℝ} {U : Ω → Flow (Space ι) K}
  {A : J → Ω → ℝ → Op ι} {W : J → Ω → Op ι}

def Conclusion (P : Measure Ω) (X : J → ι → ℝ) (U : Ω → Flow (Space ι) K)
    (A : J → Ω → ℝ → Op ι) (W : J → Ω → Op ι) : Prop :=
  (∀ᵐ ω ∂P, (∀ j, W j ω = 0 ∧ Strong (A j ω) 0 ∧ ZeroTransport (X j) (U ω)) ∧
      Radial X (U ω)) ∧
  ∀ x ∈ dom (radius X), Tendsto (fun t => (∫ ω, m2 X (U ω) x t ∂P) / t^2) both (𝓝 0)

theorem conditionalOfTrace {D : Ω → Set (Space ι)} {H : Ω → Space ι → Space ι}
    (partners : Partners P (Perturbs D H site))
    (meas : ∀ t x i, Measurable (fun ω => (U ω).U t x i))
    (data : ∀ j, ColumnData E P U (A j) (W j))
    (good : ∀ᵐ ω ∂P, Dense (D ω) ∧ Solves (U ω) (D ω) (H ω) ∧
      (∀ x ∈ D ω, ∀ y ∈ D ω, ⟪H ω x,y⟫ = ⟪x,H ω y⟫) ∧
      ∀ j, PositionIdentity (X j) (U ω) (A j ω) ∧
        (∀ t x, W j ω ((U ω).U t x) = (U ω).U t (W j ω x)) ∧
        ∀ t, ‖A j ω t - W j ω‖ ≤ B j) :
    Conclusion P X U A W := by
  have all := ae_all_iff.mpr fun j => fromTrace (X := X j) (L := B j) partners (data j)
    (good.mono fun ω h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2 j⟩)
  have rad : ∀ᵐ ω ∂P, Radial X (U ω) := by
    filter_upwards [all,good] with ω h g
    exact radialOfCoords (fun j => (g.2.2.2 j).1.inv) (fun j => (h j).2.2)
  refine ⟨all.and rad, fun x hx => meanM2 (A := A) (B := B) meas ?_ hx⟩
  filter_upwards [rad,good,all] with ω h g a
  refine ⟨h,fun j => (g.2.2.2 j).1,?_⟩
  intro j t
  simpa only [(a j).1,sub_zero] using (g.2.2.2 j).2.2 t

theorem andersonConditional {d : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ}
    {U : (Lattice d → ℝ) → Flow (Space (Lattice d)) K}
    {A : Fin d → (Lattice d → ℝ) → ℝ → Op (Lattice d)}
    {W : Fin d → (Lattice d → ℝ) → Op (Lattice d)} {B : Fin d → ℝ}
    (nd : ∀ x, μ ≠ Measure.dirac x) (hc : c ≠ 0)
    (meas : ∀ t x i, Measurable (fun ω => (U ω).U t x i))
    (data : ∀ j, ColumnData E (Measure.infinitePi (fun _ : Lattice d => μ)) U (A j) (W j))
    (good : ∀ᵐ ω ∂Measure.infinitePi (fun _ : Lattice d => μ),
      Solves (U ω) (dom (potential c ω)) (ham (hopping d) c ω) ∧
      ∀ j, PositionIdentity (coordinate j) (U ω) (A j ω) ∧
        (∀ t x, W j ω ((U ω).U t x) = (U ω).U t (W j ω x)) ∧
        ∀ t, ‖A j ω t - W j ω‖ ≤ B j) :
    Conclusion (Measure.infinitePi (fun _ : Lattice d => μ)) coordinate U A W := by
  apply conditionalOfTrace (D := fun ω => dom (potential c ω)) (H := ham (hopping d) c)
    (B := B) _ meas data
  · filter_upwards [good] with ω h
    refine ⟨domDense _,h.1,?_,h.2⟩
    intro x hx y hy
    rw [ham,ham,inner_add_left,inner_add_right,hopSymm,diagSymm _ x hx y hy]
  · intro i g h
    filter_upwards [iidPartners μ nd i g h] with ω hω
    obtain ⟨η,hη,hchange⟩ := hω
    exact ⟨η,hη,changeHam _ hc _ _ _ hchange⟩

#print axioms andersonEq
#print axioms conditionalOfTrace
#print axioms andersonConditional
end Ballistic
