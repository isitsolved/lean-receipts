import CapActualPattern101
import CapGermField101
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace CapAnchorForms101
open CapAD101 CapBall101 CapVal101 CapAffineProject101 CapProtect101
open CapPacking101 CapProjectionIX101 CapGermField101
noncomputable section
set_option autoImplicit false
variable {F U V : Type} [Field F] [AddCommGroup U] [Module F U]
    {s : List V} {E : List (Quad V)} {X : V → U}
def cplane (ψ : F →+* ℂ) : CapSector101.Plane F ℝ where
  re z := (ψ z).re
  im z := (ψ z).im
  re_sub x y := by simp
  im_sub x y := by simp
  re_mul x y := by simp [Complex.mul_re]
  im_mul x y := by simp [Complex.mul_im,add_comm]
  inj h g := ψ.injective (Complex.ext h g)

def algebraic_plane (A : Type) [Field A] [Algebra ℚ A] [Algebra.IsAlgebraic ℚ A] :
    CapSector101.Plane A ℝ :=
  cplane (IsAlgClosed.lift (R:=ℚ) (M:=ℂ) (S:=A)).toRingHom

/-- Uniform over all infinite planar fields, scalar dimensions and
linear functionals. Real backing is used only by the physical incidence input. -/
theorem actual_mixed (aff : PhysicalAffine ℝ V) {J : ℕ} (hj : 0<J) :
    ∃ N : ℕ, 0<N ∧ ∀ {A W : Type} [Field A] [Infinite A] [AddCommGroup W] [Module A W]
      {s : List V} {E : List (Quad V)} {X : V → W} {Y : V → XYZ → ℝ},
      CapSector101.Plane A ℝ → N ≤ s.length → FrameGraph s E Y → ThinLines s Y →
      Rows s E X A → ∀ f : W →ₗ[A] A, J*pop E (Mixed X f) < s.length^2 := by
  obtain ⟨cap,clear⟩ := aff
  obtain ⟨N,hn,run⟩ := injective_reduction (complete_roots complete_real)
    (complete_accumulates complete_real) cap (B:=J*(256*256)) (by positivity)
  refine ⟨N,hn,?_⟩
  intro A W d₁ d₂ d₃ d₄ s E X Y π hs real thin rows f
  obtain ⟨L,q,role,x,le,ord,pat,sz⟩ := extract rows f real.nd real.g.properE real.g.vertices real.uq
  have small := run π real.nv hs pat (ClearWindow.clear (clear s E Y real thin) π le ord pat)
  rw [Nat.mul_assoc] at small
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left J sz) small
/-- On any prescribed finite vertex list, a subspace cut is a single
linear equation after looking at the finite list in the quotient. -/
theorem linear_test [Infinite F] (s : List V) (X : V → U) (W : Submodule F U) :
    ∃ f : U →ₗ[F] F, ∀ a∈s, f (X a) = 0 ↔ X a ∈ W := by
  obtain ⟨g,hg⟩ := avoid F (s.map (fun a => W.mkQ (X a)))
  refine ⟨g.comp W.mkQ,?_⟩
  intro a ha
  rw [LinearMap.comp_apply, ←Submodule.Quotient.mk_eq_zero W, ← Submodule.mkQ_apply]
  refine ⟨fun h => by_contra fun n => hg _ (List.mem_map.mpr ⟨a,ha,rfl⟩) n h, ?_⟩
  intro h
  rw [h,map_zero]

def Cut (χ : V → Prop) (e : Quad V) := ∃ a b, attends e a ∧ attends e b ∧ χ a ∧ ¬χ b

theorem count_test {Y : V → XYZ → ℝ} (real : FrameGraph s E Y) {χ : V → Prop}
    {f : U →ₗ[F] F} (h : ∀ a∈s, f (X a) = 0 ↔ χ a) :
    pop E (Cut χ) = pop E (Mixed X f) := by
  apply mass_congr
  intro e he
  apply congrArg tick
  apply propext
  constructor
  · rintro ⟨a,b,ha,hb,fa,fb⟩
    exact ⟨a,b,ha,hb,(h a (incident_mem real he ha)).mpr fa,
      fun eq => fb ((h b (incident_mem real he hb)).mp eq)⟩
  rintro ⟨a,b,ha,hb,fa,fb⟩
  exact ⟨a,b,ha,hb,(h a (incident_mem real he ha)).mp fa,
    fun eq => fb ((h b (incident_mem real he hb)).mpr eq)⟩
theorem actual_subspace (aff : PhysicalAffine ℝ V) {J : ℕ} (hj : 0<J) :
    ∃ N : ℕ, 0<N ∧ ∀ {A W : Type} [Field A] [Algebra ℚ A] [Algebra.IsAlgebraic ℚ A]
      [AddCommGroup W] [Module A W]
      {s : List V} {E : List (Quad V)} {X : V → W} {Y : V → XYZ → ℝ},
      N ≤ s.length → FrameGraph s E Y → ThinLines s Y →
      Rows s E X A → ∀ Z : Submodule A W, J*pop E (Cut (fun a => X a ∈ Z)) < s.length^2 := by
  obtain ⟨N,hn,run⟩ := actual_mixed aff hj
  refine ⟨N,hn,?_⟩
  intro A W d₁ d₂ d₃ d₄ d₅ s E X Y hs real thin rows Z
  let : Infinite A := Infinite.of_injective _ (algebraMap ℚ A).injective
  obtain ⟨f,h⟩ := linear_test s X Z
  rw [count_test real h]
  exact run (algebraic_plane A) hs real thin rows f
end
end CapAnchorForms101
#print axioms CapAnchorForms101.actual_mixed
#print axioms CapAnchorForms101.linear_test
#print axioms CapAnchorForms101.actual_subspace
