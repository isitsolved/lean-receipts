import Localisation_II_Defect_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} {s : ℂ}
variable {B C : Space →ₗ.[ℂ] Space} {W U : ℝ → ℝ} {M N : ℝ}
  {P Q : H →L[ℂ] Space} {R : H →L[ℂ] H} {S T : Space →L[ℂ] Space}

/-! The two restrictions of a full-line domain vector share one value.
This gives one common scalar in the two half-line defects. -/

def Coupled (W U : ℝ → ℝ) (P Q : H →L[ℂ] Space) (A : H →ₗ.[ℂ] H) : Prop :=
  ∀ u : A.domain, ∃ a b d : ℂ, Profile W (P u) (P (A u)) a b ∧ Profile U (Q u) (Q (A u)) a d

def spliced (P Q : H →L[ℂ] Space) (S T : Space →L[ℂ] Space) : H →L[ℂ] H :=
  (ContinuousLinearMap.adjoint P).comp (S.comp P) +
    (ContinuousLinearMap.adjoint Q).comp (T.comp Q)

def Reconstruct (P Q : H →L[ℂ] Space) : Prop :=
  ∀ x, ContinuousLinearMap.adjoint P (P x) + ContinuousLinearMap.adjoint Q (Q x) = x

def SmallRank (D : H →L[ℂ] H) : Prop := Module.rank ℂ D.toLinearMap.range ≤ 1

omit [CompleteSpace H] in
theorem rank_of_factor {D : H →L[ℂ] H} (v : H) (h : ∀ x, ∃ a : ℂ, D x = a • v) :
    SmallRank D := by
  have hs : D.toLinearMap.range ≤ Submodule.span ℂ ({v} : Set H) := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨a,ha⟩ := h x
    exact Submodule.mem_span_singleton.mpr ⟨a,ha.symm⟩
  exact (Submodule.rank_mono hs).trans ((rank_span_le _).trans (by simp))

theorem rank_cut (hW : Potential W M) (hU : Potential U N) (hp : Reconstruct P Q)
    (hA : Coupled W U P Q A) (hb : IsSelfAdjoint B) (hB : Side W B)
    (hc : IsSelfAdjoint C) (hC : Side U C) (hr : InverseAt A s R)
    (hs : InverseAt B s S) (ht : InverseAt C s T)
    (hb' : Function.Surjective (shift B (conj s)))
    (hc' : Function.Surjective (shift C (conj s))) :
    SmallRank (R - spliced P Q S T) := by
  obtain ⟨b,he⟩ := boundary_response hW hb hB hs hb'
  obtain ⟨d,hf⟩ := boundary_response hU hc hC ht hc'
  apply rank_of_factor (ContinuousLinearMap.adjoint P b + ContinuousLinearMap.adjoint Q d)
  intro x
  obtain ⟨u,hu,ha⟩ := hr.1 x
  obtain ⟨a,l,r,hl,hr'⟩ := hA u
  have hl' := he _ _ _ _ hl
  have hr'' := hf _ _ _ _ hr'
  rw [hu,ha,map_sub,map_smul,sub_add_cancel] at hl' hr''
  refine ⟨a,?_⟩
  change R x - (ContinuousLinearMap.adjoint P (S (P x)) +
    ContinuousLinearMap.adjoint Q (T (Q x))) = _
  rw [smul_add,← map_smul,← map_smul,← hl',← hr'',map_sub,map_sub,sub_add_sub_comm,hp]

theorem one_cut (hW : Potential W M) (hU : Potential U N) (hp : Reconstruct P Q)
    (ha : IsSelfAdjoint A) (hA : Coupled W U P Q A)
    (hb : IsSelfAdjoint B) (hB : Side W B) (hc : IsSelfAdjoint C) (hC : Side U C)
    (ha1 : Lower A s) (ha2 : Lower A (conj s))
    (hb1 : Lower B s) (hb2 : Lower B (conj s))
    (hc1 : Lower C s) (hc2 : Lower C (conj s)) :
    ∃ R S T, InverseAt A s R ∧ InverseAt B s S ∧ InverseAt C s T ∧
      SmallRank (R - spliced P Q S T) := by
  obtain ⟨R,hr⟩ := inverse_exists ha ha1 ha2
  obtain ⟨S,hs⟩ := inverse_exists hb hb1 hb2
  obtain ⟨T,ht⟩ := inverse_exists hc hc1 hc2
  have surj {D : Space →ₗ.[ℂ] Space} (h : IsSelfAdjoint D)
      (h1 : Lower D s) (h2 : Lower D (conj s)) : Function.Surjective (shift D (conj s)) :=
    (shift_bijective h h2 (by rwa [starRingEnd_self_apply])).2
  exact ⟨R,S,T,hr,hs,ht,rank_cut hW hU hp hA hb hB hc hC hr hs ht
    (surj hb hb1 hb2) (surj hc hc1 hc2)⟩

end LocalisationII.Separation
