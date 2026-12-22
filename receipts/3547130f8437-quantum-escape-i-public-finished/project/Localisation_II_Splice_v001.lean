import Localisation_II_TwoSides_v001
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

/-! The spliced operator is the two-sided resolvent of the direct sum
pulled back to L² of the line. -/

theorem pos_insert (v : Space) : pos (insertR v) = v := by
  apply Lp.ext
  filter_upwards [pos_ae (insertR v),ae_restrict_of_ae (s := Ici 0) (insertR_ae v),
    ae_restrict_mem measurableSet_Ici] with x h1 h2 h3
  rw [h1,h2,indicator_of_mem h3]

theorem neg_insert (v : Space) : neg (insertR v) = 0 := by
  apply Lp.ext
  filter_upwards [neg_ae (insertR v),ae_restrict_of_ae (s := Ici 0) (neg_ae_pull (insertR_ae v)),
    ae_restrict_mem measurableSet_Ici,ae_restrict_of_ae (s := Ici 0) para,
    Lp.coeFn_zero ℂ 2 dx] with x h1 h2 hx ht h3
  have hh : 0 < x := lt_of_le_of_ne hx (Ne.symm ht)
  rw [h1,h2,indicator_of_notMem (show -x ∉ Ici (0:ℝ) from not_le.mpr (neg_neg_of_pos hh)),
    h3,Pi.zero_apply]

theorem spliced_eq (S T : Space →L[ℂ] Space) (z : Line) :
    spliced pos neg S T z = insertR (S (pos z)) + mirror (insertR (T (neg z))) := by
  unfold spliced
  rw [neg,ContinuousLinearMap.adjoint_comp,mirror_self,pos,ContinuousLinearMap.adjoint_adjoint]
  rfl

theorem spliced_pos (S T : Space →L[ℂ] Space) (z : Line) :
    pos (spliced pos neg S T z) = S (pos z) := by
  rw [spliced_eq,map_add,pos_insert]
  exact (congrArg (S (pos z) + ·) (neg_insert (T (neg z)))).trans (add_zero _)

theorem spliced_neg (S T : Space →L[ℂ] Space) (z : Line) :
    neg (spliced pos neg S T z) = T (neg z) := by
  rw [spliced_eq,map_add,neg_insert,zero_add]
  change pos (mirror (mirror (insertR _))) = _
  rw [mirror_twice,pos_insert]

def DirectGraph (B C : Space →ₗ.[ℂ] Space) (z y : Line) : Prop :=
  (∃ u : B.domain, (u:Space) = pos z ∧ B u = pos y) ∧
  (∃ v : C.domain, (v:Space) = neg z ∧ C v = neg y)

def DirectInverse (B C : Space →ₗ.[ℂ] Space) (s : ℂ) (D : Line →L[ℂ] Line) : Prop :=
  (∀ x, DirectGraph B C (D x) (x - s • D x)) ∧
  ∀ z y, DirectGraph B C z y → D (y + s • z) = z

theorem direct_inverse (hs : InverseAt B s S) (ht : InverseAt C s T) :
    DirectInverse B C s (spliced pos neg S T) := by
  constructor
  · intro x
    unfold DirectGraph
    rw [map_sub,map_smul,map_sub,map_smul,spliced_pos,spliced_neg]
    exact ⟨hs.1 _,ht.1 _⟩
  · rintro z y ⟨⟨u,hu,h1⟩,⟨v,hv,h2⟩⟩
    rw [spliced_eq,map_add pos,map_add neg,map_smul pos,map_smul neg,← hu,← hv,← h1,← h2,hs.2,ht.2,hu,hv]
    have h := split_line z
    rw [neg,ContinuousLinearMap.adjoint_comp,mirror_self,pos,ContinuousLinearMap.adjoint_adjoint] at h
    exact h

def Realization (W : ℝ → ℝ) (A : Line →ₗ.[ℂ] Line) : Prop :=
  ∀ u : A.domain, ∃ a b, Profile W (pos u) (pos (A u)) a b ∧
    Profile (fun x => W (-x)) (neg u) (neg (A u)) a (-b)

theorem Realization.coupled {D : Line →ₗ.[ℂ] Line} (h : Realization W D) :
    Coupled W (fun x => W (-x)) pos neg D := by
  intro u
  obtain ⟨a,b,h1,h2⟩ := h u
  exact ⟨a,b,-b,h1,h2⟩

end LocalisationII.Separation
