import Localisation_II_FreePair_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {W : ℝ → ℝ} {M : ℝ} {z y : Space} {a b : ℂ}

theorem half_operator (h : Potential W M) :
    ∃ B : Space →ₗ.[ℂ] Space, IsSelfAdjoint B ∧ ExactGraph (DirichletGraph W) B := by
  apply realize (P := potential h)
  constructor
  · intro y hy
    obtain ⟨_,hg⟩ := dir_profile hy
    exact zero_profile hg
  · intro x y z w hx hz
    obtain ⟨_,h1⟩ := dir_profile hx
    obtain ⟨_,h2⟩ := dir_profile hz
    have ht := green h h2 h1
    exact sub_eq_zero.mp (by simpa using ht)
  · exact fun x y => (pot_symm h y x).symm
  intro f
  obtain ⟨u,v,p,hv,h0,_,hs⟩ := shift_profile h f 0
  exact ⟨u,v,p,hv,h0,hs⟩

def Matched (W : ℝ → ℝ) (z y : Line) : Prop :=
  ∃ a b, Profile W (pos z) (pos y) a b ∧
    Profile (fun x => W (-x)) (neg z) (neg y) a (-b)

def joinSides (x y : Space) : Line := insertR x + mirror (insertR y)

theorem join_pos (x y : Space) : pos (joinSides x y) = x := by
  rw [joinSides,map_add,pos_insert]
  exact (congrArg (x + ·) (neg_insert y)).trans (add_zero _)

theorem join_neg (x y : Space) : neg (joinSides x y) = y := by
  rw [joinSides,map_add,neg_insert,zero_add]
  change pos (mirror (mirror (insertR _))) = _
  rw [mirror_twice,pos_insert]

def wholePot (hm : Measurable W) (hw : ∀ x, |W x| ≤ M) : Line →L[ℂ] Line :=
  spliced pos neg (potential (potentials hm hw).1) (potential (potentials hm hw).2)

theorem whole_symm (hm : Measurable W) (hw : ∀ x, |W x| ≤ M) (x y : Line) :
    ⟪wholePot hm hw x,y⟫_ℂ = ⟪x,wholePot hm hw y⟫_ℂ := by
  unfold wholePot
  rw [inner_split,inner_split x,spliced_pos,spliced_neg,spliced_pos,spliced_neg,
    pot_symm,pot_symm (potentials hm hw).2]

theorem matched_symm (hm : Measurable W) (hw : ∀ x, |W x| ≤ M) {x y z w : Line}
    (hx : Matched W x y) (hz : Matched W z w) :
    ⟪y,z⟫_ℂ = ⟪x,w⟫_ℂ := by
  obtain ⟨a,b,h1,h2⟩ := hx
  obtain ⟨c,d,h3,h4⟩ := hz
  have hl := green (potentials hm hw).2 h4 h2
  rw [map_neg,mul_neg,neg_mul] at hl
  rw [inner_split,inner_split x]
  linear_combination (green (potentials hm hw).1 h3 h1) + hl

theorem matched_zero {y : Line} (h : Matched W 0 y) : y = 0 := by
  obtain ⟨a,b,h1,h2⟩ := h
  rw [map_zero] at h1 h2
  have he := norm_split y
  rw [zero_profile h1,zero_profile h2,norm_zero] at he
  apply norm_eq_zero.mp
  nlinarith

end LocalisationII.Separation
