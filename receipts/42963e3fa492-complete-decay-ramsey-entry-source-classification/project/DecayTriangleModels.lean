import DecayPaletteGraphs
import MulticolorTriangleRamsey

namespace DecayClassification
open Filter SimpleGraph ErdosProblems.MulticolourTriangleRamsey

/-- Convert the symmetric complete-graph edge labels in the published Ramsey
lower bound to total vertex-pair labels. Diagonal labels have no effect. -/
noncomputable def fromTriangle {m r : ℕ} (hr : 0 < r)
    (C : TopEdgeLabeling (Fin m) (Fin r)) (free : TriangleFree C) : PaletteGraph m r 2 := by
  classical
  let col (x y : Fin m) : Fin r := if h : x ≠ y then C.get x y (by simpa using h) else ⟨0,hr⟩
  refine ⟨col,?_,?_⟩
  · intro x y
    by_cases eq : x=y
    · subst y; rfl
    · dsimp only [col]
      rw [dif_pos eq, dif_pos (Ne.symm eq)]
      exact C.get_comm .. 
  · intro p s all
    by_contra! many
    obtain ⟨T,sub,card⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ s.card)
    apply free p T
    refine ⟨?_,card⟩
    intro x hx y hy ne
    apply (TopEdgeLabeling.labelGraph_adj x y).mpr
    exact ⟨ne,by have hh := all x (sub hx) y (sub hy) ne; dsimp only [col] at hh; rwa [dif_pos ne] at hh⟩

theorem eventually_triangle_models :
    ∃ R : ℕ, 32 ≤ R ∧ ∀ r ≥ R, Nonempty (PaletteGraph (r^(r/16)) r 2) := by
  classical
  obtain ⟨Q,hQ⟩ := Filter.eventually_atTop.mp triangleRamseyNumber_log_eventually_bounds
  refine ⟨max 32 Q, le_max_left ..,?_⟩
  intro r hr
  have r32 : 32 ≤ r := by omega
  have hr' : (1:ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  have hlog := (hQ r (by omega)).1
  have logpos := Real.log_pos hr'
  have basepos : (0:ℝ) < (1/6:ℝ)*r*Real.log r := by positivity
  have rpos : 0 < (triangleRamseyNumber r : ℝ) := by
    by_contra! no
    have eq := le_antisymm no (Nat.cast_nonneg _)
    rw [eq,Real.log_zero] at hlog
    linarith
  have existsC : ∃ C : TopEdgeLabeling (Fin (r^(r/16))) (Fin r), TriangleFree C := by
    by_contra! no
    have forced : ForcesMonochromaticTriangle (r^(r/16)) r := no
    have upper : triangleRamseyNumber r ≤ r^(r/16) := Nat.sInf_le forced
    have lu := Real.log_le_log rpos (by exact_mod_cast upper : (triangleRamseyNumber r : ℝ) ≤ (r^(r/16) : ℕ))
    rw [Nat.cast_pow,Real.log_pow] at lu
    have div : (16:ℝ)*(r/16:ℕ) ≤ r := by exact_mod_cast (show 16*(r/16) ≤ r by omega)
    nlinarith [mul_le_mul_of_nonneg_right div logpos.le]
  obtain ⟨C,free⟩ := existsC
  exact ⟨fromTriangle (by omega) C free⟩

end DecayClassification
