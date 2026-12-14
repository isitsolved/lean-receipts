import Frankl78.SeventySixV53
import Frankl78.MainV52
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

theorem root_77_v53 (R : Root F) : R.k=38 ∧ F.card=77 ∧ 6≤R.d ∧ R.d≤10 ∧
    R.h≤29 ∧ 11≤(activeGround F).card ∧ (R.j≤1 → (activeGround F).card≤12) := by
  have hk := root_k_eq_38_v53 R
  have hn := root_ge_eleven_v51 R
  have hd := root_no_low_77_v52 R hn R.kBound
  have hh := common_span_all_v53 R (by omega)
  have he := root_n_identity R
  have hh' : 9≤R.d → 2*R.d+8≤R.h := fun h=>root_nine_v49 R h
  have hs := R.size
  omega

theorem root_no_high_small_j_v53 (R : Root F) (hn : 13≤(activeGround F).card)
    (hj : R.j≤1) : False := by
  have h := (root_77_v53 R).2.2.2.2.2.2 hj
  omega

theorem joint_excluded_v53 : JointV52 α := by
  intro G R hn hj
  exact False.elim (root_no_high_small_j_v53 R hn hj)

def RemainingV53 (α : Type*) [DecidableEq α] : Prop :=
  ∀ (F : Family α) (R : Root F), R.k=38 → F.card=77 → 6≤R.d → R.d≤10 →
    R.h≤29 → 11≤(activeGround F).card → (R.j≤1 → (activeGround F).card≤12) → False

theorem target78_from_remaining_v53 (O : RemainingV53 α) : Target78 α := by
  apply target78_iff_no_root.mpr
  intro G R
  obtain ⟨hk,hc,hl,hu,hh,hn,hj⟩ := root_77_v53 R
  exact O G R hk hc hl hu hh hn hj

theorem target78_iff_remaining_v53 : Target78 α ↔ RemainingV53 α :=
  ⟨fun h G R _ _ _ _ _ _ _=>target78_iff_no_root.mp h G R,target78_from_remaining_v53⟩

#print axioms root_77_v53
#print axioms joint_excluded_v53
#print axioms target78_from_remaining_v53
#print axioms target78_iff_remaining_v53
end Frankl78
