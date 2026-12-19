import Frankl78.SeventyTwoV51
import Frankl78.TwelveAllV51
import Frankl78.LowBandV51
namespace Frankl78
open CrownDomain48
variable {α : Type*} [DecidableEq α] {F : Family α}

structure RemainingV51 (α : Type*) [DecidableEq α] : Prop where
  small : ∀ (F : Family α) (R : Root F), 36≤R.k →
    ((activeGround F).card=11 ∨ (activeGround F).card=12) →
    R.h+9≤R.k → False
  crown : JointV51 α
  two : TwoResidualV48 α
  three : ∀ (F : Family α) (R : Root F) (t : ℕ), 36≤R.k → R.j=3 →
    (R.d,R.h,R.g,t) ∈ ThreeV48.keys 26 → R.k=R.h+R.g+t+2 → False
  middle : ∀ (F : Family α) (R : Root F) (t : ℕ), 36≤R.k →
    MiddleCommonScalar R.k R.j R.d R.h R.g t → CommonBoundsV50 R t → False
  high : ∀ (F : Family α) (R : Root F) (t : ℕ), 36≤R.k →
    HighCommonScalar R.k R.j R.d R.h R.g t → CommonBoundsV50 R t → False

theorem previous_from_v51 (O : RemainingV51 α) : RemainingV50 α := by
  have hlo : ∀ (G : Family α) (R : Root G), 36≤R.k := fun _ R=>root_k_ge_36_v51 R
  refine ⟨?_,?_,O.two,?_,?_,?_⟩
  · intro G R _ _ h12 _ _
    have := root_ge_eleven_v51 R
    apply O.small G R (hlo G R) (by omega)
    by_contra! hl
    by_cases h : (activeGround G).card=11
    · exact root_eleven_matching_v51 R h (by omega)
    exact root_twelve_all_v51 R (by omega) (by omega)
  · intro G R hn hj hl y hy hy0 hhalf hpos hm
    apply O.crown G R hn hj hl y hy hy0 hhalf hpos
    exact List.mem_filter.mpr ⟨hm,decide_eq_true (hlo G R)⟩
  · intro G R t
    exact O.three G R t (hlo G R)
  · intro G R t
    exact O.middle G R t (hlo G R)
  · intro G R t
    exact O.high G R t (hlo G R)

theorem target78_from_remaining_v51 (O : RemainingV51 α) : Target78 α :=
  target78_from_remaining_v50 (previous_from_v51 O)

theorem target78_iff_remaining_v51 : Target78 α ↔ RemainingV51 α := by
  refine ⟨?_,target78_from_remaining_v51⟩
  intro h
  have hno := target78_iff_no_root.mp h
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro G R <;> exact False.elim (hno G R)

#print axioms root_71_v51
#print axioms crown_keys_count_v51
#print axioms target78_from_remaining_v51
#print axioms target78_iff_remaining_v51
end Frankl78
