import Frankl78.SeventyFourV52
namespace Frankl78
open CrownDomain48
variable {α : Type*} [DecidableEq α] {F : Family α}

def crownKeysV52 : List Key := Rank50.remaining.filter (fun x=>37≤x.2.2.2.1)
theorem crown_keys_nodup_v52 : crownKeysV52.Nodup := Rank50.remaining_nodup.filter _
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem crown_keys_count_v52 : crownKeysV52.length = 241 := by decide +kernel

def JointV52 (α : Type*) [DecidableEq α] : Prop :=
  ∀ (F : Family α) (R : Root F),13≤(activeGround F).card → R.j≤1 → 2*R.d+8≤R.h →
    ∀ y∈rootVarying F R.z,(impSuccV23 F y).card=0 →
      (lower F R.z).card≤2*freq (lower F R.z) y → 2≤(crownJointV25 F R.z y).card →
      anchorKey R y ∈ crownKeysV52 → False


structure RemainingV52 (α : Type*) [DecidableEq α] : Prop where
  small : ∀ (F : Family α) (R : Root F), 37≤R.k →
    ((activeGround F).card=11 ∨ (activeGround F).card=12) →
    R.h+9≤R.k → False
  crown : JointV52 α
  two : ∀ (F : Family α) (R : Root F) (t : ℕ), 37≤R.k →
    R.j=2 → (R.k,R.d,R.h,R.g,t) ∈ TwoV48.keys → False
  three : ∀ (F : Family α) (R : Root F) (t : ℕ), 37≤R.k → R.j=3 →
    (R.d,R.h,R.g,t) ∈ ThreeV48.keys 26 → R.k=R.h+R.g+t+2 → False
  middle : ∀ (F : Family α) (R : Root F) (t : ℕ), 37≤R.k →
    MiddleCommonScalar R.k R.j R.d R.h R.g t → CommonBoundsV50 R t → False
  high : ∀ (F : Family α) (R : Root F) (t : ℕ), 37≤R.k →
    HighCommonScalar R.k R.j R.d R.h R.g t → CommonBoundsV50 R t → False

theorem previous_from_v52 (O : RemainingV52 α) : RemainingV51 α := by
  have hlo : ∀ (G : Family α) (R : Root G), 37≤R.k := fun _ R=>root_k_ge_37_v52 R
  refine ⟨?_,?_,(fun G R t=>O.two G R t (hlo G R)),?_,?_,?_⟩
  · intro G R _ hn hh
    exact O.small G R (hlo G R) hn hh
  · intro G R hn hj hl y hy hy0 hhalf hpos hm
    apply O.crown G R hn hj hl y hy hy0 hhalf hpos
    exact List.mem_filter.mpr ⟨(List.mem_filter.mp hm).1,decide_eq_true (hlo G R)⟩
  · intro G R t _
    exact O.three G R t (hlo G R)
  · intro G R t _
    exact O.middle G R t (hlo G R)
  · intro G R t _
    exact O.high G R t (hlo G R)

theorem target78_from_remaining_v52 (O : RemainingV52 α) : Target78 α :=
  target78_from_remaining_v51 (previous_from_v52 O)

theorem target78_iff_remaining_v52 : Target78 α ↔ RemainingV52 α := by
  refine ⟨?_,target78_from_remaining_v52⟩
  intro h
  have hno := target78_iff_no_root.mp h
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro G R <;> exact False.elim (hno G R)

#print axioms root_no_73_v52
#print axioms crown_keys_count_v52
#print axioms target78_from_remaining_v52
#print axioms target78_iff_remaining_v52
end Frankl78
