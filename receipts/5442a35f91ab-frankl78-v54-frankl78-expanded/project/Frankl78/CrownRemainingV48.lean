import Frankl78.CrownBridge
import Frankl78.CrownDomainV48

/-! On a genuine root, the anchor determined by the matching theorem
has a positive number of joint members. Its key must lie in a specific
duplicate-free list. The three cardinalities are left explicit. -/
namespace Frankl78.CrownDomain48
variable {α : Type*} [DecidableEq α]

def positiveKeys : List Key := keys.filter (fun x => 0 < joint x)
theorem positive_nodup : positiveKeys.Nodup := nodup.filter _
theorem positive_length : positiveKeys.length = 537 := count_positive

theorem positive_iff (n j h k g w r a b B : Nat) :
    1 ≤ r ∧ CrownScalar k j n r h g w a b B ↔
    (n,j,h,k,g,w,r) ∈ positiveKeys ∧
      a = h+j-n-r ∧ b = w-n-r ∧ B = 2*k-n-a-b-r := by
  rw [exact_domain]
  simp only [positiveKeys,List.mem_filter,decide_eq_true_eq,joint]
  change (1 ≤ r ∧ _) ↔ (_ ∧ 1 ≤ r) ∧ _
  tauto

noncomputable def anchorKey {F : Family α} (R : Root F) (y : α) : Key :=
  ((activeGround F).card,R.j,R.h,R.k,if R.j=0 then 0 else R.g,
    freq F y,(crownJointV25 F R.z y).card)

theorem root_anchor_positive {F : Family α} (R : Root F)
    (hn : 13≤(activeGround F).card) (hj : R.j≤1) (hl : 2*R.d+8≤R.h) :
    ∃ y∈rootVarying F R.z,(impSuccV23 F y).card=0 ∧
      (lower F R.z).card≤2*freq (lower F R.z) y ∧ anchorKey R y ∈ positiveKeys := by
  obtain ⟨y,hv,h0,hh,hpos,H⟩ := root_crown_positive_v25 R hn hj hl
  exact ⟨y,hv,h0,hh,((positive_iff _ _ _ _ _ _ _ _ _ _).mp ⟨hpos,H⟩).1⟩

def Remaining (α : Type*) [DecidableEq α] : Prop :=
  ∀ (F : Family α) (R : Root F), 13≤(activeGround F).card → R.j≤1 → 2*R.d+8≤R.h →
    ∀ y∈rootVarying F R.z,(impSuccV23 F y).card=0 →
      (lower F R.z).card≤2*freq (lower F R.z) y → anchorKey R y ∈ positiveKeys → False

theorem crown_from_keys (O : Remaining α) (F : Family α) (R : Root F)
    (hn : 13≤(activeGround F).card) (hj : R.j≤1) (hl : 2*R.d+8≤R.h) : False := by
  obtain ⟨y,hy,h0,hh,hm⟩ := root_anchor_positive R hn hj hl
  exact O F R hn hj hl y hy h0 hh hm

#print axioms positive_iff
#print axioms root_anchor_positive
#print axioms crown_from_keys
end Frankl78.CrownDomain48
