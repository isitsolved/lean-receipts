import RTests
import RRealBridge

/-! Meaning of a successful segment check at both parameter endpoints. -/
namespace BinaryHan.Two.Cert

def ruleA (i e : Row) (y u : ℝ) : Prop :=
  ∀ r : ℝ, r = unitR i.ql ∨ r = unitR i.qh → GoodA i e y (8+u*(8-r))
def ruleZ (i e o : Row) (z _ : ℝ) : Prop :=
  ∀ m : ℝ, m = unitR i.ml ∨ m = unitR i.mh → GoodZ e o z m
def ruleB (i o : Row) (z t : ℝ) : Prop :=
  ∀ m : ℝ, m = unitR i.ml ∨ m = unitR i.mh →
    GoodB o (2+t*(z+2)) ((8-B m z)/(z+2))

theorem holdsA {i e : Row} : Holds (gA i e) (ruleA i e) := by
  intro p q h w r hr
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  rcases hr with rfl | rfl
  · apply realA
    simpa only [val_xp,val_pp] using test1_ok a w
  · apply realA
    simpa only [val_xp,val_pp] using test1_ok b w

theorem holdsZ {i e o : Row} : Holds (gZ i e o) (ruleZ i e o) := by
  intro p q h w m hm
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  rcases hm with rfl | rfl
  · apply realZ
    simpa only [val_xp,val_rowP] using test2_ok a w
  · apply realZ
    simpa only [val_xp,val_rowP] using test2_ok b w

theorem holdsB {i o : Row} : Holds (gB i o) (ruleB i o) := by
  intro p q h w m hm
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  rcases hm with rfl | rfl
  · apply realB
    simpa only [val_xp,val_yp,val_rowP] using test3_ok a w
  · apply realB
    simpa only [val_xp,val_yp,val_rowP] using test3_ok b w

end BinaryHan.Two.Cert
