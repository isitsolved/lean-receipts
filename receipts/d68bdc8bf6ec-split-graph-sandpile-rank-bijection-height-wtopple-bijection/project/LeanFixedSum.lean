import LeanBoxes
import LeanGaussianBoxes
import LeanProfile

noncomputable section
open Finset
namespace SplitSandpile

abbrev ProfileFiber {n d : ℕ} (o : Order) (a : ℕ → Counts) (k : ℕ) :=
  {g : Gaps n d // HasProfile o g a k}

noncomputable instance profileFintype {n d : ℕ} (o : Order) (a : ℕ → Counts) (k : ℕ) :
    Fintype (ProfileFiber (n := n) (d := d) o a k) := Fintype.ofFinite _

private theorem level_at_finish {n d : ℕ} {g : Gaps n d} (hg : Sorted g) (o : Order) (k : ℕ)
    (hh : afterRound o g k = (n,d)) :
    level g = ∑ i : Fin k, ((wave o g i.val).1.choose 2 + loss o g i.val) := by
  have h := accumulated_level hg o k
  rw [hh] at h
  have hu (m : ℕ) : @indexPrefix m m = univ := by ext i; simp [i.isLt]
  simp only [spent,prefixSum,hu,budget] at h
  rw [Fin.sum_univ_eq_sum_range (fun j => (wave o g j).1.choose 2 + loss o g j) k]
  unfold level
  omega

def boxWeight {n h k : ℕ} (q : ℝ) (B : Binning n h k) (z : B.Parts) : ℝ :=
  ∏ i, q^(∑ j,((z i).val j).val)

theorem boxWeight_sum {n h k : ℕ} {q : ℝ} (hq : 1 < q) (B : Binning n h k) :
    (∑ z : B.Parts, boxWeight q B z) = ∏ i, qMult q (B.width i) (B.size i) := by
  classical
  calc
    _ = ∏ i : Fin k, ∑ z : Box (B.width i) (B.size i), q^(∑ j,(z.val j).val) := by
      symm
      simpa [boxWeight] using
        (Finset.prod_univ_sum (fun i : Fin k => (univ : Finset (Box (B.width i) (B.size i))))
          (fun i z => q^(∑ j,(z.val j).val)))
    _ = _ := by
      apply prod_congr rfl
      intro i _
      exact SandpileBoxes.row_count hq _ _

private theorem factor_pair {A B : Type*} [Fintype A] [Fintype B]
    (t : ℝ) (f : A → ℝ) (g : B → ℝ) :
    (∑ z : A × B, t*f z.1*g z.2) = (t*(∑ a, f a))*(∑ b,g b) := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Finset.mul_sum]

theorem fixed_profile_sum {n d : ℕ} (o : Order) (a : ℕ → Counts) (k : ℕ)
    (ha : Monotone a) (h0 : a 0 = (0,0)) (hend : a k = (n,d)) {q : ℝ} (hq : 1 < q) :
    (∑ g : ProfileFiber (n := n) (d := d) o a k, q ^ (level g.val)) =
      ∏ i : Fin k,
        (q ^ (((a (i.val+1)).1-(a i.val).1).choose 2) *
        qMult q ((shapeCap o a (i.val+1)).1-(shapeCap o a i.val).1)
          ((a (i.val+1)).1-(a i.val).1) *
        qMult q ((shapeCap o a (i.val+1)).2-(shapeCap o a i.val).2)
          ((a (i.val+1)).2-(a i.val).2)) := by
  classical
  let C := cliqueBins o a k ha h0 hend
  let D := indepBins o a k ha h0 hend
  let e := profileEquiv o a k ha h0 hend
  let T := ∏ i : Fin k, q^((C.size i).choose 2)
  have hweight (g : ProfileFiber (n := n) (d := d) o a k) :
      q^(level g.val) = T * boxWeight q C (e g).1 * boxWeight q D (e g).2 := by
    have hL := level_at_finish g.property.1 o k ((g.property.2 k (le_refl _)).trans hend)
    have hlocal (i : Fin k) : (wave o g.val i).1.choose 2 + loss o g.val i =
        (C.size i).choose 2 + (∑ j, (((e g).1 i).val j).val) + ∑ j, (((e g).2 i).val j).val := by
      obtain ⟨K,J⟩ := (bins_iff_profile o g.val a k ha h0 hend).mp g.property
      have hC := C.loss_encode ⟨g.val.1,K⟩ i
      have hD := D.loss_encode ⟨g.val.2,J⟩ i
      change _ = (C.size i).choose 2 + (∑ j, ((C.encode ⟨g.val.1,K⟩ i).val j).val) +
        ∑ j, ((D.encode ⟨g.val.2,J⟩ i).val j).val
      rw [← hC,← hD]
      unfold wave loss
      rw [g.property.2 i (Nat.le_of_lt i.isLt),g.property.2 (i.val+1) i.isLt,
        cap_of_profile g.property (i.val+1) i.isLt]
      exact (Nat.add_assoc _ _ _).symm
    rw [hL, ← Finset.prod_pow_eq_pow_sum]
    change _ = (∏ i : Fin k, q^((C.size i).choose 2)) *
      (∏ i : Fin k, q^(∑ j, (((e g).1 i).val j).val)) *
      (∏ i : Fin k, q^(∑ j, (((e g).2 i).val j).val))
    rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [hlocal,pow_add,pow_add]
  calc
    _ = ∑ g : ProfileFiber (n := n) (d := d) o a k,
      (T * boxWeight q C (e g).1 * boxWeight q D (e g).2) := sum_congr rfl fun g _ => hweight g
    _ = ∑ z : C.Parts × D.Parts, (T * boxWeight q C z.1 * boxWeight q D z.2) :=
      e.sum_comp (fun z => T * boxWeight q C z.1 * boxWeight q D z.2)
    _ = (T * (∑ z : C.Parts, boxWeight q C z)) * (∑ z : D.Parts, boxWeight q D z) :=
      factor_pair _ _ _
    _ = _ := by
      rw [boxWeight_sum hq,boxWeight_sum hq]
      dsimp only [T]
      rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
      rfl

end SplitSandpile
