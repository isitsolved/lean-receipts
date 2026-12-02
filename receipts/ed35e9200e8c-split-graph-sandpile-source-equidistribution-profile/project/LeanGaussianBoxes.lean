import LeanAlgebra

/-! Weighted enumeration of weakly decreasing words in a finite interval. -/
noncomputable section
open Finset SandpileAlgebra
open scoped BigOperators
namespace SandpileBoxes

abbrev Rows (h m : ℕ) := {f : Fin m → Fin h // Antitone f}

noncomputable instance rowFintype (h m : ℕ) : Fintype (Rows h m) := Fintype.ofFinite _

def bits {h m : ℕ} (z : Rows h m) : ℕ := ∑ i, (z.val i).val

def prependMax {h m : ℕ} (f : Rows (h+1) m) : Rows (h+1) (m+1) :=
  ⟨Fin.cons (Fin.last h) f.val, by
    intro i j hij
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i,rfl⟩
    · rw [Fin.cons_zero]
      exact Fin.le_last _
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j,rfl⟩
      · exact False.elim (Nat.not_succ_le_zero _ hij)
      · simpa only [Fin.cons_succ] using f.property (Fin.succ_le_succ_iff.mp hij)⟩

def tail {h m : ℕ} (f : Rows (h+1) (m+1)) : Rows (h+1) m :=
  ⟨fun i ↦ f.val i.succ, fun _ _ hij ↦ f.property (Fin.succ_le_succ_iff.mpr hij)⟩

def liftWidth {h m : ℕ} (f : Rows h m) : Rows (h+1) m :=
  ⟨fun i ↦ (f.val i).castSucc, fun _ _ hij ↦ f.property hij⟩

lemma below_last {h m : ℕ} (f : Rows (h+1) (m+1)) (hf : f.val 0 ≠ Fin.last h)
    (i : Fin (m+1)) : (f.val i).val < h := by
  have hi : (f.val i).val ≤ (f.val 0).val := f.property (Fin.zero_le i)
  have hn : (f.val 0).val ≠ h := fun hh ↦ hf (Fin.ext hh)
  have hh := (f.val 0).isLt
  omega

def lowerWidth {h m : ℕ} (f : Rows (h+1) (m+1)) (hf : f.val 0 ≠ Fin.last h) : Rows h (m+1) :=
  ⟨fun i ↦ (f.val i).castLT (below_last f hf i), fun _ _ hij ↦ f.property hij⟩

def rowSplit (h m : ℕ) :
    Rows (h+1) (m+1) ≃ Rows (h+1) m ⊕ Rows h (m+1) where
  toFun f := if hf : f.val 0 = Fin.last h then .inl (tail f) else .inr (lowerWidth f hf)
  invFun := Sum.elim prependMax liftWidth
  left_inv f := by
    dsimp only
    split
    next he =>
      apply Subtype.ext
      funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i,rfl⟩
      · simpa [prependMax] using he.symm
      · simp [prependMax,tail]
    next he =>
      apply Subtype.ext
      funext i
      rfl
  right_inv w := by
    cases w with
    | inl f =>
      simp [prependMax, tail]
    | inr f =>
      have he : (liftWidth f).val 0 ≠ Fin.last h := by
        intro H
        have H' := congrArg Fin.val H
        have H'' := (f.val 0).isLt
        change (f.val 0).val = h at H'
        omega
      change (if hf : (liftWidth f).val 0 = Fin.last h then Sum.inl (tail (liftWidth f))
        else Sum.inr (lowerWidth (liftWidth f) hf)) = Sum.inr f
      rw [dif_neg he]
      rfl

lemma bits_prepend {h m : ℕ} (f : Rows (h+1) m) : bits (prependMax f) = h + bits f := by
  simp [bits,prependMax,Fin.sum_univ_succ]

lemma bits_lift {h m : ℕ} (f : Rows h m) : bits (liftWidth f) = bits f := rfl

def total (q : ℝ) (h m : ℕ) : ℝ := ∑ f : Rows h m, q^(bits f)

lemma step (q : ℝ) (h m : ℕ) :
    total q (h+1) (m+1) = q^h * total q (h+1) m + total q h (m+1) := by
  classical
  unfold total
  rw [← (rowSplit h m).symm.sum_comp (fun f ↦ q^(bits f)), Fintype.sum_sum_type]
  change (∑ f : Rows (h+1) m, q^(bits (prependMax f))) +
     (∑ f : Rows h (m+1), q^(bits (liftWidth f))) = _
  simp only [bits_prepend,bits_lift,pow_add,mul_sum]

lemma zero_length (q : ℝ) (h : ℕ) : total q h 0 = 1 := by
  let e : Rows h 0 := ⟨Fin.elim0,fun i ↦ Fin.elim0 i⟩
  let _ : Unique (Rows h 0) := ⟨⟨e⟩,fun f ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩
  simp [total,bits]

lemma zero_width (q : ℝ) (m : ℕ) : total q 0 (m+1) = 0 := by
  let _ : IsEmpty (Rows 0 (m+1)) := ⟨fun f ↦ Fin.elim0 (f.val 0)⟩
  simp [total]

theorem total_eq {q : ℝ} (hq : 1 < q) (h m : ℕ) :
    total q h m = gauss q (h+m-1) m := by
  induction h generalizing m with
  | zero =>
    cases m with
    | zero => simp [zero_length,gzero hq]
    | succ m => simp [zero_width,gover (Nat.lt_succ_self m)]
  | succ h ih =>
    induction m with
    | zero => simp [zero_length,gzero hq]
    | succ m ihm =>
      rw [step,ihm,ih]
      have H := gpascal hq (h+m) m
      rw [show h+1+(m+1)-1 = h+m+1 by omega,
        show h+1+m-1 = h+m by omega,show h+(m+1)-1 = h+m by omega]
      simpa [add_comm] using H.symm

theorem row_count {q : ℝ} (hq : 1 < q) (h m : ℕ) :
    (∑ z : Rows h m, q ^ (∑ i, (z.val i).val)) = gauss q (h+m-1) m :=
  total_eq hq h m

abbrev RisingRows (h m : ℕ) := {f : Fin m → Fin h // Monotone f}

noncomputable instance risingFintype (h m : ℕ) : Fintype (RisingRows h m) := Fintype.ofFinite _

def complement (h m : ℕ) : RisingRows h m ≃ Rows h m where
  toFun f := ⟨fun i ↦ (f.val i).rev,fun _ _ hij ↦ Fin.rev_le_rev.mpr (f.property hij)⟩
  invFun f := ⟨fun i ↦ (f.val i).rev,fun _ _ hij ↦ Fin.rev_le_rev.mpr (f.property hij)⟩
  left_inv f := Subtype.ext (funext fun i ↦ Fin.rev_rev (f.val i))
  right_inv f := Subtype.ext (funext fun i ↦ Fin.rev_rev (f.val i))

theorem rising_count {q : ℝ} (hq : 1 < q) (h m : ℕ) :
    (∑ z : RisingRows h m, q ^ (∑ i, (h-1-(z.val i).val))) = gauss q (h+m-1) m := by
  rw [←row_count hq, ←(complement h m).sum_comp]
  apply sum_congr rfl
  intro f _
  congr 1
  apply sum_congr rfl
  intro i _
  simp [complement,Fin.val_rev]
  omega

end SandpileBoxes
