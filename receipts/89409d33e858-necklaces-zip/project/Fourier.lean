import Minor
import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr

set_option linter.unusedSectionVars false
namespace Necklace
open Matrix
noncomputable section
variable {K : Type} [Field K] {n k : ℕ} [NeZero n] {ζ : K}

def fourier (ζ : K) (n : ℕ) [NeZero n] := Matrix.of fun i j : ZMod n => χ ζ (i*j)

theorem nonsing (h : IsPrimitiveRoot ζ n) : IsUnit (fourier ζ n).det := by
  let e := (ZMod.finEquiv n).toEquiv
  have he : base n n = ⇑e := by
    funext i
    apply ZMod.val_injective
    rw [base,ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt]
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ m => rfl
  rw [← det_submatrix_equiv_self e, isUnit_iff_ne_zero]
  have p := standard h (le_refl n) e e.injective
  rw [he] at p
  exact p

theorem expand (ζ : K) (W : Matrix (Fin k) (ZMod n) K) (y : Fin k → ZMod n) :
    ((W * fourier ζ n).submatrix id y).det =
    ∑ x : Fin k → ZMod n, (∏ i, W i (x i)) * minor ζ x y := by
  simp only [minor, ← det_transpose (kernel ζ _ y)]
  rw [← det_transpose,det_apply']
  simp only [det_apply', transpose_apply, submatrix_apply, Matrix.mul_apply, id_eq, fourier,
    kernel, of_apply, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun (x : Fin k → ZMod n) σ =>
    (∏ i, W i (x i)) * ((↑↑(Equiv.Perm.sign σ) : K) * ∏ i, χ ζ (x i * y (σ i))))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib]
  ac_rfl

end
end Necklace

namespace Necklace
open Matrix
noncomputable section
variable {K : Type} [Field K] {n k : ℕ} [NeZero n] {ζ : K}

def proj (A : Sub n k) : Matrix (Fin k) (ZMod n) K :=
  Matrix.of fun i j => if atS A i = j then 1 else 0

theorem delta (A B : Sub n k) :
    ((proj A : Matrix _ _ K).submatrix id (atS B)).det = if B=A then 1 else 0 := by
  split
  · subst B
    have e : (proj A : Matrix _ _ K).submatrix id (atS A) = 1 := by
      ext i j; simp [proj,one_apply,(inj A).eq_iff]
    rw [e,det_one]
  · rename_i h
    obtain ⟨j,hj⟩ : ∃ j, atS B j ∉ A.val := by
      by_contra! h'
      apply h; apply Subtype.ext; apply Finset.eq_of_subset_of_card_le _ (by rw [A.property,B.property])
      intro a ha; obtain ⟨i,rfl⟩ := (rangeS B a).mp ha; exact h' i
    apply det_eq_zero_of_column_eq_zero j
    intro i
    have hi : atS A i ≠ atS B j := fun e => hj ((rangeS A _).mpr ⟨i,e⟩)
    simp [proj,hi]

theorem independent (h : IsPrimitiveRoot ζ n) (w : Sub n k → K)
    (hw : ∀ x : Fin k → ZMod n, ∑ B, minor ζ x (atS B) * w B = 0) : w = 0 := by
  funext A
  let W : Matrix (Fin k) (ZMod n) K := proj A * (fourier ζ n)⁻¹
  have he : W * fourier ζ n = proj A := by
    rw [show W = _ from rfl, Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (nonsing h), Matrix.mul_one]
  have z : ∑ B, ((W * fourier ζ n).submatrix id (atS B)).det * w B = 0 := by
    simp only [expand,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]; simp [← Finset.mul_sum, hw]
  simp [he,delta] at z
  exact z

end
end Necklace

namespace Necklace
open Matrix
noncomputable section
variable {K : Type} [Field K] {n k : ℕ} [NeZero n] {ζ : K}

def rows (x : Fin k → ZMod n) (hx : Function.Injective x) : Sub n k :=
  ⟨Finset.univ.image x,by rw [Finset.card_image_of_injective _ hx,Finset.card_univ,Fintype.card_fin]⟩

theorem reorder (A : Sub n k) (x : Fin k → ZMod n) (hx : Function.Injective x)
    (hxA : ∀ i, x i ∈ A.val) : ∃ σ : Equiv.Perm (Fin k), x = atS A ∘ σ := by
  let f : Fin k → A.val := fun i => ⟨x i, hxA i⟩
  have hf : Function.Injective f := fun i j e => hx (congrArg Subtype.val e)
  have hc : Fintype.card (Fin k) = Fintype.card A.val := Fintype.card_congr (ix A)
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hc⟩)
  refine ⟨e.trans (ix A).symm,?_⟩
  funext i; simp [atS]; rfl

theorem minorPerm (ζ : K) (σ : Equiv.Perm (Fin k)) (x y : Fin k → ZMod n) :
    minor ζ (x ∘ σ) y = (↑↑(Equiv.Perm.sign σ) : K) * minor ζ x y :=
  det_permute σ (kernel ζ x y)

def ratio (ζ : K) (A B : Sub n k) := minor ζ (atS A) (atS B) / minor ζ (atS A) (base n k)

theorem independentRatio (h : IsPrimitiveRoot ζ n) (le : k ≤ n) (w : Sub n k → K)
    (hw : ∀ A, ∑ B, ratio ζ A B * w B = 0) : w = 0 := by
  apply independent h
  intro x
  by_cases hx : Function.Injective x
  · let A := rows x hx
    obtain ⟨σ,e⟩ := reorder A x hx (by intro i; exact Finset.mem_image_of_mem x (Finset.mem_univ _))
    have z := hw A
    simp only [ratio,div_mul_eq_mul_div] at z
    simp only [div_eq_mul_inv,← Finset.sum_mul] at z
    have z' := (mul_eq_zero.mp z).resolve_right (inv_ne_zero (standard h le _ (inj A)))
    simp only [e,minorPerm,mul_assoc,← Finset.mul_sum,z',mul_zero]
  · obtain ⟨i,j,e,ne⟩ := Function.not_injective_iff.mp hx
    apply Finset.sum_eq_zero
    intro B _
    rw [minor,det_zero_of_row_eq ne (by funext l; simp [kernel,e]),zero_mul]

end
end Necklace

namespace Necklace
open Matrix
noncomputable section
variable {K : Type} [Field K] {n k : ℕ} [NeZero n] {ζ : K}

def rot (t : ZMod n) (A : Sub n k) : Sub n k :=
  ⟨A.val.map (Equiv.addRight t).toEmbedding, by rw [Finset.card_map,A.property]⟩
theorem mem_rot (t a : ZMod n) (A : Sub n k) :
    a ∈ (rot t A).val ↔ ∃ b ∈ A.val, b+t=a := by exact Finset.mem_map

@[simp] theorem rot_zero (A : Sub n k) : rot 0 A = A := by
  apply Subtype.ext; ext; simp [mem_rot]
theorem rot_add (s t : ZMod n) (A : Sub n k) : rot (s+t) A = rot s (rot t A) := by
  apply Subtype.ext; ext a
  simp only [mem_rot]
  constructor
  · rintro ⟨b,hb,rfl⟩; exact ⟨b+t,⟨b,hb,rfl⟩,by ac_rfl⟩
  · rintro ⟨_,⟨b,hb,rfl⟩,rfl⟩; exact ⟨b,hb,by ac_rfl⟩

theorem chi_sum (h : IsPrimitiveRoot ζ n) {ι : Type} (s : Finset ι) (f : ι → ZMod n) :
    χ ζ (∑ i ∈ s, f i) = ∏ i ∈ s, χ ζ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [χ]
  | insert i s e ih => rw [Finset.sum_insert e, Finset.prod_insert e, chi_add h, ih]

theorem minorShift (h : IsPrimitiveRoot ζ n) (t : ZMod n) (x y : Fin k → ZMod n) :
    minor ζ (fun i => x i+t) y = χ ζ (t * ∑ i, y i) * minor ζ x y := by
  have e : kernel ζ (fun i => x i+t) y = Matrix.of fun i j => χ ζ (t*y j) * kernel ζ x y i j := by
    ext i j; simp only [kernel,of_apply,add_mul,chi_add h]; rw [mul_comm]
  rw [minor,e,det_mul_row,Finset.mul_sum,chi_sum h]; rfl

theorem baseSum : ∑ i, base n k i = (k.choose 2 : ZMod n) := by
  rw [Nat.choose_two_right,← Finset.sum_range_id,← Fin.sum_univ_eq_sum_range (fun i => i),Nat.cast_sum]
  rfl

end
end Necklace

namespace Necklace
open Matrix
noncomputable section
variable {K : Type} [Field K] {n k : ℕ} [NeZero n] {ζ : K}

theorem chi_ne (h : IsPrimitiveRoot ζ n) (x : ZMod n) : χ ζ x ≠ 0 :=
  pow_ne_zero _ (h.ne_zero (NeZero.ne _))

theorem ratioShift (h : IsPrimitiveRoot ζ n) (t : ZMod n) (A B : Sub n k) :
    ratio ζ (rot t A) B = χ ζ (t * (weight B - (k.choose 2 : ZMod n))) * ratio ζ A B := by
  let x := fun i => atS A i + t
  have hx : Function.Injective x := fun i j e => inj A (add_right_cancel e)
  obtain ⟨σ,e⟩ := reorder (rot t A) x hx (fun i =>
    (mem_rot _ _ _).mpr ⟨_,(ix A i).property,rfl⟩)
  have he : minor ζ x (atS B) / minor ζ x (base n k) = ratio ζ (rot t A) B := by
    rw [e,minorPerm,minorPerm, mul_div_mul_left]
    · rfl
    · exact ((Equiv.Perm.sign σ).isUnit.map (Int.castRingHom K)).ne_zero
  rw [← he,show x = _ from rfl,minorShift h,minorShift h,sumS,baseSum,mul_div_mul_comm,ratio]
  congr 1
  apply (div_eq_iff (chi_ne h _)).mpr
  rw [← chi_add h,← mul_add,sub_add_cancel]

theorem obstruction (h : IsPrimitiveRoot ζ n) {A B : Sub n k} (e : ratio ζ A B ≠ 0)
    {t : ZMod n} (p : rot t A = A) : t*(weight B - (k.choose 2 : ZMod n)) = 0 := by
  have a := ratioShift h t A B
  rw [p] at a
  apply chi_inj h
  apply mul_right_cancel₀ e
  rw [← a]; simp [χ]

end
end Necklace

namespace Necklace
open Matrix
noncomputable section
variable {K : Type} [Field K] {n k : ℕ} [NeZero n] {ζ : K}

def per (A : Sub n k) := Function.minimalPeriod (rot 1) A
def freq (A : Sub n k) := n / per A

theorem periodic (A : Sub n k) (m : ℕ) :
    Function.IsPeriodicPt (rot 1) m A ↔ rot (m : ZMod n) A = A := by
  have e : (rot 1)^[m] A = rot (m : ZMod n) A := by
    induction m with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply',ih,Nat.cast_succ,add_comm,rot_add]
  exact iff_of_eq (congrArg (· = A) e)
theorem per_iff (A : Sub n k) (m : ℕ) : rot (m : ZMod n) A = A ↔ per A ∣ m :=
  (periodic A m).symm.trans Function.isPeriodicPt_iff_minimalPeriod_dvd
theorem per_pos (A : Sub n k) : 0 < per A :=
  Function.IsPeriodicPt.minimalPeriod_pos (NeZero.pos n) ((periodic A n).mpr (by simp))
theorem per_dvd (A : Sub n k) : per A ∣ n := (per_iff A n).mp (by simp)
theorem pf (A : Sub n k) : per A * freq A = n := Nat.mul_div_cancel' (per_dvd A)
theorem freq_pos (A : Sub n k) : 0 < freq A := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) (per_dvd A)) (per_pos A)
theorem freq_dvd (A : Sub n k) : freq A ∣ n := ⟨per A,by rw [mul_comm,pf]⟩
theorem stabilizer (A : Sub n k) (t : ZMod n) : rot t A = A ↔ (freq A : ZMod n) * t = 0 := by
  have e := per_iff A t.val
  rw [ZMod.natCast_zmod_val] at e
  rw [e,← Nat.mul_dvd_mul_iff_right (freq_pos A),pf,← ZMod.natCast_eq_zero_iff,
      Nat.cast_mul,ZMod.natCast_zmod_val,mul_comm]
theorem ann (A : Sub n k) (m : ℕ) :
    (per A : ZMod n) * (m : ZMod n) = 0 ↔ freq A ∣ m := by
  rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff,show (n ∣ per A * m) = (per A * freq A ∣ per A * m) from
    congrArg (· ∣ per A * m) (pf A).symm,Nat.mul_dvd_mul_iff_left (per_pos A)]
theorem freq_weight (A : Sub n k) : freq A ∣ k := by
  rw [← ann]
  have e := congrArg weight ((per_iff A (per A)).mpr (dvd_refl _))
  simp only [weight,rot,Finset.sum_map,Equiv.coe_toEmbedding,Equiv.coe_addRight,
    Finset.sum_add_distrib,Finset.sum_const,A.property,nsmul_eq_mul] at e
  rw [mul_comm]
  exact add_left_cancel (e.trans (add_zero _).symm)

end
end Necklace

namespace Necklace
open Matrix
noncomputable section
variable {K : Type} [Field K] {n k : ℕ} [NeZero n] {ζ : K}

def orbit (A : Sub n k) : Set (Sub n k) := Set.range fun t : ZMod n => rot t A
theorem orbit_ne (A : Sub n k) : (orbit A).Nonempty := ⟨A,0,rot_zero A⟩
def rep (A : Sub n k) := (orbit_ne A).choose
theorem rep_rot (A : Sub n k) (s : ZMod n) : rep (rot s A) = rep A := by
  have e : orbit (rot s A) = orbit A := by
    ext B
    constructor
    · rintro ⟨t,rfl⟩; exact ⟨t+s,rot_add t s A⟩
    · rintro ⟨t,rfl⟩; exact ⟨t-s,by dsimp; rw [← rot_add,sub_add_cancel]⟩
  unfold rep
  generalize_proofs p q
  congr
theorem rep_shift (A : Sub n k) : ∃ t, rot t (rep A) = A := by
  obtain ⟨u,e⟩ := (orbit_ne A).choose_spec
  change rot u A = rep A at e
  exact ⟨-u,by rw [← e,← rot_add,neg_add_cancel,rot_zero]⟩
def offset (A : Sub n k) := (rep_shift A).choose
theorem offset_spec (A : Sub n k) : rot (offset A) (rep A) = A := (rep_shift A).choose_spec
@[simp] theorem rep_rep (A : Sub n k) : rep (rep A) = rep A :=
  (rep_rot _ (offset A)).symm.trans (congrArg rep (offset_spec A))
theorem freq_rot (A : Sub n k) (s : ZMod n) : freq (rot s A) = freq A := by
  have p (t : ZMod n) : rot t (rot s A) = rot s A ↔ rot t A = A := by
    rw [← rot_add,add_comm,rot_add]
    constructor
    · intro e; have a := congrArg (rot (-s)) e; simpa [← rot_add] using a
    · intro e; rw [e]
  have e : per (rot s A) = per A := by
    apply Nat.dvd_antisymm
    · rw [← per_iff,p,per_iff]
    · rw [← per_iff,← p,per_iff]
  rw [freq,freq,e]
@[simp] theorem freq_rep (A : Sub n k) : freq (rep A) = freq A :=
  (freq_rot _ (offset A)).symm.trans (congrArg freq (offset_spec A))

end
end Necklace

namespace Necklace
open Matrix
noncomputable section
variable {K : Type} [Field K] {n k : ℕ} [NeZero n] {ζ : K}

def label (A : Sub n k) : ZMod n := (k.choose 2 : ZMod n) + ↑(freq A) * offset A
def admissible (A : Sub n k) (r : ZMod n) := freq A ∣ (r - (k.choose 2 : ZMod n)).val

theorem label_rot (A : Sub n k) (s : ZMod n) :
    label (rot s (rep A)) = (k.choose 2 : ZMod n) + ↑(freq A) * s := by
  have e := offset_spec (rot s (rep A))
  rw [rep_rot,rep_rep] at e
  have a := congrArg (rot (-s)) e
  rw [← rot_add,← rot_add,neg_add_cancel,rot_zero,stabilizer,freq_rep,neg_add_eq_sub,mul_sub,
    sub_eq_zero] at a
  rw [label,freq_rot,freq_rep,a]
theorem unique_label {A B : Sub n k} (e : rep A = rep B) (h : label A = label B) : A = B := by
  have f : freq A = freq B := by rw [← freq_rep A,e,freq_rep]
  rw [label,label,f,add_right_inj] at h
  have p : rot (offset A-offset B) (rep B) = rep B := by
    rw [stabilizer,freq_rep,mul_sub,h,sub_self]
  have z := congrArg (rot (offset B)) p
  rw [← rot_add,add_sub_cancel,offset_spec,← e,offset_spec] at z
  exact z

theorem admiss_iff (A : Sub n k) (r : ZMod n) :
    admissible A r ↔ ↑(per A) * (r - (k.choose 2 : ZMod n)) = 0 := by
  rw [admissible,← ann,ZMod.natCast_zmod_val]
theorem label_ok (A : Sub n k) : admissible A (label A) := by
  rw [admiss_iff,label,add_sub_cancel_left,← mul_assoc,← Nat.cast_mul,pf,ZMod.natCast_self,zero_mul]
def liftRow (A : Sub n k) (r : ZMod n) :=
  rot (((r - (k.choose 2 : ZMod n)).val / freq A : ℕ) : ZMod n) (rep A)
theorem lift_rep (A : Sub n k) (r : ZMod n) : rep (liftRow A r) = rep A := by
  rw [liftRow,rep_rot,rep_rep]
theorem lift_label {A : Sub n k} {r : ZMod n} (h : admissible A r) : label (liftRow A r) = r := by
  rw [liftRow,label_rot,← Nat.cast_mul,Nat.mul_div_cancel' h,ZMod.natCast_zmod_val,add_sub_cancel]
theorem allowed (h : IsPrimitiveRoot ζ n) {A B : Sub n k} (e : ratio ζ A B ≠ 0) :
    admissible A (weight B) :=
  (admiss_iff A _).mpr (obstruction h e ((per_iff A _).mpr (dvd_refl _)))

end
end Necklace

namespace Necklace
open Matrix
noncomputable section
variable {K : Type} [Field K] {n k : ℕ} [NeZero n] {ζ : K}

def masked (ζ : K) (n k : ℕ) [NeZero n] : Matrix (Sub n k) (Sub n k) K :=
  Matrix.of fun A B => if label A = weight B then ratio ζ A B else 0

theorem transfer (h : IsPrimitiveRoot ζ n) (w : Sub n k → K) (hw : masked ζ n k *ᵥ w = 0)
    (A : Sub n k) (r : ZMod n) :
    (∑ B, if r = weight B then ratio ζ A B * w B else 0) = 0 := by
  by_cases ok : admissible A r
  · let D := liftRow A r
    have e : label D = r := lift_label ok
    obtain ⟨t,ht⟩ : ∃ t, rot t D = A := by
      refine ⟨offset A - offset D, ?_⟩
      have u := offset_spec D
      rw [show rep D = rep A from lift_rep A r] at u
      calc
        _ = rot (offset A - offset D) (rot (offset D) (rep A)) := congrArg _ u.symm
        _ = A := by rw [← rot_add,sub_add_cancel,offset_spec]
    have z := congrFun hw D
    simp only [Matrix.mulVec,dotProduct,masked,of_apply,e,Pi.zero_apply] at z
    calc
      _ = χ ζ (t * (r - (k.choose 2 : ZMod n))) *
          ∑ B, (if r = weight B then ratio ζ D B else 0) * w B := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro B _
        split
        · rename_i eq; rw [← ht,ratioShift h,eq,mul_assoc]
        · simp
      _ = 0 := by rw [z,mul_zero]
  · apply Finset.sum_eq_zero
    intro B _
    split
    · rename_i eq
      have nz : ratio ζ A B = 0 := by
        by_contra ne; exact ok (eq.symm ▸ allowed h ne)
      rw [nz,zero_mul]
    · rfl

theorem maskUnit (h : IsPrimitiveRoot ζ n) (le : k ≤ n) : IsUnit (masked ζ n k).det := by
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro u v e
  apply sub_eq_zero.mp
  apply independentRatio h le
  intro A
  have z : masked ζ n k *ᵥ (u-v) = 0 := by rw [Matrix.mulVec_sub,e,sub_self]
  have s := Finset.sum_eq_zero (s := Finset.univ) (fun r _ => transfer h _ z A r)
  rw [Finset.sum_comm] at s
  simpa using s

end
end Necklace

namespace Necklace
open Matrix
noncomputable section
variable {K : Type} [Field K] {n k : ℕ} [NeZero n] {ζ : K}

structure Matching (ζ : K) (n k : ℕ) [NeZero n] where
  perm : Equiv.Perm (Sub n k)
  aligns : ∀ B, label (perm B) = weight B
  supports : ∀ B, minor ζ (atS (perm B)) (atS B) ≠ 0

theorem matching_exists (h : IsPrimitiveRoot ζ n) (le : k ≤ n) : Nonempty (Matching ζ n k) := by
  have z := (maskUnit h le).ne_zero
  rw [det_apply'] at z
  obtain ⟨σ,_,p⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
  have nz (B : Sub n k) : masked ζ n k (σ B) B ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul p)) B (Finset.mem_univ _)
  have e (B : Sub n k) : label (σ B) = weight B := by
    by_contra ne; exact nz B (by simp [masked,ne])
  refine ⟨σ,e,fun B => ?_⟩
  intro bad; exact nz B (by simp [masked,ratio,bad])

abbrev Fiber (k : ℕ) (r : ZMod n) := {B : Sub n k // weight B = r}
abbrev Orbits (k : ℕ) (r : ZMod n) := {A : Sub n k // rep A = A ∧ admissible A r}

def bij (M : Matching ζ n k) (r : ZMod n) : Fiber k r ≃ Orbits k r where
  toFun B := ⟨rep (M.perm B.val),rep_rep _,by
    rw [admissible,freq_rep]; have z := label_ok (M.perm B.val); rw [M.aligns,B.property] at z; exact z⟩
  invFun A := ⟨M.perm.symm (liftRow A.val r),by
    rw [← M.aligns,Equiv.apply_symm_apply,lift_label A.property.2]⟩
  left_inv B := by
    apply Subtype.ext
    apply M.perm.injective
    simp only [Equiv.apply_symm_apply]
    apply unique_label
    · rw [lift_rep,rep_rep]
    · have h : admissible (rep (M.perm B.val)) r := by
        rw [admissible,freq_rep]; have z := label_ok (M.perm B.val); rw [M.aligns,B.property] at z; exact z
      rw [lift_label h,M.aligns,B.property]
  right_inv A := by
    apply Subtype.ext; simp only [Equiv.apply_symm_apply,lift_rep,A.property.1]

end
end Necklace
