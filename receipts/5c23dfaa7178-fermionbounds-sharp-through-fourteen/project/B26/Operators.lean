import B26.Fock

namespace B26.Fock
noncomputable section
open Finset
variable {ι : Type*} [LinearOrder ι]

private lemma crossing (i j : ι) (s : Finset ι) (hne : i ≠ j)
    (hi : i ∉ s) (hj : j ∉ s) :
    phase i (insert j s) * phase j s + phase j (insert i s) * phase i s = 0 := by
  rw [phase_new _ _ _ hj,phase_new _ _ _ hi]
  rcases lt_or_gt_of_ne hne with h|h
  · rw [if_neg (not_lt.mpr h.le),if_pos h]; ring
  · rw [if_pos h,if_neg (not_lt.mpr h.le)]; ring

lemma car_index (i j : ι) (x : State ι) :
    ann i (cre j x) + cre j (ann i x) = if i=j then x else 0 := by
  funext s
  by_cases he : i=j
  · subst j; rw [if_pos rfl,Pi.add_apply,occ,emptyOcc]; split <;> simp
  rw [if_neg he,Pi.add_apply, Pi.zero_apply]
  by_cases hi : i ∈ s
  · simp [ann,cre,hi,he]
  by_cases hj : j ∈ s
  · have hx : i ∉ s.erase j := fun h => hi (erase_subset j s h)
    have h := crossing i j (s.erase j) he hx (by simp)
    rw [insert_erase hj] at h
    have p : phase j (insert i s) = phase j (insert i (s.erase j)) := by
      rw [← phase_erase j (insert i s),erase_insert_of_ne he]
    simp only [ann,cre,if_neg hi,mem_insert,(Ne.symm he),hj,or_true,if_true,
      erase_insert_of_ne he, if_neg hx,p]
    have g := congrArg (fun z => z * phase j (s.erase j) * phase j (insert i (s.erase j)) *
      x (insert i (s.erase j))) h
    have m := phase_sq j (s.erase j)
    have n := phase_sq j (insert i (s.erase j))
    rw [phase_erase j s] at m g
    simp only [zero_mul] at g
    linear_combination g - (phase i s * phase j (insert i (s.erase j)) * x (insert i (s.erase j))) * m -
      (phase i (s.erase j) * phase j s * x (insert i (s.erase j))) * n
  · simp [ann,cre,hi,hj,(Ne.symm he)]

lemma cre_index (i j : ι) (x : State ι) :
    cre i (cre j x) + cre j (cre i x) = 0 := by
  funext s
  by_cases he : i = j
  · subst j; simp [cre]
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · let r := (s.erase i).erase j
      have er : r = (s.erase j).erase i := by
        ext k; simp [r,and_left_comm]
      have ir : i ∉ r := by simp [r]
      have jr : j ∉ r := by simp [r]
      have h := crossing i j r he ir jr
      have e1 : insert j r = s.erase i := insert_erase (mem_erase.mpr ⟨(Ne.symm he),hj⟩)
      have e2 : insert i r = s.erase j := by rw [er]; exact insert_erase (mem_erase.mpr ⟨he,hi⟩)
      rw [e1,e2,phase_erase i s,phase_erase j s] at h
      have h1 : phase j r = phase j (s.erase i) := phase_erase ..
      have h2 : phase i r = phase i (s.erase j) := by rw [er,phase_erase]
      rw [h1,h2] at h
      have hr := congrArg (fun z => z*x r) h
      simp only [add_mul,mul_assoc,zero_mul] at hr
      simp only [Pi.add_apply, cre, hi,hj,if_true,mem_erase,ne_eq,he,(Ne.symm he),not_false_eq_true,
        and_self,Pi.zero_apply,← er]
      exact hr
    · simp [cre,hj]
  · simp [cre,hi]

variable [Fintype ι]
def lower (e : ι → ℝ) (x : State ι) := ∑ i, e i • ann i x
def raise (e : ι → ℝ) (x : State ι) := ∑ i, e i • cre i x

lemma lower_unit (i : ι) (x : State ι) : lower (Balance.unitVec i) x = ann i x := by
  simp [lower,Balance.unitVec, ite_smul]

lemma raise_unit (i : ι) (x : State ι) : raise (Balance.unitVec i) x = cre i x := by
  simp [raise,Balance.unitVec, ite_smul]

lemma adj (e : ι → ℝ) (x y : State ι) : ip (raise e x) y = ip x (lower e y) := by
  unfold raise lower
  rw [ip_comm x,ip_sum,ip_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [ip_smul,ip_smul,adjoint,ip_comm]

lemma raise_line (e f : ι → ℝ) (a : ℝ) (x : State ι) :
    raise (a • e + f) x = a • raise e x + raise f x := by
  simp only [raise, Pi.add_apply,Pi.smul_apply,smul_eq_mul, add_smul,mul_smul,
    sum_add_distrib,smul_sum]

lemma lower_line (e f : ι → ℝ) (a : ℝ) (x : State ι) :
    lower (a • e + f) x = a • lower e x + lower f x := by
  simp only [lower,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,mul_smul,
    sum_add_distrib,smul_sum]

lemma raise_sum (i : ι) (e : ι → ℝ) (x : ι → State ι) :
    cre i (∑ j, e j • x j) = ∑ j, e j • cre i (x j) := by
  funext s
  by_cases h : i ∈ s <;> simp [cre,h,Finset.sum_apply,mul_sum,Complex.real_smul,mul_left_comm]

lemma lower_sum (i : ι) (e : ι → ℝ) (x : ι → State ι) :
    ann i (∑ j, e j • x j) = ∑ j, e j • ann i (x j) := by
  funext s
  by_cases h : i ∈ s <;> simp [ann,h,Finset.sum_apply,mul_sum,Complex.real_smul,mul_left_comm]

end
end B26.Fock
