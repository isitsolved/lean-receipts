import B26.Relations

/-! Exterior multiplication in the orthonormal ordered determinant basis. -/
namespace B26.Fock
noncomputable section
open Finset
variable {ι : Type*} [LinearOrder ι]

def sign (a b : Finset ι) := ∏ i ∈ a, phase i b

def wedge (x y : State ι) : State ι := fun s =>
  ∑ a ∈ s.powerset, sign a (s \ a) * x a * y (s \ a)

lemma wedge_deg {p q : ℕ} {x y : State ι} (hx : Degree p x) (hy : Degree q y) :
    Degree (p+q) (wedge x y) := by
  intro s hs
  refine sum_eq_zero fun a ha => ?_
  by_cases h : a.card = p
  · have hc := card_sdiff_add_card_eq_card (mem_powerset.mp ha)
    rw [hy _ (by omega),mul_zero]
  · rw [hx a h,mul_zero,zero_mul]

lemma phase_join {a s : Finset ι} (i : ι) (ha : a ⊆ s) :
    phase i a * phase i (s \ a) = phase i s := by
  have h : (s \ a).filter (· < i) = (s.filter (· < i)) \ (a.filter (· < i)) := by
    ext j
    simp only [mem_filter,mem_sdiff]
    tauto
  have e := card_sdiff_add_card_eq_card (filter_subset_filter (fun j => j < i) ha)
  unfold phase
  rw [h,mul_comm,← pow_add,e]

lemma sign_left (i : ι) {s a : Finset ι} (hi : i ∉ s) (ha : a ⊆ s) :
    sign (insert i a) (s \ a) * phase i a = phase i s * sign a (s \ a) := by
  unfold sign
  rw [prod_insert (notMem_mono ha hi), ← phase_join i ha]
  ring

lemma sign_right (i : ι) {s a : Finset ι} (hi : i ∉ s) (ha : a ⊆ s) :
    sign a (insert i (s \ a)) * phase i (s \ a) =
      (-1:ℂ)^a.card * phase i s * sign a (s \ a) := by
  have h : (∏ j ∈ a, if i < j then (-1:ℂ) else 1) = (-1:ℂ)^a.card * phase i a := by
    unfold phase
    rw [← prod_const,← prod_const,prod_filter,← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    have he : i ≠ j := fun e => hi (e.symm ▸ ha hj)
    rcases lt_or_gt_of_ne he with h|h
    · simp [h,not_lt.mpr h.le]
    · simp [h,not_lt.mpr h.le]
  have hh : i ∉ s \ a := notMem_mono sdiff_subset hi
  unfold sign
  simp_rw [fun j => phase_new j i _ hh]
  rw [prod_mul_distrib,h,← phase_join i ha]
  ring

lemma cre_wedge_l (i : ι) (x y : State ι) :
    wedge (cre i x) y = cre i (wedge x y) := by
  funext s
  by_cases hs : i ∈ s
  · let r := s.erase i
    have hr : i ∉ r := by simp [r]
    have he : s = insert i r := (insert_erase hs).symm
    rw [he,wedge,cre,if_pos (mem_insert_self ..),phase_insert,erase_insert hr,
      sum_powerset_insert hr]
    rw [sum_eq_zero (s := r.powerset) (f := fun a => sign a (insert i r \ a) *
        cre i x a * y (insert i r \ a)) (by
      intro a ha; simp [cre,notMem_mono (mem_powerset.mp ha) hr]), zero_add]
    rw [wedge,mul_sum]
    refine sum_congr rfl fun a ha => ?_
    have hu := mem_powerset.mp ha
    have hn := notMem_mono hu hr
    rw [insert_sdiff_insert, sdiff_insert_of_notMem hr,cre,if_pos (mem_insert_self ..),
      phase_insert,erase_insert hn,← mul_assoc,sign_left i hr hu]
    ring
  · rw [cre,if_neg hs]
    refine sum_eq_zero fun a ha => ?_
    simp [cre,notMem_mono (mem_powerset.mp ha) hs]

lemma cre_wedge_r {p : ℕ} {x : State ι} (hx : Degree p x) (i : ι) (y : State ι) :
    wedge x (cre i y) = ((-1:ℝ)^p) • cre i (wedge x y) := by
  funext s
  rw [Pi.smul_apply,Complex.real_smul]
  by_cases hs : i ∈ s
  · let r := s.erase i
    have hr : i ∉ r := by simp [r]
    have he : s = insert i r := (insert_erase hs).symm
    rw [he,cre,wedge,if_pos (mem_insert_self ..),phase_insert,erase_insert hr,
      sum_powerset_insert hr]
    rw [sum_eq_zero (s := r.powerset) (f := fun a => sign (insert i a)
        (insert i r \ insert i a) * x (insert i a) * cre i y (insert i r \ insert i a)) (by
      intro a _; simp [cre]), add_zero]
    rw [wedge,mul_sum,mul_sum]
    refine sum_congr rfl fun a ha => ?_
    have hu := mem_powerset.mp ha
    have hn := notMem_mono hu hr
    have hna : i ∉ r \ a := notMem_mono sdiff_subset hr
    rw [insert_sdiff_of_notMem _ hn,cre,if_pos (mem_insert_self ..),phase_insert,erase_insert hna]
    by_cases h : a.card = p
    · push_cast
      rw [← h]
      linear_combination (x a * y (r \ a)) * sign_right i hr hu
    · rw [hx _ h]; ring
  · rw [cre, if_neg hs,mul_zero]
    refine sum_eq_zero fun a _ => ?_
    simp [cre,hs]

end
end B26.Fock
