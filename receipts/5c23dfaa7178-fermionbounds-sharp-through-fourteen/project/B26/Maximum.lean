import B26.Pauli

/-! The graded product rule for complex contractions. -/
namespace B26.Fock
open Finset
open scoped ComplexConjugate
noncomputable section
variable {ι : Type*} [LinearOrder ι]

lemma wedge_empty {x : State ι} (hx : Degree 0 x) (y : State ι) :
    wedge x y = x ∅ • y := by
  funext s
  rw [wedge,sum_eq_single ∅]
  · simp [sign]
  · intro t _ ht; simp [hx t (mt card_eq_zero.mp ht)]
  · simp

lemma wedge_cl (a : ℂ) (x y : State ι) : wedge (a • x) y = a • wedge x y := by
  funext s
  simp [wedge,mul_sum,mul_left_comm,mul_assoc]

lemma wedge_cr (a : ℂ) (x y : State ι) : wedge x (a • y) = a • wedge x y := by
  funext s
  simp [wedge,mul_sum,mul_left_comm,mul_assoc]

lemma wedge_al (x y z : State ι) : wedge (x+y) z = wedge x z + wedge y z := by
  funext s; simp [wedge,mul_add,add_mul,sum_add_distrib]

lemma wedge_ar (x y z : State ι) : wedge x (y+z) = wedge x y + wedge x z := by
  funext s; simp [wedge,mul_add,sum_add_distrib]

lemma ann_add (i : ι) (x y : State ι) : ann i (x+y) = ann i x + ann i y := by
  funext s; by_cases h : i ∈ s <;> simp [ann,h,mul_add]

lemma cre_add (i : ι) (x y : State ι) : cre i (x+y) = cre i x + cre i y := by
  funext s; by_cases h : i ∈ s <;> simp [cre,h,mul_add]

lemma cre_scale (i : ι) (a : ℂ) (x : State ι) : cre i (a • x) = a • cre i x := by
  funext s; by_cases h : i ∈ s <;> simp [cre,h,mul_left_comm]

lemma ann_finsum {α : Type*} (i : ι) (s : Finset α) (f : α → State ι) :
    ann i (∑ j ∈ s, f j) = ∑ j ∈ s, ann i (f j) := by
  funext t; by_cases h : i ∈ t <;> simp [ann,h,Finset.sum_apply,mul_sum]

variable [Fintype ι]

lemma ann_wedge {p : ℕ} {x : State ι} (hx : Degree p x) (i : ι) (y : State ι) :
    ann i (wedge x y) = wedge (ann i x) y + ((-1:ℂ)^p) • wedge x (ann i y) := by
  induction p generalizing x with
  | zero =>
    have h : ann i x = 0 := by
      funext s; simp [ann,hx _ (show (insert i s).card ≠ 0 by simp)]
    rw [wedge_empty hx,ann_scale,h,wedge_empty hx,pow_zero,one_smul]
    have hz : wedge (0 : State ι) y = 0 := by funext s; simp [wedge]
    rw [hz,zero_add]
  | succ p ih =>
    have aux (j : ι) (u : State ι) (hu : Degree p u) :
        ann i (wedge (cre j u) y) = wedge (ann i (cre j u)) y +
          ((-1:ℂ)^(p+1)) • wedge (cre j u) (ann i y) := by
      have h : ann i (cre j (wedge u y)) + cre j (ann i (wedge u y)) =
          wedge (ann i (cre j u) + cre j (ann i u)) y := by
        rw [car_index,car_index]
        split
        · rfl
        · funext s; simp [wedge]
      rw [ih hu,cre_add,cre_scale,wedge_al,cre_wedge_l] at h
      rw [cre_wedge_l,cre_wedge_l,pow_succ,mul_neg_one,neg_smul]
      rw [← sub_eq_add_neg,eq_sub_iff_add_eq]
      rw [← add_assoc] at h
      rw [add_right_comm] at h
      exact add_right_cancel h
    have hh := congrArg (fun f : ι → State ι => ∑ j, f j)
      (funext (fun j => aux j _ (ann_deg hx j)))
    simp only [sum_add_distrib,← smul_sum,← ann_finsum,← wedge_lsum,number hx] at hh
    rw [← Complex.coe_smul, wedge_cl,ann_scale,ann_scale,wedge_cl,wedge_cl,
      smul_comm ((-1:ℂ)^(p+1)),← smul_add] at hh
    exact smul_right_injective _ (by exact_mod_cast Nat.succ_ne_zero p : (((p+1 : ℕ):ℝ):ℂ) ≠ 0) hh

lemma annihilate_wedge {p : ℕ} {x : State ι} (hx : Degree p x)
    (e : ι → ℂ) (y : State ι) :
    annihilate e (wedge x y) =
    wedge (annihilate e x) y + ((-1:ℂ)^p) • wedge x (annihilate e y) := by
  unfold annihilate
  simp only [wedge_lsum,wedge_rsum,smul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [ann_wedge hx,smul_add,wedge_cl,wedge_cr,smul_comm (conj (e i))]

end
end B26.Fock

/-! Compactness and the two first-variation identities at an exterior maximum. -/
namespace B26.Fock
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι]

lemma sq_zero_iff (x : State ι) : sq x = 0 ↔ x = 0 := by
  rw [sq_eq]
  constructor
  · intro h
    funext s
    have hs := single_le_sum (s := univ) (f := fun t => ‖x t‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ s)
    rw [h] at hs
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (x s)])
  · intro h; simp [h]

lemma sq_scale (t : ℝ) (x : State ι) : sq (t • x) = t^2 * sq x := by
  unfold sq
  rw [ip_smul,ip_comm,ip_smul]; ring

lemma normalized {p : ℕ} {x : State ι} (hx : Degree p x) (h : x ≠ 0) :
    ∃ u : State ι, Degree p u ∧ sq u = 1 ∧ x = Real.sqrt (sq x) • u := by
  have hp := lt_of_le_of_ne (sq_nn x) (Ne.symm (mt (sq_zero_iff x).mp h))
  have hn := (Real.sqrt_pos_of_pos hp).ne'
  refine ⟨(Real.sqrt (sq x))⁻¹ • x,?_,?_,?_⟩
  · intro s hs; simp [hx s hs]
  · rw [sq_scale,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  · rw [smul_smul,mul_inv_cancel₀ hn,one_smul]

def unitForms (ι : Type*) [Fintype ι] (p : ℕ) :=
  {x : State ι | Degree p x ∧ sq x = 1}

lemma continuous_sq : Continuous (sq (ι := ι)) := by
  simp_rw [show sq (ι := ι) = (fun x => ∑ s, ‖x s‖^2) from funext sq_eq]
  exact continuous_finsetSum _ fun s _ => (continuous_apply s).norm.pow 2

lemma compact_forms (p : ℕ) : IsCompact (unitForms ι p) := by
  refine (isCompact_closedBall (0 : State ι) 1).of_isClosed_subset ?_ ?_
  · have hc : IsClosed {x : State ι | Degree p x} := by
      unfold Degree
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun s => ?_
      by_cases hs : s.card = p
      · simp [hs]
      · simpa only [hs,ne_eq,not_false_eq_true,true_implies] using
          (isClosed_eq (continuous_apply s : Continuous (fun x : State ι => x s))
            (continuous_const (y := (0:ℂ))))
    exact hc.inter (isClosed_eq continuous_sq continuous_const)
  · intro x hx
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    intro s
    have hs := single_le_sum (s := univ) (f := fun t => ‖x t‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ s)
    rw [← sq_eq,hx.2] at hs
    nlinarith

variable [LinearOrder ι]

lemma bound_of_unit {p q : ℕ} {B : ℝ}
    (h : ∀ x y : State ι, Degree p x → Degree q y → sq x = 1 → sq y = 1 →
       sq (wedge x y) ≤ B) : Bound ι p q B := by
  intro x y hx hy
  by_cases h0 : x = 0
  · rw [h0,show wedge (0:State ι) y = 0 by funext s; simp [wedge],
      (sq_zero_iff _).mpr rfl,mul_zero,zero_mul]
  by_cases h1 : y = 0
  · rw [h1,show wedge x (0:State ι) = 0 by funext s; simp [wedge],
      (sq_zero_iff _).mpr rfl,mul_zero]
  obtain ⟨u,hu,hu1,xu⟩ := normalized hx h0
  obtain ⟨v,hv,hv1,yv⟩ := normalized hy h1
  conv_lhs => rw [xu,yv,wedge_singleL,wedge_singleR,sq_scale,sq_scale,
    Real.sq_sqrt (sq_nn _),Real.sq_sqrt (sq_nn _)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (h u v hu hv hu1 hv1) (sq_nn y)) (sq_nn x)).trans_eq (by ring)

private lemma variation {a b : ℝ} (h : ∀ t : ℝ, 0 ≤ a*t^2 + 2*b*t) : b = 0 := by
  by_contra hb
  have ha : 0 ≤ a := by linarith [h 1,h (-1)]
  have hp : 0 < a+1 := by linarith
  have he := mul_nonneg (h (-b/(a+1))) (sq_nonneg (a+1))
  have hn := mul_pos (show 0 < a+2 by linarith) (sq_pos_of_ne_zero hb)
  field_simp at he
  linarith

lemma best_left {p q : ℕ} {x y : State ι} (hx : Degree p x) (hy : Degree q y)
    (hx1 : sq x = 1) (hy1 : sq y = 1) (hm : Bound ι p q (sq (wedge x y)))
    {u : State ι} (hu : Degree p u) :
    ip (wedge u y) (wedge x y) = sq (wedge x y) * ip u x := by
  symm
  apply sub_eq_zero.mp
  apply variation (a := sq (wedge x y) * sq u - sq (wedge u y))
  intro t
  have h := hm (t • u + x) y (fun s hs => by simp [hu s hs,hx s hs]) hy
  rw [wedge_line,sq_expand,sq_expand,hx1,hy1] at h
  linear_combination h

lemma best_right {p q : ℕ} {x y : State ι} (hx : Degree p x) (hy : Degree q y)
    (hx1 : sq x = 1) (hy1 : sq y = 1) (hm : Bound ι p q (sq (wedge x y)))
    {v : State ι} (hv : Degree q v) :
    ip (wedge x v) (wedge x y) = sq (wedge x y) * ip v y := by
  symm
  apply sub_eq_zero.mp
  apply variation (a := sq (wedge x y) * sq v - sq (wedge x v))
  intro t
  have h := hm x (t • v + y) hx (fun s hs => by simp [hv s hs,hy s hs])
  have e : wedge x (t • v + y) = t • wedge x v + wedge x y := by
    rw [← wedge_singleR]; funext s; simp [wedge,mul_add,sum_add_distrib]
  rw [e,sq_expand,sq_expand,hx1,hy1] at h
  linear_combination h

end
end B26.Fock

/-! ## The compact maximum -/
namespace B26.Fock
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [Fintype ι] in
lemma continuous_product :
    Continuous (fun v : State ι × State ι => wedge v.1 v.2) := by
  apply continuous_pi
  intro s
  change Continuous (fun v : State ι × State ι =>
    ∑ t ∈ s.powerset, sign t (s \ t) * v.1 t * v.2 (s \ t))
  apply continuous_finsetSum
  intro t _
  have hl : Continuous (fun v : State ι × State ι => v.1 t) :=
    (continuous_apply t).comp continuous_fst
  have hr : Continuous (fun v : State ι × State ι => v.2 (s \ t)) :=
    (continuous_apply (s \ t)).comp continuous_snd
  exact (continuous_const.mul hl).mul hr

lemma reduce_max {p q : ℕ} {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ x y : State ι, Degree p x → Degree q y → sq x = 1 → sq y = 1 →
       0 < sq (wedge x y) → Bound ι p q (sq (wedge x y)) → sq (wedge x y) ≤ B) :
    Bound ι p q B := by
  apply bound_of_unit
  intro a b ha hb' ha1 hb1
  have hc : Continuous (fun v : State ι × State ι => sq (wedge v.1 v.2)) :=
    continuous_sq.comp (continuous_product (ι := ι))
  obtain ⟨⟨x,y⟩,⟨⟨hx,hx1⟩,⟨hy,hy1⟩⟩,hm⟩ :=
    ((compact_forms (ι := ι) p).prod (compact_forms q)).exists_isMaxOn
      ⟨(a,b),⟨ha,ha1⟩,⟨hb',hb1⟩⟩ hc.continuousOn
  have best : ∀ u v : State ι, Degree p u → Degree q v → sq u = 1 → sq v = 1 →
      sq (wedge u v) ≤ sq (wedge x y) := fun u v hu hv hu1 hv1 =>
    isMaxOn_iff.mp hm (u,v) (show (u,v) ∈ (unitForms ι p) ×ˢ (unitForms ι q) from ⟨⟨hu,hu1⟩,⟨hv,hv1⟩⟩)
  refine (best a b ha hb' ha1 hb1).trans ?_
  rcases le_or_gt (sq (wedge x y)) 0 with he|he
  · exact he.trans hb
  exact h x y hx hy hx1 hy1 he (bound_of_unit best)

end
end B26.Fock

/-! The one-particle occupation of a maximizing product is the sum of
the input occupations. Each orbital can be occupied at most once. -/
namespace B26.Fock
noncomputable section
open Finset
open scoped ComplexConjugate
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

lemma occ_degree {p : ℕ} {x : State ι} (hx : Degree (p+1) x) (e : ι → ℂ) :
    Degree (p+1) (create e (annihilate e x)) := by
  have h : Degree p (annihilate e x) := by
    intro s hs
    rw [annihilate,Finset.sum_apply]
    exact sum_eq_zero fun i _ => by rw [Pi.smul_apply,ann_deg hx i s hs,smul_zero]
  intro s hs
  rw [create,Finset.sum_apply]
  exact sum_eq_zero fun i _ => by rw [Pi.smul_apply,cre_deg h i s hs,smul_zero]

lemma occupied_product {p : ℕ} {x : State ι} (hx : Degree p x) (y : State ι)
    (e : ι → ℂ) :
    create e (annihilate e (wedge x y)) =
      wedge (create e (annihilate e x)) y + wedge x (create e (annihilate e y)) := by
  rw [annihilate_wedge hx]
  simp only [create,cre_add,cre_scale,smul_add,sum_add_distrib,wedge_lsum,
    wedge_rsum,wedge_cl,wedge_cr,cre_wedge_l,cre_wedge_r hx]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← Complex.coe_smul]
  push_cast
  rfl

lemma occ_le (e : ι → ℂ) (z : State ι) :
    sq (annihilate e z) ≤ (∑ i, ‖e i‖^2) * sq z := by
  have h := congrArg (fun t => ip t z) (car_c e z)
  rw [ip_add,ip_smul,adj_c,ip_comm (annihilate e (create e z)), ← adj_c] at h
  have h' := sq_nn (create e z)
  unfold sq at h' ⊢
  linarith

/-- No assumptions on the occupations, symmetry of the two degrees or
pairing of the orbitals are needed. -/
theorem best_occupation {p q : ℕ} {x y : State ι}
    (hx : Degree (p+1) x) (hy : Degree (q+1) y) (hx1 : sq x = 1) (hy1 : sq y = 1)
    (hpos : 0 < sq (wedge x y)) (hm : Bound ι (p+1) (q+1) (sq (wedge x y)))
    (e : ι → ℂ) :
    sq (annihilate e x) + sq (annihilate e y) ≤ ∑ i, ‖e i‖^2 := by
  have h := occ_le e (wedge x y)
  change ip (annihilate e (wedge x y)) (annihilate e (wedge x y)) ≤ _ at h
  rw [← adj_c,occupied_product hx,ip_add,best_left hx hy hx1 hy1 hm (occ_degree hx e),
    best_right hx hy hx1 hy1 hm (occ_degree hy e),adj_c,adj_c] at h
  apply le_of_mul_le_mul_left _ hpos
  rw [mul_add,mul_comm _ (∑ i, ‖e i‖^2)]
  exact h

end
end B26.Fock
