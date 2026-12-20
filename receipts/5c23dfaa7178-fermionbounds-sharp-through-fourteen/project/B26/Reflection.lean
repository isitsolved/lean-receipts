import B26.ThreeForm

/-! A Householder reflection on one-particle space lifts to an isometry
of the exterior algebra. We need only reflections on coordinate planes. -/
namespace B26.Fock
open Finset
open scoped ComplexConjugate
noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def mirror (e : ι → ℂ) (x : State ι) :=
  (-2 / ∑ i, ‖e i‖^2 : ℝ) • create e (annihilate e x) + x

lemma mirror_deg {p : ℕ} {x : State ι} (hx : Degree (p+1) x) (e : ι → ℂ) :
    Degree (p+1) (mirror e x) := by
  intro s hs
  simp [mirror,occ_degree hx e s hs,hx s hs]

lemma create_twice (e : ι → ℂ) (x : State ι) : create e (create e x) = 0 := by
  have aux (i : ι) : cre i (create e x) = ∑ j, e j • cre i (cre j x) := by
    funext s; by_cases hi : i ∈ s <;> simp [create,cre,hi,Finset.sum_apply,mul_sum,mul_left_comm]
  have h : create e (create e x) + create e (create e x) = 0 := by
    conv_lhs => lhs; rw [create]; simp only [aux,smul_sum]
    conv_lhs => rhs; rw [create]; simp only [aux,smul_sum]; rw [sum_comm]
    rw [← sum_add_distrib]
    refine sum_eq_zero fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_eq_zero fun j _ => ?_
    rw [smul_comm (e j) (e i),← smul_add,← smul_add,cre_index,smul_zero,smul_zero]
  funext s; exact add_self_eq_zero.mp (congrFun h s)

lemma mirror_sq (e : ι → ℂ) (x : State ι) : sq (mirror e x) = sq x := by
  have a : annihilate e (annihilate e x) = 0 := by
    have h := ann_anti_c e e x
    rw [neg_one_smul,← add_eq_zero_iff_eq_neg] at h
    funext s; exact add_self_eq_zero.mp (congrFun h s)
  have h := car_c e (annihilate e x)
  rw [a,show create e (0:State ι) = 0 by simp [create,show ∀ i : ι,
    cre i (0:State ι) = 0 by intro i; funext s; simp [cre]],add_zero] at h
  have b : sq (create e (annihilate e x)) = (∑ i, ‖e i‖^2) * sq (annihilate e x) := by
    rw [sq,adj_c,h,ip_comm,ip_smul]; rfl
  rw [mirror,sq_expand,b,adj_c,← show sq (annihilate e x) =
    ip (annihilate e x) (annihilate e x) from rfl]
  by_cases hn : ∑ i, ‖e i‖^2 = 0
  · simp [hn]
  field_simp
  ring

lemma mirror_wedge {p : ℕ} {x : State ι} (hx : Degree (p+1) x)
    (e : ι → ℂ) (y : State ι) :
    wedge (mirror e x) (mirror e y) = mirror e (wedge x y) := by
  have hz : wedge (create e (annihilate e x)) (create e (annihilate e y)) = 0 := by
    have hl (v w : State ι) : wedge (create e v) w = create e (wedge v w) := by
      simp only [create,wedge_lsum,wedge_cl,cre_wedge_l]
    have hd : Degree p (annihilate e x) := by
      intro s hs
      simp only [annihilate,Finset.sum_apply]
      exact sum_eq_zero fun i _ => by simp only [Pi.smul_apply,ann_deg hx i s hs,smul_zero]
    have hr (w : State ι) : wedge (annihilate e x) (create e w) =
        ((-1:ℝ)^p) • create e (wedge (annihilate e x) w) := by
      simp only [create,wedge_rsum,wedge_cr,cre_wedge_r hd,smul_sum]
      exact sum_congr rfl fun i _ => smul_comm _ _ _
    rw [hl,hr,← Complex.coe_smul]
    have aux (a : ℂ) (w : State ι) : create e (a • w) = a • create e w := by
      simp only [create,cre_scale,smul_sum]
      exact sum_congr rfl fun i _ => smul_comm _ _ _
    rw [aux,create_twice,smul_zero]
  simp only [mirror,wedge_al,wedge_ar,wedge_singleL,wedge_singleR,hz,smul_zero,
    zero_add,occupied_product hx,smul_add,add_assoc]
  rw [add_left_comm]

lemma ann_mirror {i : ι} {e : ι → ℂ} (hi : e i = 0) (x : State ι) :
    ann i (mirror e x) = mirror e (ann i x) := by
  have h (z : State ι) : ann i (create e z) = -create e (ann i z) := by
    simp only [create,ann_finsum,ann_scale,← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : i = j
    · subst j; simp [hi]
    have a := car_index i j z
    rw [if_neg hj] at a
    rw [eq_neg_of_add_eq_zero_left a,smul_neg]
  have b : ann i (annihilate e x) = -annihilate e (ann i x) := by
    simp only [annihilate,ann_finsum,ann_scale,← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [eq_neg_of_add_eq_zero_left (ann_anti i j x),smul_neg]
  have c (v : State ι) : create e (-v) = -create e v := by
    rw [← neg_one_smul ℂ v]
    simp only [create,cre_scale]
    simp only [neg_one_smul,smul_neg,sum_neg_distrib]
  rw [mirror,ann_add,← Complex.coe_smul,ann_scale,h,b,c,neg_neg,Complex.coe_smul]
  rfl

lemma mirror_one (e : ι → ℂ) (v : State ι) (j : ι) :
    mirror e v {j} = ((-2 / ∑ i, ‖e i‖^2 : ℝ):ℂ) * (e j * ∑ i, conj (e i) * v {i}) +
      v {j} := by
  rw [mirror,Pi.add_apply,Pi.smul_apply,Complex.real_smul,create,Finset.sum_apply,
    sum_eq_single_of_mem (f := fun i => (e i • cre i (annihilate e v)) {j}) j (mem_univ _)]
  · simp [cre,phase,filter_singleton,annihilate,Finset.sum_apply,ann]
  · intro i _ hi; simp [cre,hi]

def planeVec (j k : ι) (t : ℂ) (l : ι) : ℂ :=
  (if l = j then 1 else 0) + (if l = k then t else 0)

lemma mirror_entry {j k : ι} (hjk : j ≠ k) (t : ℂ) (v : State ι) :
    mirror (planeVec j k t) v {j} =
      ((-2 / (1 + ‖t‖^2) : ℝ):ℂ) * (v {j} + conj t * v {k}) + v {j} := by
  have le : ∑ i, ‖planeVec j k t i‖^2 = 1 + ‖t‖^2 := by
    rw [← sum_subset (subset_univ ({j,k}:Finset ι)) (by
      intro i _ hi; simp at hi; simp [planeVec,hi])]
    simp [planeVec,hjk,Ne.symm hjk]
  rw [mirror_one,le]
  simp [planeVec,hjk,add_mul,sum_add_distrib,ite_mul,apply_ite (fun z : ℂ => conj z)]

lemma mirror_fix {j k : ι} (t : ℂ) {v : State ι} (hv : Degree 1 v)
    (hj : v {j} = 0) (hk : v {k} = 0) : mirror (planeVec j k t) v = v := by
  have h (i : ι) (hi : v {i} = 0) : ann i v = 0 := by
    funext s
    by_cases hs : s = ∅
    · subst s; simp [ann,hi]
    · exact ann_deg (p:=0) hv i s (mt card_eq_zero.mp hs)
  have a : annihilate (planeVec j k t) v = 0 := by
    refine sum_eq_zero fun i _ => ?_
    by_cases h1 : i = j
    · subst i; rw [h _ hj,smul_zero]
    by_cases h2 : i = k
    · subst i; rw [h _ hk,smul_zero]
    simp [planeVec,h1,h2]
  rw [mirror,a]
  simp [create,show ∀ i : ι, cre i (0:State ι) = 0 by intro i; funext s; simp [cre]]

/-- If the first coefficient cannot be enlarged by any plane reflection,
then the other coefficient vanishes. -/
lemma max_plane {a b : ℂ}
    (h : ∀ t : ℂ, ‖((-2 / (1 + ‖t‖^2) : ℝ):ℂ) * (a + conj t * b) + a‖ ≤ ‖a‖) :
    b = 0 := by
  by_cases ha : a = 0
  · have e := h 1
    simpa [ha,show (-2:ℂ) / (1+1) = -1 by norm_num] using e
  by_contra hb
  let t := b / (2*a)
  have ht : 0 < ‖t‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (by unfold t; exact div_ne_zero hb (mul_ne_zero (by norm_num) ha)))
  have he : conj t * b = ((2*‖t‖^2:ℝ):ℂ)*a := by
    calc
      _ = conj t * (t*(2*a)) := by rw [show t*(2*a) = b by unfold t; field_simp]
      _ = _ := by rw [← mul_assoc,Complex.conj_mul']; push_cast; ring
  have h' := h t
  rw [he,← one_add_mul,← mul_assoc,← add_one_mul,← Complex.ofReal_one,← Complex.ofReal_add,
    ← Complex.ofReal_mul,← Complex.ofReal_add,norm_mul,Complex.norm_real,Real.norm_eq_abs] at h'
  have hh := (mul_le_mul_iff_left₀ (norm_pos_iff.mpr ha)).mp (h'.trans_eq (one_mul _).symm)
  have hm := (abs_le.mp hh).1
  have hp : 0 < 1 + ‖t‖^2 := by positivity
  rw [div_mul_eq_mul_div] at hm
  have hn := (le_div_iff₀ hp).mp (sub_le_iff_le_add.mpr hm)
  linarith

end
end B26.Fock
