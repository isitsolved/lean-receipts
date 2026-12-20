import B26.ThreeForm
import B26.Three

/-!
Three one-slot measurements, evaluated on different slots of a common
tensor. The two amplitudes indexed by each joint outcome are those of
the unnormalized conditional qubit. Scale them to a total mass of six.
-/
namespace B26.Three
noncomputable section
open Finset
open scoped ComplexConjugate

def mass (a b : ℂ) : ℝ := ‖a‖^2 + ‖b‖^2
def spinZ (a b : ℂ) : ℝ := ‖a‖^2 - ‖b‖^2
def spinX (a b : ℂ) : ℝ := 2*(conj a*b).re
def spinY (a b : ℂ) : ℝ := 2*(conj a*b).im

theorem bloch (a b : ℂ) :
    spinZ a b ^ 2 + spinX a b ^ 2 + spinY a b ^ 2 = mass a b ^ 2 := by
  simp only [spinZ,spinX,spinY,mass,Complex.sq_norm,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

private lemma pointwise (a b : ℂ) :
    spinZ a b ^ 2 / mass a b + spinX a b ^ 2 / mass a b +
      spinY a b ^ 2 / mass a b = mass a b := by
  rw [← add_div,← add_div,bloch,pow_two]
  by_cases h : mass a b = 0
  · simp [h]
  exact mul_div_cancel_right₀ _ h

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]

def marginal (f : Ω → ι) (x : Ω → ℝ) (i : ι) :=
  ∑ o ∈ univ.filter (fun o => f o = i), x o

lemma marginal_bound (f : Ω → ι) (m x : Ω → ℝ)
    (hn : ∀ o, 0 ≤ m o) (hz : ∀ o, m o = 0 → x o = 0)
    (hm : ∀ i, marginal f m i ≤ 1) :
    one (marginal f x) ≤ ∑ o, x o ^ 2 / m o := by
  unfold one
  rw [← sum_fiberwise univ f]
  refine sum_le_sum fun i _ => ?_
  have aux (o : Ω) : x o ^ 2 ≤ m o * (x o ^ 2 / m o) := by
    by_cases h : m o = 0
    · simp [h,hz o h]
    rw [mul_div_cancel₀ _ h]
  have hs := sum_sq_le_sum_mul_sum_of_sq_le_mul
    (univ.filter (fun o => f o = i)) (fun o _ => hn o)
    (fun o _ => div_nonneg (sq_nonneg (x o)) (hn o)) (fun o _ => aux o)
  exact hs.trans (mul_le_of_le_one_left
    (sum_nonneg fun o _ => div_nonneg (sq_nonneg _) (hn o)) (hm i))

/-- Joint-outcome bound without any restrictions on the number of
outcomes or the three marginal maps. -/
theorem joint_score (a b : Ω → ℂ) (z x y : Ω → ι)
    (ht : ∑ o, mass (a o) (b o) = 6)
    (hz : ∀ i, marginal z (fun o => mass (a o) (b o)) i ≤ 1)
    (hx : ∀ i, marginal x (fun o => mass (a o) (b o)) i ≤ 1)
    (hy : ∀ i, marginal y (fun o => mass (a o) (b o)) i ≤ 1) :
    one (marginal z (fun o => spinZ (a o) (b o))) +
    one (marginal x (fun o => spinX (a o) (b o))) +
    one (marginal y (fun o => spinY (a o) (b o))) ≤ 6 := by
  have hn (o : Ω) : 0 ≤ mass (a o) (b o) := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have zero (o : Ω) (h : mass (a o) (b o) = 0) : a o = 0 ∧ b o = 0 := by
    unfold mass at h
    constructor <;> apply norm_eq_zero.mp <;> nlinarith [sq_nonneg ‖a o‖,sq_nonneg ‖b o‖]
  have h1 := marginal_bound z _ (fun o => spinZ (a o) (b o)) hn
    (fun o h => by simp [spinZ,(zero o h).1,(zero o h).2]) hz
  have h2 := marginal_bound x _ (fun o => spinX (a o) (b o)) hn
    (fun o h => by simp [spinX,(zero o h).1]) hx
  have h3 := marginal_bound y _ (fun o => spinY (a o) (b o)) hn
    (fun o h => by simp [spinY,(zero o h).1]) hy
  refine (add_le_add (add_le_add h1 h2) h3).trans_eq ?_
  rw [← sum_add_distrib,← sum_add_distrib]
  simp only [pointwise,ht]

/-- Input data for one Pauli axis. E is the squared Hilbert–Schmidt
difference of the pair matrices. The diagonal is recorded in w. -/
def Axis (F : ℝ) (x : ι → ℝ) : Prop :=
  ∑ i, x i = 0 ∧ ∃ (w : ι → ι → ℝ) (E : ℝ),
    (∀ i j, w i j = w j i) ∧ (∀ i, w i i = 0) ∧ (∀ i, ∑ j, w i j = 2*x i) ∧
    two w ≤ 2*E ∧ F ≤ 1 + (one x-E)/2

omit [DecidableEq ι] in
lemma Axis.bound {F : ℝ} {x : ι → ℝ} (h : Axis F x) (hd : 6 ≤ Fintype.card ι)
    (hs : one x ≤ 2) : F ≤ 2 - 4/((Fintype.card ι : ℝ)-2) := by
  obtain ⟨ht,w,E,h1,h2,h3,h4,h5⟩ := h
  exact h5.trans (gap_bound x w hd ht h1 h2 h3 E h4 hs)

theorem joint_gap (F : ℝ) (hd : 6 ≤ Fintype.card ι)
    (a b : Ω → ℂ) (z x y : Ω → ι)
    (ht : ∑ o, mass (a o) (b o) = 6)
    (hz : ∀ i, marginal z (fun o => mass (a o) (b o)) i ≤ 1)
    (hx : ∀ i, marginal x (fun o => mass (a o) (b o)) i ≤ 1)
    (hy : ∀ i, marginal y (fun o => mass (a o) (b o)) i ≤ 1)
    (az : Axis F (marginal z (fun o => spinZ (a o) (b o))))
    (ax : Axis F (marginal x (fun o => spinX (a o) (b o))))
    (ay : Axis F (marginal y (fun o => spinY (a o) (b o)))) :
    F ≤ 2 - 4/((Fintype.card ι : ℝ)-2) := by
  have hs := joint_score a b z x y ht hz hx hy
  by_cases hz' : one (marginal z (fun o => spinZ (a o) (b o))) ≤ 2
  · exact az.bound hd hz'
  by_cases hx' : one (marginal x (fun o => spinX (a o) (b o))) ≤ 2
  · exact ax.bound hd hx'
  exact ay.bound hd (by linarith)

end
end B26.Three

/-! The diagonal and pair-occupation hypotheses of the three-axis bound. -/
namespace B26.Fock.Frame
open Finset
open scoped ComplexConjugate
noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι] (U : Frame ι)

def diagonal (x y : State ι) (i : ι) := sq (U.cut i x) - sq (U.cut i y)
def contrast (x y : State ι) (i j : ι) := sq (U.pair x i j) - sq (U.pair y i j)

def natural (x y : State ι) := ∀ i j, i ≠ j → U.gram x i j = U.gram y i j

def cost (x y : State ι) (i j k l : ι) :=
  ‖U.gram2 x i j k l - U.gram2 y i j k l‖ ^ 2
def energy (x y : State ι) := ∑ i, ∑ j, ∑ k, ∑ l, U.cost x y i j k l

lemma pair_zero (x : State ι) (i : ι) : U.pair x i i = 0 := by
  have h := U.anti U i i x
  rw [neg_one_smul] at h
  funext s
  have e := congrFun h s
  rw [Pi.neg_apply] at e
  exact (mul_eq_zero.mp (show (2 : ℂ)*U.pair x i i s = 0 by
    rw [two_mul,← eq_neg_iff_add_eq_zero]; exact e)).resolve_left (by norm_num)

lemma contrast_symm (x y : State ι) (i j : ι) : U.contrast x y i j = U.contrast x y j i := by
  unfold contrast pair
  rw [U.anti U j i x,U.anti U j i y]
  simp [sq_eq]

lemma cost_diag (x y : State ι) (i j : ι) :
    U.cost x y i j i j = (U.contrast x y i j)^2 := by
  simp only [cost,contrast,gram2,innerC_self,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,sq_abs]

lemma cost_flip (x y : State ι) (i j : ι) :
    U.cost x y i j j i = (U.contrast x y i j)^2 := by
  rw [← U.cost_diag]
  have h (z : State ι) : U.gram2 z i j j i = -U.gram2 z i j i j := by
    unfold gram2 pair
    rw [U.anti U i j z,innerC_smul']; ring
  rw [cost,cost,h,h,neg_sub_neg,norm_sub_rev]

lemma two_le (x y : State ι) :
    Three.two (U.contrast x y) ≤ 2 * (U.energy x y / 4) := by
  suffices h : 2 * Three.two (U.contrast x y) ≤ U.energy x y by linarith
  simp only [Three.two,energy,mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have hn (k l : ι) : 0 ≤ U.cost x y i j k l := sq_nonneg _
  by_cases h : i = j
  · subst j
    simp only [contrast,U.pair_zero,sub_self,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,mul_zero]
    exact sum_nonneg fun k _ => sum_nonneg fun l _ => hn k l
  have h1 := single_le_sum (s := univ) (f := fun l => U.cost x y i j i l)
    (fun l _ => hn i l) (mem_univ j)
  have h2 := single_le_sum (s := univ) (f := fun l => U.cost x y i j j l)
    (fun l _ => hn j l) (mem_univ i)
  rw [U.cost_diag] at h1
  rw [U.cost_flip] at h2
  have h3 := sum_le_sum_of_subset_of_nonneg (f := fun k => ∑ l, U.cost x y i j k l)
    (subset_univ ({i,j} : Finset ι)) (fun k _ _ => sum_nonneg fun l _ => hn k l)
  rw [sum_pair h] at h3
  rw [two_mul]
  exact (add_le_add h1 h2).trans h3

lemma overlap_diag {x y : State ι} (h : U.natural x y) :
    (Three.one (U.diagonal x y) : ℂ) =
     U.overlap x x + U.overlap y y - U.overlap x y - U.overlap y x := by
  unfold Three.one overlap
  rw [Complex.ofReal_sum,← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib,sum_eq_single i]
  · simp only [diagonal,gram,innerC_self,Complex.ofReal_pow,Complex.ofReal_sub]
    ring
  · intro j _ hj; rw [h i j (Ne.symm hj)]; ring
  · simp

lemma overlap_energy (x y : State ι) :
    (U.energy x y : ℂ) = U.overlap2 x x + U.overlap2 y y - U.overlap2 x y - U.overlap2 y x := by
  simp only [energy,overlap2,Complex.ofReal_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [cost,Complex.ofReal_pow,← Complex.conj_mul',map_sub]
  simp only [gram2,innerC_flip]; ring

lemma gap {x y : State ι} (hx : Degree 3 x) (hy : Degree 3 y)
    (hx1 : sq x = 1) (hy1 : sq y = 1) (h : U.natural x y) :
    sq (wedge x y) ≤ 1 + (Three.one (U.diagonal x y) - U.energy x y / 4)/2 := by
  have hxx := U.alternating hx hx
  have hyy := U.alternating hy hy
  have hxy := U.alternating hx hy
  have hyx := U.alternating hy hx
  rw [wedge_swap_three hx hy,sq_scale] at hyx
  rw [wedge_vanish hx,(sq_zero_iff _).mpr rfl,innerC_self] at hxx
  rw [wedge_vanish hy,(sq_zero_iff _).mpr rfl,innerC_self] at hyy
  norm_num [hx1,hy1] at hxx hyy hxy hyx
  have e : (sq (wedge x y) : ℂ) + (‖innerC x y‖:ℂ)^2 =
      1 + ((Three.one (U.diagonal x y):ℂ) - (U.energy x y:ℂ) / 4)/2 := by
    rw [← Complex.conj_mul',innerC_flip,U.overlap_diag h,U.overlap_energy]
    linear_combination (hxy + hyx - hxx - hyy) / 2
  have er : sq (wedge x y) + ‖innerC x y‖^2 =
      1 + (Three.one (U.diagonal x y) - U.energy x y / 4)/2 := by exact_mod_cast e
  linarith [sq_nonneg ‖innerC x y‖]

theorem axis {x y : State ι} (hx : Degree 3 x) (hy : Degree 3 y)
    (hx1 : sq x = 1) (hy1 : sq y = 1) (h : U.natural x y) :
    Three.Axis (sq (wedge x y)) (U.diagonal x y) := by
  refine ⟨?_,U.contrast x y,U.energy x y / 4,U.contrast_symm x y,?_,?_,
    U.two_le x y,U.gap hx hy hx1 hy1 h⟩
  · simp [diagonal,sum_sub_distrib,U.trace_sq hx,U.trace_sq hy,hx1,hy1]
  · intro i; simp [contrast,U.pair_zero]
  · intro i
    simp only [contrast,pair,sum_sub_distrib,U.trace_sq (U.deg hx i),U.trace_sq (U.deg hy i),
      Nat.cast_ofNat,diagonal,mul_sub]

end
end B26.Fock.Frame

/-! Construct the joint amplitudes with three independent orbital bases.
The ordered annihilators provide the signed tensor without choosing a
basis in any exterior power. -/
namespace B26.Fock.Frame
open Finset Three
open scoped ComplexConjugate
noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

abbrev Outcome (ι : Type*) := ι × ι × ι
def slotZ (v : Outcome ι) := v.1
def slotX (v : Outcome ι) := v.2.1
def slotY (v : Outcome ι) := v.2.2

variable (U V W : Frame ι)

def amp (x : State ι) (v : Outcome ι) : ℂ :=
  (Real.sqrt 2)⁻¹ • W.cut v.2.2 (V.cut v.2.1 (U.cut v.1 x)) ∅

omit [LinearOrder ι] in
lemma sq_empty {x : State ι} (hx : Degree 0 x) : sq x = ‖x ∅‖^2 := by
  rw [sq_eq,sum_eq_single_of_mem ∅ (mem_univ _)]
  intro t _ ht; simp [hx t (mt card_eq_zero.mp ht)]

lemma amp_sq {x : State ι} (hx : Degree 3 x) (i j k : ι) :
    ‖U.amp V W x (i,j,k)‖^2 =
      (2:ℝ)⁻¹ * sq (W.cut k (V.cut j (U.cut i x))) := by
  rw [sq_empty (W.deg (V.deg (U.deg hx i) j) k)]
  simp only [amp,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

lemma margZ {x : State ι} (hx : Degree 3 x) (i : ι) :
    marginal slotZ (fun v => ‖U.amp V W x v‖^2) i = sq (U.cut i x) := by
  rw [marginal,sum_filter,Fintype.sum_prod_type]
  change (∑ s : ι, ∑ v : ι × ι, if s = i then ‖U.amp V W x (s,v)‖^2 else 0) = _
  rw [sum_comm]
  simp only [sum_ite_eq',mem_univ,if_true]
  rw [Fintype.sum_prod_type]
  simp only [U.amp_sq V W hx,← mul_sum,fun j => W.trace_sq (V.deg (U.deg hx i) j),
    V.trace_sq (U.deg hx i),Nat.cast_one,Nat.cast_ofNat]
  ring

lemma margX {x : State ι} (hx : Degree 3 x) (j : ι) :
    marginal slotX (fun v => ‖U.amp V W x v‖^2) j = sq (V.cut j x) := by
  rw [marginal,sum_filter,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  change (∑ s : ι, ∑ t : ι, ∑ r : ι, if t = j then ‖U.amp V W x (s,t,r)‖^2 else 0) = _
  conv_lhs => arg 2; ext s; rw [sum_comm]
  simp only [sum_ite_eq',mem_univ,if_true]
  have e (i : ι) : sq (V.cut j (U.cut i x)) = sq (U.cut i (V.cut j x)) := by
    rw [V.anti U j i]
    simp [sq_eq]
  simp only [U.amp_sq V W hx,← mul_sum,fun i => W.trace_sq (V.deg (U.deg hx i) j),
    e,U.trace_sq (V.deg hx j),Nat.cast_one,Nat.cast_ofNat]
  ring

lemma margY {x : State ι} (hx : Degree 3 x) (k : ι) :
    marginal slotY (fun v => ‖U.amp V W x v‖^2) k = sq (W.cut k x) := by
  rw [marginal,sum_filter,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  change (∑ s : ι, ∑ t : ι, ∑ r : ι, if r = k then ‖U.amp V W x (s,t,r)‖^2 else 0) = _
  simp only [sum_ite_eq',mem_univ,if_true]
  have e (i j : ι) : W.cut k (V.cut j (U.cut i x)) = V.cut j (U.cut i (W.cut k x)) := by
    rw [W.anti V k j,W.anti U k i,V.scale,smul_smul]
    simp
  simp only [U.amp_sq V W hx,e,← mul_sum,fun i => V.trace_sq (U.deg (W.deg hx k) i),
    U.trace_sq (W.deg hx k),Nat.cast_one,Nat.cast_ofNat]
  ring

lemma amp_total {x : State ι} (hx : Degree 3 x) :
    ∑ v, ‖U.amp V W x v‖^2 = 3 * sq x := by
  rw [← sum_fiberwise univ slotZ]
  change ∑ i, marginal slotZ (fun v => ‖U.amp V W x v‖^2) i = _
  simp only [U.margZ V W hx,U.trace_sq hx,Nat.cast_ofNat]

lemma amp_rotate (x y : State ι) (v : Outcome ι) (t : ℂ) :
    U.amp V W (rotate t x y) v = (Real.sqrt 2)⁻¹ •
      (U.amp V W x v + t * U.amp V W y v) := by
  unfold rotate
  rw [← Complex.coe_smul]
  simp only [amp,scale,plus,Pi.smul_apply,Pi.add_apply,smul_eq_mul,Complex.real_smul]
  ring

lemma spin_rotate (x y : State ι) (v : Outcome ι) (t : ℂ) :
    ‖U.amp V W (rotate t x y) v‖^2 - ‖U.amp V W (rotate (-t) x y) v‖^2 =
      2 * (t * (conj (U.amp V W x v) * U.amp V W y v)).re := by
  rw [U.amp_rotate,U.amp_rotate]
  generalize U.amp V W x v = a
  generalize U.amp V W y v = b
  simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Complex.sq_norm,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
    Complex.conj_re,Complex.conj_im]
  ring

end
end B26.Fock.Frame

/-! The three measured slots all obey the same occupation constraint.
The chosen qubit bases give the three Bloch components. -/
namespace B26.Fock.Frame
open Finset Three
open scoped ComplexConjugate
noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

variable (U V W : Frame ι)
lemma occupied {u v : State ι}
    (h : ∀ e, sq (annihilate e u) + sq (annihilate e v) ≤ ∑ i, ‖e i‖^2)
    (R : Frame ι) (f : Outcome ι → ι)
    (hu : ∀ i, marginal f (fun o => ‖U.amp V W u o‖^2) i = sq (R.cut i u))
    (hv : ∀ i, marginal f (fun o => ‖U.amp V W v o‖^2) i = sq (R.cut i v)) :
    ∀ i, marginal f (fun o => Three.mass (U.amp V W u o) (U.amp V W v o)) i ≤ 1 := by
  intro i
  have e := h (R.vec i)
  rw [R.unit] at e
  unfold marginal Three.mass
  rw [sum_add_distrib]
  unfold marginal at hu hv
  rw [hu,hv]
  exact e

lemma rotated_axis {x y : State ι} (hx : Degree 3 x) (hy : Degree 3 y)
    (hx1 : sq x = 1) (hy1 : sq y = 1) (hxy : innerC x y = 0)
    {t : ℂ} (ht : ‖t‖ = 1) (R : Frame ι)
    (hr : R.natural (rotate t x y) (rotate (-t) x y))
    (f : Outcome ι → ι)
    (hf : ∀ z : State ι, Degree 3 z → ∀ i,
      marginal f (fun o => ‖U.amp V W z o‖^2) i = sq (R.cut i z)) :
    Axis (sq (wedge x y)) (marginal f (fun o =>
      2 * (t * (conj (U.amp V W x o) * U.amp V W y o)).re)) := by
  have hu := rotate_deg hx hy t
  have hv := rotate_deg hx hy (-t)
  have hs (c : ℂ) (hc : ‖c‖ = 1) : sq (rotate c x y) = 1 := by
    rw [rotate_sq x y hc,hxy,hx1,hy1]; norm_num
  have h := R.axis hu hv (hs t ht) (hs (-t) (by simpa using ht)) hr
  rw [rotate_product hx hy ht] at h
  suffices he : marginal f (fun o => 2 * (t * (conj (U.amp V W x o) * U.amp V W y o)).re) =
      R.diagonal (rotate t x y) (rotate (-t) x y) by rw [he]; exact h
  funext i
  simp only [← U.spin_rotate V W x y _ t,diagonal,← hf _ hu,← hf _ hv,marginal,sum_sub_distrib]

theorem measure {x y : State ι} (hd : 6 ≤ Fintype.card ι)
    (hx : Degree 3 x) (hy : Degree 3 y) (hx1 : sq x = 1) (hy1 : sq y = 1)
    (hp : 0 < sq (wedge x y)) (hm : Bound ι 3 3 (sq (wedge x y)))
    (hz : U.natural x y)
    (hr : V.natural (rotate 1 x y) (rotate (-1) x y))
    (hi : W.natural (rotate (-Complex.I) x y) (rotate (-(-Complex.I)) x y)) :
    sq (wedge x y) ≤ 2 - 4/((Fintype.card ι : ℝ)-2) := by
  have h := best_occupation hx hy hx1 hy1 hp hm
  have ho := best_perp hx hy hx1 hy1 hp hm
  refine joint_gap _ hd (U.amp V W x) (U.amp V W y) slotZ slotX slotY ?_
    (U.occupied V W h U slotZ (U.margZ V W hx) (U.margZ V W hy))
    (U.occupied V W h V slotX (U.margX V W hx) (U.margX V W hy))
    (U.occupied V W h W slotY (U.margY V W hx) (U.margY V W hy)) ?_ ?_ ?_
  · simp only [Three.mass,sum_add_distrib,U.amp_total V W hx,U.amp_total V W hy,hx1,hy1]
    norm_num
  · have e : marginal slotZ (fun o => spinZ (U.amp V W x o) (U.amp V W y o)) =
        U.diagonal x y := by
      funext i
      rw [diagonal,← U.margZ V W hx,← U.margZ V W hy]
      simp only [marginal,spinZ,sum_sub_distrib]
    rw [e]; exact U.axis hx hy hx1 hy1 hz
  · simpa only [one_mul,spinX] using
      U.rotated_axis V W hx hy hx1 hy1 ho (t := 1) norm_one V hr slotX
        (fun _ h => U.margX V W h)
  · simpa [spinY,Complex.mul_re] using
      U.rotated_axis V W hx hy hx1 hy1 ho (t := -Complex.I) (by simp) W hi slotY
        (fun _ h => U.margY V W h)

end
end B26.Fock.Frame

/-! Link the matrix spectral theorem to the three-slot bound. -/
namespace B26.Fock
open Finset
open scoped ComplexConjugate
noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def Spectral (ι : Type*) [Fintype ι] [LinearOrder ι] :=
  ∀ A : ι → ι → ℂ, (∀ i j, conj (A j i) = A i j) →
    ∃ e : ι → ι → ℂ, (∀ i, ∑ j, ‖e i j‖^2 = 1) ∧
      (∀ j k, ∑ i, e i j * conj (e i k) = if j = k then 1 else 0) ∧
      ∀ i j, i ≠ j → ∑ a, ∑ b, e i a * (conj (e j b) * A a b) = 0

lemma natural_basis (spec : Spectral ι) (x y : State ι) : ∃ U : Frame ι, U.natural x y := by
  let A := fun i j => innerC (ann i x) (ann j x) - innerC (ann i y) (ann j y)
  have h (i j : ι) : conj (A j i) = A i j := by simp only [A,map_sub,innerC_flip]
  obtain ⟨e,hu,hc,hd⟩ := spec A h
  refine ⟨⟨e,hu,hc⟩,?_⟩
  intro i j hij
  apply sub_eq_zero.mp
  change innerC (annihilate (e i) x) (annihilate (e j) x) -
    innerC (annihilate (e i) y) (annihilate (e j) y) = 0
  rw [← hd i j hij]
  simp only [A,annihilate,innerC_sum,innerC_sum',innerC_smul,innerC_smul',
    starRingEnd_self_apply,mul_sub,← sum_sub_distrib]
  simp only [mul_sum,← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

lemma three_upper_of_spectral (spec : Spectral ι) (hd : 6 ≤ Fintype.card ι) :
    Bound ι 3 3 (2-4/((Fintype.card ι:ℝ)-2)) := by
  have h : 6 ≤ (Fintype.card ι:ℝ) := by exact_mod_cast hd
  have hb : (0:ℝ) ≤ 2-4/((Fintype.card ι:ℝ)-2) := by
    rw [sub_nonneg,div_le_iff₀ (by linarith : (0:ℝ) < Fintype.card ι - 2)]
    linarith
  apply reduce_max hb
  intro x y hx hy hx1 hy1 hp hm
  obtain ⟨U,hz⟩ := natural_basis spec x y
  obtain ⟨V,hr⟩ := natural_basis spec (rotate 1 x y) (rotate (-1) x y)
  obtain ⟨W,hi⟩ := natural_basis spec (rotate (-Complex.I) x y) (rotate (-(-Complex.I)) x y)
  exact U.measure V W hd hx hy hx1 hy1 hp hm hz hr hi

omit [LinearOrder ι] in
lemma six_constant {m : ℕ} (hm : Fintype.card ι = 2*m) (hn : 3 ≤ m) :
    catalogue m 3 3 = 2-4/((Fintype.card ι:ℝ)-2) := by
  have h1 : (1:ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have h2 : (2:ℝ)*m-2 ≠ 0 := by linarith
  have h3 : (m:ℝ)-1 ≠ 0 := by linarith
  rw [hm]
  change ((Nat.choose 2 1 : ℝ) * (Nat.choose (m-3+1) 1 : ℝ)) /
    (Nat.choose (m-1) 1 : ℝ) = 2-4/(((2*m:ℕ):ℝ)-2)
  simp only [Nat.choose_one_right,Nat.cast_sub hn,Nat.cast_sub (show 1 ≤ m by omega),
    Nat.cast_ofNat,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

end
end B26.Fock
