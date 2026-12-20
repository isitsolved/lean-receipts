import B26.CutComparison
import Mathlib.Tactic.LinearCombination

/-!
Combining the centered inequalities across both other inputs.
The local bound produces a gap between small and large one-body
occupations for the three-form.
-/
namespace B26.Color
noncomputable section

lemma gap_parameter {g : ℝ} (hg : 4/3 ≤ g) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1/2 ∧ g*(2*h-h^2) = 1 ∧ g*h^2 ≤ 1/3 := by
  have hp : 0 < g := by linarith
  let u := (g-1)/g
  have hs : 1/4 ≤ u := (le_div_iff₀ hp).mpr (by linarith)
  have hu : u < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  let h := 1 - Real.sqrt u
  have he : (Real.sqrt u)^2 = u := Real.sq_sqrt (by linarith)
  have hh : h ≤ 1/2 := by unfold h; nlinarith [Real.sqrt_nonneg u]
  have hl : 0 < h := by unfold h; nlinarith
  have eq : g*(2*h-h^2) = 1 := by
    rw [show 2*h-h^2 = 1-u by unfold h; linarith only [he]]
    unfold u
    field_simp
    ring
  refine ⟨h,hl,hh,eq,?_⟩
  linarith only [eq, mul_nonneg (mul_pos hp hl).le (sub_nonneg.mpr hh)]

lemma gap_force {g F m n : ℝ} (hg : 4/3 ≤ g) (hf : g < F)
    (hm : 0 ≤ m) (hu : m ≤ 1) (hn : n ≤ m^2)
    (hb : ∀ h : ℝ, g*(2*h-h^2) = 1 →
      F*(4*h*m-h^2*(1+m)) ≤ m+n) : m ≤ 1/3 := by
  obtain ⟨h,hl,ht,he,hh⟩ := gap_parameter hg
  by_contra! hm'
  have hp : 0 < 4*h*m-h^2*(1+m) := by
    rw [show 4*h*m-h^2*(1+m) = h*(4*m-h*(1+m)) by ring]
    exact mul_pos hl (by nlinarith)
  have a := (mul_lt_mul_of_pos_right hf hp).trans_le (hb h he)
  linarith only [a,hn,mul_nonneg (sub_nonneg.mpr hu)
    (sub_nonneg.mpr (hh.trans hm'.le)), congrArg (m * ·) he]

lemma row_gap {b c g F m n L A B X Z R Q : ℝ}
    (hb : 0 < b) (hc : 0 < c)
    (hg : 4/3 ≤ g) (he : g*(b+c+1) = (b+1)*(c+1)) (hf : g < F)
    (hm : 0 ≤ m) (hu : m ≤ 1) (hn : n ≤ m^2)
    (hr : R*b*(c+2) = (b+1)*(c+1)) (hq : Q*c*(b+2) = (b+1)*(c+1))
    (ha : 2*(b+c)*A ≤ b*(c+2)*L)
    (hd : 2*(b+c)*B ≤ c*(b+2)*L)
    (hs : X+Z = m+n-L+A+B)
    (hcenter : ∀ h : ℝ, (1-h)^2*(R*A+Q*B)+F*(4*h*m-h^2*(1+m)) ≤ X+Z) :
    m ≤ 1/3 := by
  apply gap_force hg hf hm hu hn
  intro h hw
  have e : (1-h)^2*((b+1)*(c+1)) = b*c := by
    rw [← he]
    linarith only [congrArg (· * (b+c+1)) hw,he]
  have h1 : (1-h)^2*R*(c+2) = c := by
    apply mul_left_cancel₀ hb.ne'
    linear_combination e + (1-h)^2*hr
  have h2 : (1-h)^2*Q*(b+2) = b := by
    apply mul_left_cancel₀ hc.ne'
    linear_combination e + (1-h)^2*hq
  have a : (b+c)*(A-(1-h)^2*R*A) ≤ b*L := by
    apply le_of_mul_le_mul_left _ (show 0 < c+2 by positivity)
    linear_combination ha - (b+c)*A*h1
  have d : (b+c)*(B-(1-h)^2*Q*B) ≤ c*L := by
    apply le_of_mul_le_mul_left _ (show 0 < b+2 by positivity)
    linear_combination hd - (b+c)*B*h2
  apply le_of_mul_le_mul_left _ (show 0 < b+c by positivity)
  linear_combination a + d + (b+c)*(hcenter h) + (b+c)*hs

lemma high_moment {b c F P T : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hl : 3*c+2 ≤ b) (hf : (b+1)*(c+1) < F*(b+c+1))
    (ht : F-1 ≤ T)
    (he : (c+1)*(b+1)*b^2*T ≤ c*(b+2)*((b+1)^2*(P+T)-(4*b+2)*F)) :
    1 < P := by
  let j := b^2-3*b*c-2*c
  have hj : 0 ≤ j := by
    unfold j
    linarith only [mul_nonneg hb.le (sub_nonneg.mpr hl),hl,hc]
  have ha := mul_le_mul_of_nonneg_left ht (show 0 ≤ (b+1)*j by positivity)
  have h : (b+1)*j*(F-1)+c*(b+2)*(4*b+2)*F ≤ c*(b+2)*(b+1)^2*P := by
    unfold j at *
    linarith only [he,ha]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ c*(b+2)*(b+1)^2 by positivity)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ b+c+1 by positivity)
  have ht' := mul_le_mul_of_nonneg_left h (show 0 ≤ b+c+1 by positivity)
  have hf' := mul_lt_mul_of_pos_left hf
    (show 0 < (b+1)*j + c*(b+2)*(4*b+2) by positivity)
  have ha' : 0 < c*(b+1)*(5*b*c+5*b+2*c+2) := by positivity
  unfold j at *
  linarith only [ht',hf',ha']

lemma middle_moment {b c F E P T : ℝ} (hb : 0 < b) (hc : 0 < c) (hf : 0 < F)
    (he : (c+1)*(b+1)*E = c*(b+2)*F)
    (ha : (F - F/(b+1))^2 * T ≤ E *
      (F*(P+T)-2*(F/(b+1))*3*F+(F/(b+1))^2*(3+(2*b+1)))) :
    (c+1)*(b+1)*b^2*T ≤ c*(b+2)*((b+1)^2*(P+T)-(4*b+2)*F) := by
  have e : b^2*F^2*T ≤ E*F*((b+1)^2*(P+T)-(4*b+2)*F) := by
    have a := mul_le_mul_of_nonneg_left ha (show 0 ≤ (b+1)^2 by positivity)
    field_simp at a
    linarith only [mul_le_mul_of_nonneg_left a hf.le]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hf)
  have a := mul_le_mul_of_nonneg_left e (show 0 ≤ (c+1)*(b+1) by positivity)
  rw [← mul_assoc _ (E*F), ← mul_assoc _ E, he] at a
  linarith only [a]

end
end B26.Color

/-!
One-body identities on a maximizing triple and exact local formulas
for the contraction of a three-form with a unit orbital.
-/
namespace B26.Color
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q r k : ℕ} {x y z v u : State ι} {D : ℝ}

lemma single_order (hu : Degree 1 u) (x : State ι) :
    Fock.sq (wedge u x) = Fock.sq u * Fock.sq x - Fock.sq (rightCut u x) := by
  rw [alternating_all hu]
  simp only [sum_range_succ,sum_range_zero,ordered_full hu,ordered_diag]
  norm_num [Nat.factorial]
  ring

lemma swap_energy (hx : Degree p x) (hy : Degree q y) :
    Fock.sq (wedge x y) = Fock.sq (wedge y x) := by
  rw [wedge_swap hx hy,sq_scale,pow_right_comm,neg_sq,one_pow,one_pow,one_mul]

lemma double_holes (hx : Degree p x) (hd : Fintype.card ι = p+q) (he : Even q) :
    holes (holes x) = x := by
  have h : ip (holes (holes x)) x = Fock.sq x := by
    rw [← volume_left,wedge_swap (holes_degree hd hx) hx,(he.mul_right _).neg_one_pow,
      one_smul,volume_right]
    rfl
  have hz : Fock.sq ((-1:ℝ) • x + holes (holes x)) = 0 := by
    rw [sq_expand,holes_sq,holes_sq,ip_comm,h]
    ring
  rw [sq_zero_iff,neg_one_smul,add_comm,← sub_eq_add_neg,sub_eq_zero] at hz
  exact hz

theorem ThreeTest.pair_cut (h : ThreeTest p q r x y D) (he : Even r)
    (hv : Degree k v) :
    Fock.sq (rightCut v (wedge y x)) =
      Fock.sq (wedge x y) * Fock.sq (wedge v (third x y)) := by
  have a := holes_degree h.dim (wedge_deg h.dx h.dy)
  have e := cut_holes a v
  rw [double_holes (wedge_deg h.dx h.dy) h.dim he] at e
  rw [wedge_swap h.dy h.dx,rightCut_scale,sq_scale,pow_right_comm,neg_sq,one_pow,
    one_pow,one_mul,e,holes_sq,swap_energy a hv,third,wedge_singleR,sq_scale,inv_pow,
    Real.sq_sqrt h.positive.le,← mul_assoc,mul_inv_cancel₀ h.positive.ne',one_mul]

theorem Worst.pair_cut (h : Worst p q r x y D) (he : Even r)
    (hv : Degree k v) :
    Fock.sq (rightCut v (wedge y x)) =
      Fock.sq (wedge x y) * Fock.sq (wedge v (third x y)) :=
  h.threeTest.pair_cut he hv

theorem ThreeTest.other_cut (h : ThreeTest p q r x y D) (hv : Degree k v) :
    Fock.sq (rightCut v (wedge y (third x y))) =
      Fock.sq (wedge x y) * Fock.sq (wedge v x) := by
  rw [h.toMaximizes.third_product h.dim,rightCut_scale, sq_scale,Real.sq_sqrt h.positive.le,
    cut_holes h.dx,holes_sq,swap_energy h.dx hv]

theorem Worst.other_cut (h : Worst p q r x y D) (hv : Degree k v) :
    Fock.sq (rightCut v (wedge y (third x y))) =
      Fock.sq (wedge x y) * Fock.sq (wedge v x) :=
  h.threeTest.other_cut hv

theorem ThreeTest.occupations (h : ThreeTest p (q+1) (r+1) x y D) (hu : Degree 1 u) :
    Fock.sq (rightCut u x) + Fock.sq (rightCut u y) +
      Fock.sq (rightCut u (third x y)) = Fock.sq u := by
  have e := h.rotate.toMaximizes.single hu
  rw [h.other_cut hu,h.toMaximizes.third_sq h.dim,single_order hu,h.nx,mul_one] at e
  have a := mul_left_cancel₀ h.positive.ne' e
  linarith only [a]

theorem Worst.occupations (h : Worst p (q+1) (r+1) x y D) (hu : Degree 1 u) :
    Fock.sq (rightCut u x) + Fock.sq (rightCut u y) +
      Fock.sq (rightCut u (third x y)) = Fock.sq u :=
  h.threeTest.occupations hu

theorem ThreeTest.pair_moments (h : ThreeTest p (q+1) (r+1) x y D) (hv : Degree 2 v) :
    cutOverlap x v + cutOverlap y v + cutOverlap (third x y) v = 2*Fock.sq v := by
  have h0 := ann_trace hv
  norm_num at h0
  rw [cutOverlap,cutOverlap,cutOverlap,← sum_add_distrib,← sum_add_distrib,
    ← h0]
  exact sum_congr rfl fun i _ => h.occupations (ann_deg hv i)

theorem Worst.pair_moments (h : Worst p (q+1) (r+1) x y D) (hv : Degree 2 v) :
    cutOverlap x v + cutOverlap y v + cutOverlap (third x y) v = 2*Fock.sq v :=
  h.threeTest.pair_moments hv

theorem ThreeTest.row_identity (h : ThreeTest p (q+1) (r+1) x y D) (hv : Degree 2 v) :
    Fock.sq (wedge v x) + Fock.sq (wedge v (third x y)) =
      Fock.sq v + Fock.sq (rightCut v y) - Fock.sq (wedge y v) +
        Fock.sq (rightCut v x) + Fock.sq (rightCut v (third x y)) := by
  rw [swap_energy h.dy hv,two_order hv,two_order hv,two_order hv,h.nx,h.ny,
    h.rotate.ny]
  linarith only [h.pair_moments hv]

theorem Worst.row_identity (h : Worst p (q+1) (r+1) x y D) (hv : Degree 2 v) :
    Fock.sq (wedge v x) + Fock.sq (wedge v (third x y)) =
      Fock.sq v + Fock.sq (rightCut v y) - Fock.sq (wedge y v) +
        Fock.sq (rightCut v x) + Fock.sq (rightCut v (third x y)) :=
  h.threeTest.row_identity hv

end
end B26.Color

/-!
A maximal one-body occupation controls the norm of contraction by
an arbitrary two-form in a three-particle state. This proof uses
compactness and the adjoint without selecting a full eigenbasis.
-/
namespace B26.Color
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {y u v : State ι}

def Peak (y u : State ι) : Prop :=
  Degree 1 u ∧ Fock.sq u = 1 ∧
  ∀ w : State ι, Degree 1 w → Fock.sq (rightCut w y) ≤ Fock.sq (rightCut u y) * Fock.sq w

lemma pick_peak (y : State ι) (i : ι) : ∃ u : State ι, Peak y u := by
  let a : State ι := fun s => if s = {i} then 1 else 0
  have ha : a ∈ unitForms ι 1 := by
    constructor
    · intro s hs
      simp [a,show s ≠ {i} by intro he; simp [he] at hs]
    · rw [sq_eq, sum_eq_single_of_mem {i} (mem_univ _)]
      · simp [a]
      · intro t _ ht; simp [a,ht]
  have hc : Continuous (fun x : State ι => Fock.sq (wedge x y)) :=
    continuous_sq.comp ((continuous_product (ι:=ι)).comp (continuous_id.prodMk continuous_const))
  obtain ⟨u,⟨du,nu⟩,hm⟩ := (compact_forms 1).exists_isMinOn ⟨a,ha⟩ hc.continuousOn
  refine ⟨u,du,nu,?_⟩
  intro w hw
  have e : Fock.sq w * Fock.sq (wedge u y) ≤ Fock.sq (wedge w y) := by
    by_cases h : w = 0
    · rw [(sq_zero_iff _).mpr h,zero_mul]
      exact sq_nn _
    obtain ⟨v,hv,nv,h0⟩ := normalized hw h
    have hl := isMinOn_iff.mp hm v (show v ∈ unitForms ι 1 from ⟨hv,nv⟩)
    have eq : Fock.sq (wedge w y) = Fock.sq w * Fock.sq (wedge v y) := by
      nth_rw 1 [h0]
      rw [wedge_singleL,sq_scale,Real.sq_sqrt (sq_nn _)]
    rw [eq]
    exact mul_le_mul_of_nonneg_left hl (sq_nn _)
  rw [single_order du,single_order hw,nu] at e
  linarith only [e]

lemma Peak.le_one (hu : Peak y u) (hy : Fock.sq y = 1) : Fock.sq (rightCut u y) ≤ 1 := by
  have h := sq_nn (wedge u y)
  rw [single_order hu.1,hu.2.1,hy] at h
  linarith only [h]

lemma Peak.contract (hu : Peak y u) (hy : Degree 3 y) (hv : Degree 2 v) :
    Fock.sq (rightCut v y) ≤ Fock.sq (rightCut u y) * Fock.sq v := by
  let w := rightCut v y
  have hw : Degree 1 w := rightCut_degree hv hy
  have eq : ip v (rightCut w y) = Fock.sq w := by
    rw [cut_adjoint,wedge_swap hw hv,show (-1:ℝ)^(1*2) = 1 by norm_num,
      one_smul,← cut_adjoint]
    rfl
  have h := (ip_sq v (rightCut w y)).trans
    (mul_le_mul_of_nonneg_left (hu.2.2 w hw) (sq_nn _))
  rw [eq] at h
  change Fock.sq w ≤ _
  rcases (sq_nn w).eq_or_lt with hw0|hw0
  · rw [← hw0]; exact mul_nonneg (sq_nn _) (sq_nn _)
  apply le_of_mul_le_mul_right _ hw0
  linarith only [h]

theorem Peak.low_overlap (hu : Peak y u) (hy : Degree 3 y) (ny : Fock.sq y = 1)
    (hl : Fock.sq (rightCut u y) ≤ 1/3) : cutOverlap y y ≤ 1 := by
  have h := sum_le_sum (s:=univ) (fun i _ => hu.contract hy (ann_deg hy i))
  rw [← mul_sum,ann_trace hy,ny,mul_one] at h
  norm_num at h
  unfold cutOverlap
  linarith only [h,hl]

end
end B26.Color

/-! Centered comparison in an arbitrary orbital, in every odd degree. -/
namespace B26.Color
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p r k : ℕ} {x y u v : State ι} {D : ℝ}

lemma cut_derivation (hu : Degree 1 u) (hy : Degree (k+1) y) (hk : Even k)
    (t : State ι) :
    rightCut u (wedge y t) = wedge (rightCut u y) t + (-1:ℝ) • wedge y (rightCut u t) := by
  simp only [cut_single hu,annihilate_wedge hy]
  rw [hk.add_one.neg_one_pow,
    show (-1:ℂ) = ((-1:ℝ):ℂ) by simp,Complex.coe_smul]

lemma ThreeTest.center_creation (h : ThreeTest (k+1) p r y x D) (hu : Degree 1 u)
    (hk : Even k) (t : State ι) :
    ip (wedge y t) (wedge u x) = ip t (rightCut (rightCut u y) x) := by
  rw [ip_comm, ← cut_adjoint,ip_comm,cut_derivation hu h.dx hk,ip_add,ip_smul,
    ← cut_adjoint,← cut_adjoint,h.orthogonal (Nat.odd_iff.mp hk.add_one)]
  simp [ip]

lemma Worst.center_creation (h : Worst (k+1) p r y x D) (hu : Degree 1 u)
    (hk : Even k) (t : State ι) :
    ip (wedge y t) (wedge u x) = ip t (rightCut (rightCut u y) x) :=
  h.threeTest.center_creation hu hk t

lemma ThreeTest.center_cut (h : ThreeTest (k+1) p r y x D) (hv : Degree k v) (hk : Even k)
    (t : State ι) :
    ip (wedge y t) (rightCut v (wedge y x)) =
      Fock.sq (wedge y x)*ip t (rightCut v x) := by
  rw [cut_adjoint,← wedge_assoc hv,wedge_swap hv h.dx,(hk.mul_right _).neg_one_pow,
    one_smul,wedge_assoc h.dx,← cut_adjoint,h.toMaximizes.right,ip_comm,ip_smul,
    ip_comm x,← cut_adjoint]

lemma Worst.center_cut (h : Worst (k+1) p r y x D) (hv : Degree k v) (hk : Even k)
    (t : State ι) :
    ip (wedge y t) (rightCut v (wedge y x)) =
      Fock.sq (wedge y x)*ip t (rightCut v x) :=
  h.threeTest.center_cut hv hk t

lemma ThreeTest.center_product (h : ThreeTest (k+1) p r y x D) (hu : Degree 1 u) (hk : Even k) :
    ip (wedge u x) (rightCut (rightCut u y) (wedge y x)) =
      Fock.sq (wedge y x)*Fock.sq (rightCut u y) := by
  have hv : Degree k (rightCut u y) := rightCut_degree hu (by rw [add_comm]; exact h.dx)
  rw [cut_adjoint,← wedge_assoc hv,wedge_swap hv hu,(hk.mul_right _).neg_one_pow,one_smul,
    best_left h.dx h.dy h.nx h.ny h.bound
      (show Degree (k+1) (wedge u (rightCut u y)) by rw [add_comm]; exact wedge_deg hu hv),
    ← cut_adjoint]
  rfl

lemma Worst.center_product (h : Worst (k+1) p r y x D) (hu : Degree 1 u) (hk : Even k) :
    ip (wedge u x) (rightCut (rightCut u y) (wedge y x)) =
      Fock.sq (wedge y x)*Fock.sq (rightCut u y) :=
  h.threeTest.center_product hu hk

theorem ThreeTest.single_center (h : ThreeTest (k+1) p r y x D) (hu : Degree 1 u)
    (hk : Even k) (hp : k ≤ p) (a : ℝ)
    (hnext : Scaled ι D (k+1) (p-k) (r+k)) :
    (Fock.sq (wedge y x) - a)^2 * Fock.sq (rightCut (rightCut u y) x) ≤
      D * factor (k+1) (p-k) (r+k) *
        (Fock.sq (rightCut (rightCut u y) (wedge y x))
          - 2*a*Fock.sq (wedge y x)*Fock.sq (rightCut u y)
          + a^2*Fock.sq (wedge u x)) := by
  let v := rightCut u y
  let t := rightCut v x
  let z := (-a) • wedge u x + rightCut v (wedge y x)
  have hv : Degree k v := rightCut_degree hu (by rw [add_comm]; exact h.dx)
  have ht : Degree (p-k) t := rightCut_degree hv (by rw [Nat.add_sub_of_le hp]; exact h.dy)
  have he : ip (wedge y t) z = (Fock.sq (wedge y x)-a)*Fock.sq t := by
    unfold z
    rw [ip_comm,ip_add,ip_smul,ip_comm,ip_comm _ (wedge y t),
      h.center_creation hu hk,h.center_cut hv hk]
    change -a*Fock.sq t + Fock.sq (wedge y x)*Fock.sq t = _
    ring
  have hz : Fock.sq z = Fock.sq (rightCut v (wedge y x))
        - 2*a*Fock.sq (wedge y x)*Fock.sq v + a^2*Fock.sq (wedge u x) := by
    unfold z v
    rw [sq_expand,h.center_product hu hk]
    ring
  have hm := hnext y t h.dx ht
  rw [h.nx,mul_one] at hm
  have hb := (ip_sq (wedge y t) z).trans (mul_le_mul_of_nonneg_right hm (sq_nn _))
  rw [he] at hb
  change _ * Fock.sq t ≤ _ * (Fock.sq (rightCut v (wedge y x))
    - 2*a*Fock.sq (wedge y x)*Fock.sq v + a^2*Fock.sq (wedge u x))
  rw [← hz]
  rcases (sq_nn t).eq_or_lt with h0|h0
  · rw [← h0,mul_zero]
    exact mul_nonneg (mul_nonneg (zero_le_one.trans h.large.le) (factor_pos ..).le) (sq_nn _)
  apply le_of_mul_le_mul_right _ h0
  linarith only [hb]

theorem Worst.single_center (h : Worst (k+1) p r y x D) (hu : Degree 1 u)
    (hk : Even k) (hp : k ≤ p) (a : ℝ) :
    (Fock.sq (wedge y x) - a)^2 * Fock.sq (rightCut (rightCut u y) x) ≤
      D * factor (k+1) (p-k) (r+k) *
        (Fock.sq (rightCut (rightCut u y) (wedge y x))
          - 2*a*Fock.sq (wedge y x)*Fock.sq (rightCut u y)
          + a^2*Fock.sq (wedge u x)) :=
  h.threeTest.single_center hu hk hp a
    (h.controls _ _ _ (by have := h.dim; omega))

end
end B26.Color

/-! The two ratios used for a three-form can be written with
the same formulas for an even or an odd partner. -/
namespace B26.Color
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p r b c : ℕ} {x y u v : State ι} {D : ℝ}

lemma self_factor_general (hp : p/2 = b) (hr : r/2 = c) (hb : 1 ≤ b) :
    2*((b:ℝ)+c) * factor (p-2) r 5 = b*(c+2) * factor p 3 r := by
  have e := self_factor hb c
  simp only [factor,show (p-2)/2=b-1 by omega,show (2*b+1-2)/2=b-1 by omega,
    show (2*b+1)/2=b by omega,show 2*c/2=c by omega,hp,hr] at *
  exact e

lemma center_factor_general (hp : p/2 = b) (hr : r/2 = c) (hb : 1 ≤ b) :
    ((b:ℝ)+1)*(c+1)*factor 3 (p-2) (r+2) = b*(c+2)*factor 3 p r := by
  have e := center_factor hb c
  simp only [factor,show (p-2)/2=b-1 by omega,show (2*b+1-2)/2=b-1 by omega,
    show (2*b+1)/2=b by omega,show 2*c/2=c by omega,show (r+2)/2=c+1 by omega,
    show (2*c+2)/2=c+1 by omega,hp,hr] at *
  exact e

def rowRatio (b c : ℕ) : ℝ := ((b:ℝ)+1)*(c+1)/(b*(c+2))

lemma rowRatio_eq (hb : 1 ≤ b) (c : ℕ) :
    rowRatio b c * b * (c+2) = ((b:ℝ)+1)*(c+1) := by
  have h : 0 < (b:ℝ) := by exact_mod_cast hb
  rw [rowRatio, mul_assoc,div_mul_cancel₀ _ (by positivity)]

theorem ThreeTest.row_self (h : ThreeTest 3 p r y x D) (hp : p/2 = b) (hr : r/2 = c)
    (hb : 1 ≤ b) (hv : Degree 2 v) :
    2*((b:ℝ)+c)*Fock.sq (rightCut v x) ≤ b*(c+2)*Fock.sq (wedge y v) := by
  apply le_of_mul_le_mul_left _ (factor_pos p 3 r)
  have e := mul_le_mul_of_nonneg_left (h.two_cut hv (by omega))
    (show 0 ≤ 2*((b:ℝ)+c) by positivity)
  rw [← mul_assoc _ (factor _ _ (3+2)), self_factor_general hp hr hb] at e
  linarith only [e]

theorem Worst.row_self (h : Worst 3 p r y x D) (hp : p/2 = b) (hr : r/2 = c)
    (hb : 1 ≤ b) (hv : Degree 2 v) :
    2*((b:ℝ)+c)*Fock.sq (rightCut v x) ≤ b*(c+2)*Fock.sq (wedge y v) :=
  h.threeTest.row_self hp hr hb hv

theorem ThreeTest.row_ratio (h : ThreeTest 3 p r y x D) (hp : p/2 = b) (hr : r/2 = c)
    (hb : 1 ≤ b) :
    rowRatio b c * (D*factor 3 (p-2) (r+2)) = Fock.sq (wedge y x) := by
  rw [h.sharp]
  apply mul_left_cancel₀ (show (b:ℝ)*(c+2) ≠ 0 by
    have h : 0 < (b:ℝ) := by exact_mod_cast hb
    positivity)
  linear_combination D * center_factor_general hp hr hb +
    D * factor 3 (p-2) (r+2) * rowRatio_eq hb c

theorem Worst.row_ratio (h : Worst 3 p r y x D) (hp : p/2 = b) (hr : r/2 = c)
    (hb : 1 ≤ b) :
    rowRatio b c * (D*factor 3 (p-2) (r+2)) = Fock.sq (wedge y x) :=
  h.threeTest.row_ratio hp hr hb

lemma row_normalize {F G R N M X Z t : ℝ} (hf : 0 < F) (hg : 0 < G) (hr : R*G = F)
    (e : (F-t*F)^2*N ≤ G*(F*Z-2*(t*F)*F*M+(t*F)^2*(1-X))) :
    (1-t)^2*(R*N)+F*(2*t*M-t^2*(1-X)) ≤ Z := by
  apply le_of_mul_le_mul_left _ (mul_pos hf hg)
  linear_combination e + (1-t)^2 * F * N * hr

theorem ThreeTest.row_center (h : ThreeTest 3 p r y x D) (hp : p/2 = b) (hr : r/2 = c)
    (hb : 1 ≤ b) (hu : Degree 1 u) (nu : Fock.sq u = 1)
    (t : ℝ) {Z : ℝ} (he : Fock.sq (rightCut (rightCut u y) (wedge y x)) =
      Fock.sq (wedge y x)*Z) :
    (1-t)^2*(rowRatio b c*Fock.sq (rightCut (rightCut u y) x)) +
      Fock.sq (wedge y x)*(2*t*Fock.sq (rightCut u y) -
        t^2*(1-Fock.sq (rightCut u x))) ≤ Z := by
  have ha := h.single_center hu (by decide) (by omega) (t*Fock.sq (wedge y x))
    (h.three _ _ (by have := h.dim; omega))
  rw [he,single_order hu,nu,h.ny,one_mul] at ha
  exact row_normalize h.positive (mul_pos (zero_lt_one.trans h.large) (factor_pos ..))
    (h.row_ratio hp hr hb) ha

theorem Worst.row_center (h : Worst 3 p r y x D) (hp : p/2 = b) (hr : r/2 = c)
    (hb : 1 ≤ b) (hu : Degree 1 u) (nu : Fock.sq u = 1)
    (t : ℝ) {Z : ℝ} (he : Fock.sq (rightCut (rightCut u y) (wedge y x)) =
      Fock.sq (wedge y x)*Z) :
    (1-t)^2*(rowRatio b c*Fock.sq (rightCut (rightCut u y) x)) +
      Fock.sq (wedge y x)*(2*t*Fock.sq (rightCut u y) -
        t^2*(1-Fock.sq (rightCut u x))) ≤ Z :=
  h.threeTest.row_center hp hr hb hu nu t he

end
end B26.Color

/-!
For an arbitrary number of orbitals at a worst three-particle cut,
the largest one-particle occupation is at most one third.
-/
namespace B26.Color
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p r b c : ℕ} {x y u : State ι} {D : ℝ}

lemma single_large (hb : 1 ≤ b) (hc : 1 ≤ c) : 4/3 ≤ yang 1 b c := by
  have h : 4/3 = yang 1 1 1 := by rw [yang_single]; norm_num
  rw [h]
  refine (yang_mono 1 (le_refl 1) hb).trans ?_
  rw [yang_cycle,yang_cycle 1 b c]
  exact yang_mono _ le_rfl hc

theorem ThreeTest.single_large (h : ThreeTest p 3 r x y D) (hp : p/2 = b) (hr : r/2 = c) :
    yang 1 b c < Fock.sq (wedge x y) := by
  rw [h.sharp,factor,hp,hr,show 3/2=1 by decide,yang_swap b 1]
  exact lt_mul_of_one_lt_left (yang_pos ..) h.large

theorem Worst.single_large (h : Worst p 3 r x y D) (hp : p/2 = b) (hr : r/2 = c) :
    yang 1 b c < Fock.sq (wedge x y) :=
  h.threeTest.single_large hp hr

theorem ThreeTest.row_joint (h : ThreeTest p 3 (r+1) x y D) (he : Even (r+1))
    (hp : p/2 = b) (hr : (r+1)/2 = c) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (du : Degree 1 u) (nu : Fock.sq u = 1) (t : ℝ) :
    (1-t)^2*(rowRatio b c * Fock.sq (rightCut (rightCut u y) x) +
      rowRatio c b * Fock.sq (rightCut (rightCut u y) (third x y))) +
      Fock.sq (wedge x y) * (4*t*Fock.sq (rightCut u y) - t^2*(1+Fock.sq (rightCut u y))) ≤
      Fock.sq (wedge (rightCut u y) x) + Fock.sq (wedge (rightCut u y) (third x y)) := by
  have hv : Degree 2 (rightCut u y) := rightCut_degree du h.dy
  have e1 := h.pair_cut he hv
  have e2 := h.other_cut hv
  have a := h.flip.row_center hp hr hb du nu t (Z:=Fock.sq (wedge (rightCut u y) (third x y)))
    (by rw [h.toMaximizes.swapped_sq]; exact e1)
  have d := h.rotate.row_center hr hp hc du nu t (Z:=Fock.sq (wedge (rightCut u y) x))
    (by rw [h.toMaximizes.third_sq h.dim]; exact e2)
  rw [h.toMaximizes.swapped_sq] at a
  rw [h.toMaximizes.third_sq h.dim] at d
  have hs := h.occupations du
  rw [nu] at hs
  linear_combination a + d - Fock.sq (wedge x y)*t^2*hs

theorem Worst.row_joint (h : Worst p 3 (r+1) x y D) (he : Even (r+1))
    (hp : p/2 = b) (hr : (r+1)/2 = c) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (du : Degree 1 u) (nu : Fock.sq u = 1) (t : ℝ) :
    (1-t)^2*(rowRatio b c * Fock.sq (rightCut (rightCut u y) x) +
      rowRatio c b * Fock.sq (rightCut (rightCut u y) (third x y))) +
      Fock.sq (wedge x y) * (4*t*Fock.sq (rightCut u y) - t^2*(1+Fock.sq (rightCut u y))) ≤
      Fock.sq (wedge (rightCut u y) x) + Fock.sq (wedge (rightCut u y) (third x y)) :=
  h.threeTest.row_joint he hp hr hb hc du nu t

theorem ThreeTest.peak_third (h : ThreeTest p 3 (r+1) x y D) (he : Even (r+1))
    (hp : p/2 = b) (hr : (r+1)/2 = c) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hu : Peak y u) : Fock.sq (rightCut u y) ≤ 1/3 := by
  have hv : Degree 2 (rightCut u y) := rightCut_degree hu.1 h.dy
  have hd := h.rotate.row_self hr hp hc hv
  rw [add_comm (c:ℝ)] at hd
  have hq := rowRatio_eq hc b
  rw [mul_comm ((c:ℝ)+1)] at hq
  have hl := hu.contract h.dy hv
  rw [← pow_two] at hl
  refine row_gap (b:=b) (c:=c) (by exact_mod_cast hb) (by exact_mod_cast hc)
    (Color.single_large hb hc) ?_ (h.single_large hp hr)
    (sq_nn _) (hu.le_one h.ny) hl (rowRatio_eq hb c) hq
    (h.flip.row_self hp hr hb hv) ?_ (h.row_identity hv)
    (h.row_joint he hp hr hb hc hu.1 hu.2.1)
  · rw [yang_single,div_mul_cancel₀ _ (by positivity)]
  · linarith only [hd]

theorem Worst.peak_third (h : Worst p 3 (r+1) x y D) (he : Even (r+1))
    (hp : p/2 = b) (hr : (r+1)/2 = c) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hu : Peak y u) : Fock.sq (rightCut u y) ≤ 1/3 :=
  h.threeTest.peak_third he hp hr hb hc hu

theorem ThreeTest.low_purity (h : ThreeTest p 3 (r+1) x y D) (he : Even (r+1))
    (hp : p/2 = b) (hr : (r+1)/2 = c) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    cutOverlap y y ≤ 1 := by
  have hd := h.dim
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  obtain ⟨u,hu⟩ := pick_peak y i
  exact hu.low_overlap h.dy h.ny (h.peak_third he hp hr hb hc hu)

theorem Worst.low_purity (h : Worst p 3 (r+1) x y D) (he : Even (r+1))
    (hp : p/2 = b) (hr : (r+1)/2 = c) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    cutOverlap y y ≤ 1 :=
  h.threeTest.low_purity he hp hr hb hc

end
end B26.Color

/-!
No violation with a largest ratio can have a three-particle input.
This reduction uses comparisons at other cuts, including cuts of five.
-/
namespace B26.Color
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p r b c m n K : ℕ} {x y : State ι} {D : ℝ}

lemma gain_unmixed (hy : Degree 3 y) (ny : Fock.sq y = 1) :
    selfEnergy y = 3 - cutOverlap y y := by
  have e := three_order hy y
  rw [odd_square hy (by decide), (sq_zero_iff _).mpr rfl,cut_self hy ny,vac_sq,ny] at e
  rw [self_three hy ny, firstMoment]
  linarith only [e]

theorem ThreeTest.high_purity (h : ThreeTest 3 (2*c) (2*b+1) y x D) (hc : 1 ≤ c)
    (hb : 1 ≤ b) (hl : 3*c+2 ≤ b) : 1 < cutOverlap y y := by
  let F := Fock.sq (wedge y x)
  have hf : ((b:ℝ)+1)*(c+1) < F*(b+c+1) := by
    have h' := h.flip.single_large (b:=c) (c:=b) (by omega) (by omega)
    rw [h.toMaximizes.swapped_sq,yang_single,add_comm (c:ℝ) (b:ℝ),
      mul_comm ((c:ℝ)+1),div_lt_iff₀ (by positivity)] at h'
    exact h'
  have ht : F-1 ≤ cutOverlap x y := by
    have e := three_order h.dx x
    rw [h.orthogonal (by decide),h.nx,h.ny,(sq_zero_iff _).mpr rfl] at e
    unfold F
    linarith only [e,ordered_nn 2 y x]
  have hF : cutOverlap (wedge y x) y = F*(cutOverlap y y + cutOverlap x y) := by
    have e := three_order h.dx x
    rw [h.orthogonal (by decide),h.nx,h.ny,(sq_zero_iff _).mpr rfl] at e
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show 2*c ≠ 0 by omega)
    change 2*c = k+1 at hk
    have hm : Maximizes 3 (k+1) y x := hk ▸ h.toMaximizes
    rw [hm.mixed,gain_unmixed h.dx h.nx,firstMoment]
    unfold F
    congr 1
    linarith only [e]
  have hp : 0 < (b:ℝ) := by exact_mod_cast hb
  have hq : 0 < (c:ℝ) := by exact_mod_cast hc
  apply high_moment hp hq (by exact_mod_cast hl) hf ht
  apply middle_moment (E:=D*factor 3 (2*c-2) (2*b+1+2)) hp hq h.positive
  · rw [h.sharp]
    linear_combination D * center_factor_general (p:=2*c) (r:=2*b+1)
      (b:=c) (c:=b) (by omega) (by omega) hc
  have a := h.toMaximizes.centered_transfer h.dim h.positive (by decide)
      (mul_pos (zero_lt_one.trans h.large) (factor_pos ..)).le
      (h.three (2*c-2) (2*b+1+2) (by have := h.dim; omega)) (by omega) (F/(b+1))
  rw [hF] at a
  push_cast at a
  exact a

theorem Worst.high_purity (h : Worst 3 (2*c) (2*b+1) y x D) (hc : 1 ≤ c)
    (hb : 1 ≤ b) (hl : 3*c+2 ≤ b) : 1 < cutOverlap y y :=
  h.threeTest.high_purity hc hb hl

theorem ThreeTest.exclude_three (h : ThreeTest (2*b+1) 3 (2*c) x y D)
    (hb : 1 ≤ b) (hc : 1 ≤ c) : False := by
  rcases le_total b (3*c+2) with hl|hl
  · exact ThreeTest.small (b:=b) (c:=c) h.flip hb hl
  have hh := h.rotate.high_purity hc hb hl
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (show 2*c ≠ 0 by omega)
  change 2*c = r+1 at hr
  have hw : ThreeTest (2*b+1) 3 (r+1) x y D := hr ▸ h
  have he : Even (r+1) := by rw [← hr]; exact even_two_mul c
  exact (not_lt.mpr (hw.low_purity he (by omega) (by omega) hb hc)) hh

theorem Worst.exclude_three (h : Worst (2*b+1) 3 (2*c) x y D)
    (hb : 1 ≤ b) (hc : 1 ≤ c) : False :=
  h.threeTest.exclude_three hb hc

/-- A counterexample would have to reach its largest ratio on
two odd inputs, each of degree at least five. -/
theorem all_of_five (he : Fintype.card ι = 2*m) (hn : n ≤ m) (hk : K ≤ 2*n)
    (H : ∀ a b c : ℕ, 2 ≤ a → a ≤ b → 2 ≤ c →
      ∀ x y : State ι, ∀ D, ¬ Worst (2*b+1) (2*a+1) (2*c) x y D) :
    DensityBound ι (2*n) K (catalogue m n K) := by
  apply all_of_no_worst he hn hk
  intro p q r hh x y D h
  unfold Hard at hh
  have hp : p = 2*(p/2)+1 := by omega
  have hr : r = 2*(r/2) := by omega
  rw [hp,hr] at h
  by_cases hq : q = 3
  · subst q
    exact h.exclude_three (by omega) (by omega)
  rw [show q = 2*(q/2)+1 by omega] at h
  exact H (q/2) (p/2) (r/2) (by omega) (by omega) (by omega) x y D h

end
end B26.Color
