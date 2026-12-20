import E19.Dual
import E19.Boundary

/-!
# Bounding a block-positive witness and the separable ball

For each matrix block, the square of its Frobenius norm is at most
the product of the two diagonal traces. We use a separable two-block
contraction with that very block as the off-diagonal entry. Summation
gives the witness inequality behind the Gurvits–Barnum ball.
-/
noncomputable section
namespace E19.Purity
open Matrix Frames
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {X W : Joint m n}

omit [DecidableEq n] in
theorem entry (W : Joint m n) (i j : m) (Y : Mat n) :
    (W*(atom i j ⊗ₖ Y)).trace = (part W j i * Y).trace := by
  simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, part, atom,
    single_apply, ite_and, ite_mul, mul_ite]

theorem diagonal (hw : BlockPositive W) (i : m) :
    0 ≤ (part W i i).trace.re := by
  have h := hw _ _ (atom_pos i) (Matrix.PosSemidef.one (n := n) (R := ℂ))
  rwa [entry,Matrix.mul_one] at h

theorem test (h : W.IsHermitian) (hw : BlockPositive W) (i j : m)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ((part W i j)ᴴ*part W i j).trace.re ≤ a*b) :
    2*((part W i j)ᴴ*part W i j).trace.re ≤
      a*(part W i i).trace.re + b*(part W j j).trace.re := by
  let T := part W i j
  have he : part W j i = Tᴴ := by rw [show T=part W i j from rfl,Band.part_adj,h.eq]
  have ht : (-T)ᴴ*(-T) ≤ (a*b) • 1 := by
    rw [conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg]
    exact (Spectral.trace_bound (Matrix.posSemidef_conjTranspose_mul_self T)).trans
      (smul_le_smul_of_nonneg_right hf (Matrix.PosSemidef.one.nonneg))
  have hh := hw.test (Boundary.contraction_nonneg i j ha hb ht)
  simp only [block,Matrix.mul_add,trace_add,entry,he,Matrix.mul_smul,Matrix.mul_one,
    trace_smul,conjTranspose_neg,Matrix.mul_neg,trace_neg,trace_mul_comm (part W i j) Tᴴ,
    Complex.add_re,Complex.neg_re,Complex.real_smul,Complex.re_ofReal_mul] at hh
  unfold T at hh
  linarith only [hh]

theorem product_bound {x y f : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hf : 0 ≤ f)
    (h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → f ≤ a*b → 2*f ≤ a*x+b*y) : f ≤ x*y := by
  rcases hy.eq_or_lt with h₀|h₀
  · rcases hx.eq_or_lt with h₁|h₁
    · subst x y
      linarith only [h 1 f (by norm_num) hf (by simp)]
    have h₂ := h (f/x) x (div_nonneg hf hx) hx (div_mul_cancel₀ f h₁.ne').ge
    rw [div_mul_cancel₀ _ h₁.ne'] at h₂
    linarith only [h₂]
  have h₂ := h y (f/y) hy (div_nonneg hf hy) (mul_div_cancel₀ f h₀.ne').ge
  rw [div_mul_cancel₀ _ h₀.ne'] at h₂
  linarith only [h₂]

theorem block_bound (h : W.IsHermitian) (hw : BlockPositive W) (i j : m) :
    ((part W i j)ᴴ * part W i j).trace.re ≤ (part W i i).trace.re * (part W j j).trace.re :=
  product_bound (diagonal hw i) (diagonal hw j)
    (Complex.le_def.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
    (fun _ _ ha hb => test h hw i j ha hb)

omit [DecidableEq m] [DecidableEq n] in
theorem parts_trace (W : Joint m n) : W.trace.re = ∑ i, (part W i i).trace.re := by
  simp [Matrix.trace,part,Fintype.sum_prod_type,Complex.re_sum]

omit [DecidableEq m] [DecidableEq n] in
theorem columns (W : Joint m n) (j : m) :
    part (Wᴴ*W) j j = ∑ i, (part W i j)ᴴ * part W i j := by
  ext k l
  simp [part, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

theorem witness_bound (h : W.IsHermitian) (hw : BlockPositive W) :
    (W*W).trace.re ≤ W.trace.re^2 := by
  have he : W*W = Wᴴ*W := by rw [h.eq]
  rw [he,parts_trace,parts_trace,pow_two,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [columns,trace_sum,Complex.re_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (block_bound h hw i j).trans_eq (mul_comm _ _)

end E19.Purity

namespace E19.Purity
open Matrix Frames
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {X W : Joint m n}

omit [DecidableEq m] [DecidableEq n] in
theorem square {Y : Joint m n} (h : Y.IsHermitian) : 0 ≤ (Y*Y).trace.re := by
  have hh := (Complex.le_def.mp (Matrix.posSemidef_conjTranspose_mul_self Y).trace_nonneg).1
  rwa [h.eq] at hh

theorem quadratic (hx : X.IsHermitian) (hw : W.IsHermitian) (a b c : ℝ) :
    0 ≤ a^2*(X*X).trace.re + b^2*(W*W).trace.re +
      c^2*(Fintype.card (m × n) : ℝ) +
      2*a*b*(W*X).trace.re - 2*a*c*X.trace.re - 2*b*c*W.trace.re := by
  let Y : Joint m n := a • X + b • W - c • 1
  have hy : Y.IsHermitian := by
    simp only [Y,Matrix.IsHermitian,conjTranspose_sub,conjTranspose_add,
      conjTranspose_smul,star_trivial,hx.eq,hw.eq,conjTranspose_one]
  have hh := square hy
  simp only [Y,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,trace_add,trace_sub,
    trace_smul,trace_one,trace_mul_comm X W,Complex.add_re,Complex.sub_re,Complex.real_smul,
    Complex.re_ofReal_mul,Complex.natCast_re] at hh
  linarith only [hh]

theorem pair (hd : 1 < Fintype.card (m × n)) (hx : X.PosSemidef)
    (hp : (Fintype.card (m × n) - (1:ℝ))*(X*X).trace.re ≤ X.trace.re^2)
    (hw : W.IsHermitian) (ht : BlockPositive W) : 0 ≤ (W*X).trace.re := by
  let k := (Fintype.card (m × n) : ℝ)-1
  have hk : 0 < k := sub_pos.mpr (by exact_mod_cast hd)
  have hW := witness_bound hw ht
  have h₁ : 0 ≤ W.trace.re := by simpa using ht.test separable_one
  have h₂ := Complex.le_def.mp hx.trace_nonneg
  rcases h₁.eq_or_lt with h₀|h₀
  · have hz : W = 0 := Boundary.zero_radius hw (by
      rw [← h₀] at hW
      linarith only [square hw,hW])
    simp [hz]
  rcases (show 0 ≤ X.trace.re from h₂.1).eq_or_lt with hx₀|hx₀
  · have hz := hx.trace_eq_zero_iff.mp (Complex.ext hx₀.symm h₂.2.symm)
    simp [hz]
  have hh := quadratic hx.isHermitian hw (W.trace.re*k) X.trace.re (X.trace.re*W.trace.re)
  have hs := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ W.trace.re^2*k by positivity)
  have ht' := mul_le_mul_of_nonneg_left hW (sq_nonneg X.trace.re)
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2*(W.trace.re*k)*X.trace.re by positivity)
  unfold k at hs hh ⊢
  linarith only [hh,ht',hs]

theorem separable (hd : 1 < Fintype.card (m × n)) (hx : X.PosSemidef)
    (hp : (Fintype.card (m × n) - (1:ℝ))*(X*X).trace.re ≤ X.trace.re^2) : Separable X :=
  (Dual.positive_iff hx).mpr fun _ hw ht => pair hd hx hp hw (Witness.test_iff.mp ht)

theorem absolute (hd : 1 < Fintype.card (m × n)) (hx : X.PosSemidef)
    (hp : (Fintype.card (m × n) - (1:ℝ))*(X*X).trace.re ≤ X.trace.re^2) : ASep X := by
  intro U
  apply separable hd (hx.mul_mul_conjTranspose_same U.val)
  rw [Boundary.square_conjugate U.property,trace_mul_cycle,left U.property,Matrix.one_mul]
  exact hp

/-- Gurvits–Barnum condition for density matrices. -/
theorem density (hd : 1 < Fintype.card (m × n)) (hx : X.PosSemidef) (ht : X.trace = 1)
    (hp : (X*X).trace.re ≤ 1/(Fintype.card (m × n) - (1:ℝ))) : ASep X := by
  apply absolute hd hx
  rw [ht,Complex.one_re,one_pow,mul_comm]
  exact (le_div_iff₀ (sub_pos.mpr (show (1:ℝ) < Fintype.card (m × n) by
    exact_mod_cast hd))).mp hp

end E19.Purity

/-!
## Applying the purity bound to the remaining eigenvalues

The head is spread across a pair of weights as in the capped test.
A middle interval is paid for separately. The last portion need only
satisfy the separable-ball test, which allows several small eigenvalues.
-/
namespace E19.Ordered
open Matrix Frames
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

def inBall (z : Fin 9 → ℝ) : Prop :=
  (∀ i, 0 ≤ z i) ∧ 8*(∑ i, z i^2) ≤ (∑ i, z i)^2

theorem diagonal_ball {z : Fin 9 → ℝ} (h : inBall z) : ASep (Ordered.diag z) := by
  have hp : (Ordered.diag z).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (h.1 _)
  apply Purity.absolute (by rw [card]; decide) hp
  have he : Ordered.diag z * Ordered.diag z = Ordered.diag (fun i => z i^2) := by
    simp [Ordered.diag,diagonal_mul_diagonal,pow_two]
  rw [he,Hildebrand.diag_trace,Hildebrand.diag_trace,Complex.ofReal_re,Complex.ofReal_re,card]
  norm_num
  exact h.2

noncomputable def rest (d : Fin 9 → ℝ) (b c s t : ℝ) (i : Fin 9) :=
  min (d i) c - (threshold s t / 2 + (b-c))

def passesBall (d : Fin 9 → ℝ) : Prop :=
  ∃ b c s t : ℝ, c ≤ b ∧ 0 ≤ t ∧ t ≤ s ∧ d 0-b ≤ s ∧
    (∑ i, excess d b i) = s+t ∧ inBall (rest d b c s t)

theorem split_ball {d : Fin 9 → ℝ} (hd : Antitone d) (h : passesBall d) :
    ASep (Ordered.diag d) := by
  obtain ⟨b,c,s,t,hc,ht,hst,hs,he,hz⟩ := h
  have hh := redistribute ht hst (x := excess d b) (fun i =>
    ⟨le_max_right _ _,max_le ((sub_le_sub (hd (Fin.zero_le i)) le_rfl).trans hs) (ht.trans hst)⟩) he
  let y (i : Fin 9) := min (d i) b - min (d i) c + (b-c)
  have hy : ASep (Ordered.diag y) := by
    have hyy (i : Fin 9) : b-c ≤ y i-0 ∧ y i-0 ≤ 2*(b-c) := by
      unfold y
      rcases le_total b (d i) with hi|hi
      · rw [min_eq_right hi,min_eq_right (hc.trans hi)]
        constructor <;> linarith
      rw [min_eq_left hi]
      rcases le_total c (d i) with hj|hj
      · rw [min_eq_right hj]
        constructor <;> linarith
      rw [min_eq_left hj]
      constructor <;> linarith
    have hy' := Lattice.shift (a := y) (b := fun _ => 0) (sub_nonneg.mpr hc) hyy
    simpa [Ordered.diag] using hy'
  convert (hh.add hy).add (diagonal_ball hz) using 1
  ext i j
  by_cases hij : i=j
  · subst j
    simp only [Ordered.diag,Matrix.add_apply,Matrix.diagonal_apply_eq,Matrix.smul_apply,
      Matrix.one_apply_eq,Complex.real_smul,mul_one,← Complex.ofReal_add,Complex.ofReal_inj,
      rest,y,excess]
    rcases le_total (d (index i)) b with hi|hi
    · rw [max_eq_right (sub_nonpos.mpr hi),min_eq_left hi]
      ring
    rw [max_eq_left (sub_nonneg.mpr hi),min_eq_right hi]
    ring
  simp [Ordered.diag,hij]

theorem ball_test {ρ : Mat Sites} (h : ρ.IsHermitian)
    (hc : passesBall (values h)) : ASep ρ := by
  obtain ⟨U,hu,he⟩ := realized h
  exact he.symm ▸ (split_ball (descending h) hc).conjugate hu

/-- The previous capped test is recovered at the eighth eigenvalue. -/
theorem ball_of_capped {d : Fin 9 → ℝ} (hd : Antitone d) (h : capped d) :
    passesBall d := by
  obtain ⟨b,s,t,hl,_,ht,hst,hs,he,hf⟩ := h
  refine ⟨b,d 7,s,t,hl,ht,hst,hs,he,?_⟩
  let u := d 7 - (threshold s t / 2 + (b-d 7))
  let v := d 8 - (threshold s t / 2 + (b-d 7))
  have hv : 0 ≤ v := sub_nonneg.mpr hf
  have hu : v ≤ u := sub_le_sub (hd (by decide)) le_rfl
  have hr (i : Fin 9) : rest d b (d 7) s t i = if i=8 then v else u := by
    by_cases hi : i=8
    · subst i
      simp only [rest,min_eq_left (hd (by decide : (7:Fin 9) ≤ 8)),ite_true,v]
    rw [if_neg hi,rest,min_eq_right (hd (show i ≤ 7 by omega))]
  constructor
  · intro i
    rw [hr]
    split <;> first | exact hv | exact hv.trans hu
  · simp only [hr]
    simp +decide [Fin.sum_univ_succ]
    linarith only [mul_nonneg hv (sub_nonneg.mpr hu),sq_nonneg v]

end E19.Ordered

namespace E19.Ordered
open Matrix Frames
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

/-- A rational example where both the whole-matrix purity bound and
the capped test fail, but the combination succeeds. -/
noncomputable def example41 (i : Fin 9) : ℝ :=
  if i=0 then 8/41 else if i=1 then 7/41 else if i≤6 then 4/41 else 3/41

theorem data41 : Antitone example41 ∧ (∑ i, example41 i) = 1 ∧
    8 * (∑ i, example41 i^2) - (∑ i, example41 i)^2 = 7/41^2 := by
  refine ⟨Fin.antitone_iff_succ_le.mpr ?_,?_⟩
  · intro i
    fin_cases i <;> simp +decide [example41] <;> norm_num
  · simp +decide [example41,Fin.sum_univ_succ]
    norm_num

theorem not_capped41 : ¬ capped example41 := by
  rintro ⟨b,s,t,hl,hu,ht,hst,hs,he,hf⟩
  change 3/41 ≤ b at hl
  change b ≤ 4/41 at hu
  change 8/41-b ≤ s at hs
  change threshold s t/2+(b-3/41) ≤ 3/41 at hf
  have h₀ : 0 ≤ 8/41-b := by linarith
  have h₁ : 0 ≤ 7/41-b := by linarith
  have h₂ : 0 ≤ 4/41-b := by linarith
  have h₃ : 3/41-b ≤ 0 := by linarith
  simp +decide only [excess,example41,Fin.sum_univ_succ,if_true,if_false,
    max_eq_left h₀,max_eq_left h₁,max_eq_left h₂,max_eq_right h₃] at he
  have hm : 1/4 ≤ Certificate.slope := by
    unfold Certificate.slope
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  linarith only [hu,hs,he,hf,line_le s t,mul_le_mul_of_nonneg_right hm ht]

theorem combined41 : passesBall example41 := by
  refine ⟨4/41,4/41,4/41,3/41,le_rfl,by norm_num,by norm_num,
    by change (8:ℝ)/41-4/41 ≤ 4/41; norm_num,?_,?_⟩
  · simp +decide [example41,excess,Fin.sum_univ_succ]
    norm_num
  have hb : threshold (4/41) (3/41)/2 ≤ 13/205 := by
    rw [threshold,if_neg]
    · rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
      apply Real.sqrt_le_iff.mpr
      exact ⟨by norm_num,by linarith only [Certificate.improvement.1]⟩
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  let u := 3/41-threshold (4/41) (3/41)/2
  have hu : 2/205 ≤ u := by unfold u; linarith only [hb]
  have hz (i : Fin 9) : rest example41 (4/41) (4/41) (4/41) (3/41) i =
      if i ≤ 6 then u+1/41 else u := by
    unfold rest example41 u
    split_ifs <;> first | omega | (norm_num <;> ring)
  constructor
  · intro i
    rw [hz]
    split <;> linarith
  · simp +decide [hz,Fin.sum_univ_succ]
    linarith only [sq_nonneg (u-2/205),hu]

theorem example_41 {ρ : Mat Sites} (h : ρ.IsHermitian) (he : values h = example41) :
    ρ.PosSemidef ∧ ρ.trace = 1 ∧ ASep ρ ∧ APPT ρ ∧
      ¬ capped (values h) ∧ ¬ inBall (values h) := by
  have hs := ball_test h (he.symm ▸ combined41)
  refine ⟨?_,?_,hs,necessary hs,?_,?_⟩
  · simpa using (hs 1).pos
  · obtain ⟨U,hu,hu'⟩ := realized h
    rw [hu',trace_mul_cycle,left hu,Matrix.one_mul,Hildebrand.diag_trace,he,data41.2.1,
      Complex.ofReal_one]
  · rw [he]
    exact not_capped41
  · rw [he]
    intro hb
    linarith only [hb.2,data41.2.2]

end E19.Ordered
