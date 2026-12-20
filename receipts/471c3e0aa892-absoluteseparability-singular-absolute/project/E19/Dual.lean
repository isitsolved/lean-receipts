import E19.Target
import E19.Balanced
import E19.Boundary
import Mathlib.Topology.Order.Compact

/-!
# Separating witnesses, with a proof in both directions

A closest separable density matrix produces a Hermitian witness by a
first-variation argument. This holds for all finite local dimensions.
In dimension three by three an additional spectral formulation removes
all global unitaries from the dual question.
-/
noncomputable section
namespace E19.Dual
open Matrix Frames Filter Topology
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {X Y Z W : Joint m n}

def distance (X Y : Joint m n) : ℝ := ((Y-X)*(Y-X)).trace.re

theorem variation {a b : ℝ} (h : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ 2*t*a+t^2*b) :
    0 ≤ a := by
  by_contra! h₀
  have hb : 0 < |b|+1 := by positivity
  let t := min 1 (-a/(|b|+1))
  have ht : 0 < t := lt_min (by norm_num) (div_pos (neg_pos.mpr h₀) hb)
  have hi : t*(|b|+1) ≤ -a := (le_div_iff₀ hb).mp (min_le_right _ _)
  have hj : t*b ≤ t*(|b|+1) := mul_le_mul_of_nonneg_left
    ((le_abs_self b).trans (by linarith)) ht.le
  have hn : 2*a+t*b < 0 := by linarith only [h₀,hi,hj]
  linarith only [h t ht (min_le_left _ _),mul_neg_of_pos_of_neg ht hn]

omit [DecidableEq m] [DecidableEq n] in
theorem expand (X Y Z : Joint m n) (t : ℝ) :
    distance X ((1-t) • Y + t • Z) - distance X Y =
    2*t*((Y-X)*(Z-Y)).trace.re + t^2*distance Y Z := by
  have e : (1-t) • Y + t • Z - X = (Y-X) + t • (Z-Y) := by module
  unfold distance
  rw [e,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add]
  simp only [Matrix.mul_smul,Matrix.smul_mul,trace_add,trace_smul,Complex.add_re,
    Complex.real_smul,Complex.re_ofReal_mul,trace_mul_comm (Z-Y) (Y-X)]
  ring

omit [DecidableEq m] [DecidableEq n] in
theorem positive (hx : X.IsHermitian) (hy : Y.IsHermitian) (hne : Y ≠ X) :
    0 < distance X Y := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self (Y-X)
  have hl := Complex.le_def.mp hp.trace_nonneg
  have hn : ((Y-X)ᴴ*(Y-X)).trace.re ≠ 0 := by
    intro e
    apply hne
    apply sub_eq_zero.mp
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    exact Complex.ext e hl.2.symm
  unfold distance
  nth_rw 1 [← (hy.sub hx).eq]
  exact lt_of_le_of_ne hl.1 (Ne.symm hn)

theorem nearest (ht : X.trace = 1) :
    ∃ Y : Joint m n, Separable Y ∧ Y.trace = 1 ∧
      ∀ Z : Joint m n, Separable Z → Z.trace = 1 → 0 ≤ ((Y-X)*(Z-Y)).trace.re := by
  have hn : Nonempty (m × n) := by
    by_contra! e
    let _ := e
    simp [Matrix.trace] at ht
  obtain ⟨i,j⟩ := hn.some
  have hs : {Y : Joint m n | Separable Y ∧ Y.trace = 1}.Nonempty :=
    ⟨atom i i ⊗ₖ atom j j,separable_product (atom_pos i) (atom_pos j),
      by simp [atom,trace_kronecker]⟩
  have hc : Continuous (distance X) := by
    unfold distance
    apply Complex.continuous_re.comp
    apply Continuous.matrix_trace
    fun_prop
  obtain ⟨Y,⟨hy,hty⟩,hmin⟩ := Closed.compact.exists_isMinOn hs hc.continuousOn
  refine ⟨Y,hy,hty,?_⟩
  intro Z hz htz
  apply variation (b := distance Y Z)
  intro t hp hu
  rw [← expand,sub_nonneg]
  apply hmin
  refine ⟨(hy.scale (sub_nonneg.mpr hu)).add (hz.scale hp.le),?_⟩
  simp [trace_add,trace_smul,hty,htz,Complex.real_smul]

def witness (X Y : Joint m n) : Joint m n :=
  (Y-X) - ((Y-X)*Y).trace.re • (1 : Joint m n)

theorem pairing (X Y Z : Joint m n) (hz : Z.trace = 1) :
    (witness X Y * Z).trace.re = ((Y-X)*(Z-Y)).trace.re := by
  simp only [witness, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul,
    hz, Complex.real_smul,mul_one,Complex.sub_re,Complex.ofReal_re,Matrix.mul_sub]

theorem on_cone (h : ∀ Z : Joint m n, Separable Z → Z.trace = 1 → 0 ≤ (W*Z).trace.re)
    (hs : Separable Z) : 0 ≤ (W*Z).trace.re := by
  have ht := Complex.le_def.mp hs.pos.trace_nonneg
  have he : (Z.trace.re : ℂ) = Z.trace := Complex.ext rfl ht.2
  rcases (show 0 ≤ Z.trace.re from ht.1).eq_or_lt with hz|hz
  · have hu := hs.pos.trace_eq_zero_iff.mp (he.symm.trans (by rw [← hz,Complex.ofReal_zero]))
    simp [hu]
  have h₁ : ((Z.trace.re)⁻¹ • Z).trace = 1 := by
    rw [trace_smul,Complex.real_smul,Complex.ofReal_inv,he,inv_mul_cancel₀]
    rw [← he]
    exact Complex.ofReal_ne_zero.mpr hz.ne'
  have hh := h _ (hs.scale (inv_nonneg.mpr hz.le)) h₁
  rw [Matrix.mul_smul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul] at hh
  exact nonneg_of_mul_nonneg_right hh (inv_pos.mpr hz)

theorem separate (hx : X.IsHermitian) (ht : X.trace = 1) (hn : ¬ Separable X) :
    ∃ W : Joint m n, W.IsHermitian ∧ BlockPositive W ∧ (W*X).trace.re < 0 := by
  obtain ⟨Y,hy,hty,hmin⟩ := nearest ht
  have hne : Y ≠ X := fun he => hn (he ▸ hy)
  have hh := hy.pos.isHermitian
  refine ⟨witness X Y,?_,?_,?_⟩
  · simp only [Matrix.IsHermitian,witness,conjTranspose_sub,conjTranspose_smul,
      star_trivial,conjTranspose_one,hh.eq,hx.eq]
  · have hW (Z : Joint m n) (hs : Separable Z) (ht : Z.trace = 1) :
        0 ≤ (witness X Y*Z).trace.re := by
      rw [pairing _ _ _ ht]
      exact hmin Z hs ht
    intro A B ha hb
    exact on_cone hW (separable_product ha hb)
  · rw [pairing _ _ _ ht,← neg_sub Y X,Matrix.mul_neg,trace_neg,Complex.neg_re]
    exact neg_neg_of_pos (positive hx hh hne)

theorem iff_test (hx : X.IsHermitian) (ht : X.trace = 1) :
    Separable X ↔ ∀ W : Joint m n, W.IsHermitian → Witness.Test W → 0 ≤ (W*X).trace.re := by
  constructor
  · exact fun hs _ _ hw => (Witness.test_iff.mp hw).test hs
  · intro h
    by_contra hn
    obtain ⟨W,hW,hw,hb⟩ := separate hx ht hn
    exact hb.not_ge (h W hW (Witness.test_iff.mpr hw))

end E19.Dual

namespace E19.Dual
open Matrix Frames Rearrange
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Normalization can also be left implicit for positive inputs. -/
theorem positive_iff {X : Joint m n} (hx : X.PosSemidef) :
    Separable X ↔ ∀ W : Joint m n, W.IsHermitian → Witness.Test W → 0 ≤ (W*X).trace.re := by
  refine ⟨fun hs _ _ hw => (Witness.test_iff.mp hw).test hs,?_⟩
  intro h
  have ht := Complex.le_def.mp hx.trace_nonneg
  have he : (X.trace.re : ℂ) = X.trace := Complex.ext rfl ht.2
  rcases (show 0 ≤ X.trace.re from ht.1).eq_or_lt with hz|hz
  · rw [hx.trace_eq_zero_iff.mp (he.symm.trans (by rw [← hz,Complex.ofReal_zero]))]
    exact Separable.zero
  have h₁ : ((X.trace.re)⁻¹ • X).trace = 1 := by
    rw [trace_smul,Complex.real_smul,Complex.ofReal_inv,he,inv_mul_cancel₀]
    rw [← he]
    exact Complex.ofReal_ne_zero.mpr hz.ne'
  have hs := (iff_test (hx.smul (inv_nonneg.mpr hz.le)).isHermitian h₁).mpr (by
    intro W hW hw
    rw [Matrix.mul_smul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
    exact mul_nonneg (inv_nonneg.mpr hz.le) (h W hW hw))
  simpa only [smul_inv_smul₀ hz.ne'] using hs.scale hz.le

variable {W : Mat Sites}

/-- The eigenvalues of W in increasing order. -/
noncomputable def ascending (h : W.IsHermitian) (i : Fin 9) := -Ordered.values h.neg i

theorem monotone (h : W.IsHermitian) : Monotone (ascending h) :=
  fun _ _ hij => neg_le_neg (Ordered.descending h.neg hij)

theorem realized (h : W.IsHermitian) :
    ∃ V ∈ unitaryGroup Sites ℂ, W = V * Ordered.diag (ascending h) * Vᴴ := by
  obtain ⟨V,hv,he⟩ := Ordered.realized h.neg
  have h₁ : Ordered.diag (ascending h) = -Ordered.diag (Ordered.values h.neg) := by
    ext i j
    by_cases e : i=j <;> simp [Ordered.diag,ascending,e]
  exact ⟨V,hv,by rw [h₁,Matrix.mul_neg,Matrix.neg_mul,← he,neg_neg]⟩

variable {a : Fin 9 → ℝ}

theorem lower (h : W.IsHermitian) (ha : Antitone a)
    {U : Mat Sites} (hu : U ∈ unitaryGroup Sites ℂ) :
    cost a (ascending h) ≤ (W*(U*Ordered.diag a*Uᴴ)).trace.re := by
  obtain ⟨V,hv,he⟩ := realized h
  have e : Vᴴ*(U*Ordered.diag a*Uᴴ)*V = Vᴴ*U*Ordered.diag a*(Vᴴ*U)ᴴ := by
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  conv_rhs => rw [he,Hildebrand.rotate_trace,e,trace_mixed,Complex.ofReal_re]
  exact minimum ha (monotone h) (mul_mem (adj hv) hu)

theorem upper (hs : ASep (Ordered.diag a)) (h : W.IsHermitian) (hw : Witness.Test W) :
    0 ≤ cost a (ascending h) := by
  obtain ⟨V,hv,he⟩ := realized h
  have hh := (Witness.test_iff.mp hw).test (hs ⟨V,hv⟩)
  change 0 ≤ (W*(V*Ordered.diag a*Vᴴ)).trace.re at hh
  rwa [he,Hildebrand.rotate_trace,Hildebrand.inverse hv,trace_ordered,Complex.ofReal_re] at hh

theorem spectral (hd : Antitone a) (ha : 0 ≤ a 8) :
    ASep (Ordered.diag a) ↔ ∀ (W : Mat Sites) (h : W.IsHermitian),
      Witness.Test W → 0 ≤ cost a (ascending h) := by
  refine ⟨fun hs _ h hw => upper hs h hw,?_⟩
  intro h U
  have hp : (Ordered.diag a).PosSemidef := Matrix.PosSemidef.diagonal fun i =>
    Complex.zero_le_real.mpr (ha.trans (hd (show Ordered.index i ≤ 8 by omega)))
  apply (positive_iff (hp.mul_mul_conjTranspose_same U.val)).mpr
  intro W hW hw
  exact (h W hW hw).trans (lower hW hd U.property)

def Problem : Prop :=
  ∀ (W : Mat Sites) (h : W.IsHermitian), Witness.Test W →
    ∀ q : Fin 9 → ℕ, StrictAnti q → 1 < q 8 →
      Decide.appt (fun i => (Lattice.down q i : ℚ)) = true →
      0 ≤ cost (Lattice.reals q) (ascending h)

/-- No quantification over global unitaries appears in the right-hand side. -/
theorem equivalent : Question Three Three ↔ Problem := by
  rw [Lattice.equivalent]
  have e {q : Fin 9 → ℕ} (hd : StrictAnti q) :=
    spectral (a := Lattice.reals q) (fun _ _ hij => Nat.cast_le.mpr (hd.antitone hij))
      (Nat.cast_nonneg _)
  exact ⟨fun h W hW hw q hd hq ht => (e hd).mp (h q hd hq ht) W hW hw,
    fun h q hd hq ht => (e hd).mpr (fun W hW hw => h W hW hw q hd hq ht)⟩

end E19.Dual

/-!
## The exact obstruction for the two-weight family
-/
namespace E19.Dual
open Matrix Frames Rearrange Ordered
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker
variable {x y : Sites → ℂ} {s t : ℝ} {W : Mat Sites}

noncomputable def two (s t : ℝ) (i : Fin 9) := 1+Redistribute.pair 0 1 s t i

theorem two_sorted (ht : 0 ≤ t) (hst : t ≤ s) : Antitone (two s t) := by
  apply Fin.antitone_iff_succ_le.mpr
  intro i
  fin_cases i <;> simp +decide [two,Redistribute.pair] <;> assumption

theorem two_diag (s t : ℝ) :
    Ordered.diag (two s t) = 1 + spikes (dir 0) (dir 1) s t := by
  rw [← pair_diag]
  ext i j
  by_cases h : i=j <;> simp [Ordered.diag,two,h]

theorem sum_ascending (h : W.IsHermitian) : ∑ i, ascending h i = W.trace.re := by
  obtain ⟨V,hv,he⟩ := realized h
  conv_rhs => rw [he,trace_mul_cycle,left hv,Matrix.one_mul,Hildebrand.diag_trace,Complex.ofReal_re]

theorem cost_two (h : W.IsHermitian) (s t : ℝ) :
    cost (two s t) (ascending h) = W.trace.re+s*ascending h 0+t*ascending h 1 := by
  rw [← sum_ascending h]
  simp [cost,two,Redistribute.pair,add_mul,ite_mul,Finset.sum_add_distrib,add_assoc]

theorem move {z w : Sites → ℂ} (h : OrthoPair x y) (h' : OrthoPair z w)
    (hs : ASep (state x y s t)) : ASep (state z w s t) := by
  obtain ⟨U,hu,hx,hy⟩ := Test.transport h h'
  have ha := hs.conjugate hu
  rwa [state_action _ _ _ _ hu,hx,hy] at ha

theorem as_diag (h : OrthoPair x y) (ht : 0 ≤ t) (hst : t ≤ s) :
    ASep (state x y s t) ↔ ASep (Ordered.diag (two s t)) := by
  have hs := ht.trans hst
  have hn : 0 < 9+s+t := by positivity
  have h' := dir_pair (show (0 : Fin 9) ≠ 1 by decide)
  rw [two_diag]
  constructor
  · intro ha
    have hb := (move h h' ha).scale hn.le
    rwa [state,smul_inv_smul₀ hn.ne'] at hb
  · intro ha
    exact move h' h (ha.scale (inv_nonneg.mpr hn.le))

theorem two_iff (h : OrthoPair x y) (ht : 0 ≤ t) (hst : t ≤ s) :
    ASep (state x y s t) ↔ ∀ (W : Mat Sites) (hW : W.IsHermitian), Witness.Test W →
      0 ≤ W.trace.re+s*ascending hW 0+t*ascending hW 1 := by
  simp only [as_diag h ht hst,spectral (two_sorted ht hst)
    (by simp +decide [two,Redistribute.pair]),cost_two]

theorem edge_iff (h : OrthoPair x y) :
    ASep (state x y (8/5) (6/5)) ↔
    ∀ (W : Mat Sites) (hW : W.IsHermitian), Witness.Test W →
      0 ≤ 5*W.trace.re+8*ascending hW 0+6*ascending hW 1 := by
  rw [two_iff h (by norm_num) (by norm_num)]
  constructor
  · intro f W hW hw
    linarith only [f W hW hw]
  · intro f W hW hw
    linarith only [f W hW hw]

theorem trace_pos (hw : Witness.Test W) : 0 ≤ W.trace.re := by
  simpa using (Witness.test_iff.mp hw).test separable_one

theorem polar {a b r : ℝ} (hab : a ≤ b) (hr : 0 ≤ r) :
    (∀ s t : ℝ, 0 ≤ t → t ≤ s → s^2+t^2 ≤ 4 → 0 ≤ r+s*a+t*b) ↔
      4*((max (-a) 0)^2+(max (-b) 0)^2) ≤ r^2 := by
  let u := max (-a) 0
  let v := max (-b) 0
  let d := Real.sqrt (u^2+v^2)
  have hu : 0 ≤ u := le_max_right _ _
  have hv : 0 ≤ v := le_max_right _ _
  have hvu : v ≤ u := max_le_max (neg_le_neg hab) le_rfl
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have he : d^2=u^2+v^2 := Real.sq_sqrt (by positivity)
  change _ ↔ 4*(u^2+v^2) ≤ r^2
  constructor
  · intro h
    rcases hd.eq_or_lt with h₀|h₀
    · rw [← he,← h₀]
      simpa using sq_nonneg r
    have h₁ : (2*u/d)^2+(2*v/d)^2 ≤ 4 := by
      rw [div_pow,div_pow,← add_div,div_le_iff₀ (by positivity)]
      linarith only [he]
    have h₂ := h (2*u/d) (2*v/d) (by positivity)
      (by apply div_le_div_of_nonneg_right _ hd; linarith) h₁
    have h₃ := mul_nonneg h₂ hd
    rw [add_mul,add_mul,mul_right_comm (2*u/d) a,mul_right_comm (2*v/d) b,
      div_mul_cancel₀ _ h₀.ne',div_mul_cancel₀ _ h₀.ne'] at h₃
    have h₄ (x : ℝ) : max (-x) 0*x = -(max (-x) 0)^2 := by
      rcases le_total (-x) 0 with ht|ht
      · rw [max_eq_right ht]; ring
      · rw [max_eq_left ht]; ring
    have h₅ : 2*d ≤ r := by
      apply le_of_mul_le_mul_right _ h₀
      linarith only [he,h₃,show u*a= -u^2 from h₄ a,show v*b= -v^2 from h₄ b]
    linarith only [he,pow_le_pow_left₀ (by positivity) h₅ 2]
  · intro h s t ht hst hst'
    have hs := ht.trans hst
    have h₁ : s*u+t*v ≤ r := by
      apply le_of_sq_le_sq _ hr
      linarith only [h,sq_nonneg (s*v-t*u),mul_le_mul_of_nonneg_right hst'
        (show 0 ≤ u^2+v^2 by positivity)]
    linarith only [h₁,mul_le_mul_of_nonneg_left (show -a ≤ u from le_max_left _ _) hs,
      mul_le_mul_of_nonneg_left (show -b ≤ v from le_max_left _ _) ht]

def Disk : Prop := ∀ (x y : Sites → ℂ), OrthoPair x y → ∀ s t : ℝ, 0 ≤ t → t ≤ s →
  (APPT (state x y s t) ↔ ASep (state x y s t))

theorem disk_iff : Disk ↔ ∀ (W : Mat Sites) (h : W.IsHermitian), Witness.Test W →
    4*((max (-ascending h 0) 0)^2+(max (-ascending h 1) 0)^2) ≤ W.trace.re^2 := by
  constructor
  · intro h W hW hw
    apply (polar (monotone hW (by decide : (0 : Fin 9) ≤ 1)) (trace_pos hw)).mp
    intro s t ht hst hr
    have hxy := dir_pair (show (0 : Fin 9) ≠ 1 by decide)
    have ha := (appt_iff hxy (ht.trans hst) ht).mpr hr
    exact (two_iff hxy ht hst).mp ((h _ _ hxy s t ht hst).mp ha) W hW hw
  · intro h x y hxy s t ht hst
    refine ⟨fun ha => (two_iff hxy ht hst).mpr ?_,E19.necessary⟩
    intro W hW hw
    apply (polar (monotone hW (by decide : (0 : Fin 9) ≤ 1)) (trace_pos hw)).mpr
      (h W hW hw) s t ht hst
    exact (appt_iff hxy (ht.trans hst) ht).mp ha

end E19.Dual

namespace E19.Dual
open Matrix Frames
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

theorem approximate {W : Mat Sites} (h : W.IsHermitian) (hw : Witness.Test W) :
    4*((max (-ascending h 0) 0)^2+(max (-ascending h 1) 0)^2) ≤
      (1+Certificate.slope^2)*W.trace.re^2 := by
  let c := Real.sqrt (1+Certificate.slope^2)
  have hc : 0 < c := by unfold c; positivity
  have he : c^2=1+Certificate.slope^2 := Real.sq_sqrt (by positivity)
  have htr := trace_pos hw
  rw [← he,← mul_pow]
  apply (polar (monotone h (by decide : (0 : Fin 9) ≤ 1)) (mul_nonneg hc.le htr)).mp
  intro s t ht hst hr
  have hxy := Ordered.dir_pair (show (0:Fin 9) ≠ 1 by decide)
  have ht' := div_nonneg ht hc.le
  have hst' := div_le_div_of_nonneg_right hst hc.le
  have hh : (1+Certificate.slope^2)*((s/c)^2+(t/c)^2) ≤ 4 := by
    rw [← he,div_pow,div_pow,← add_div,mul_div_cancel₀ _ (by positivity : c^2 ≠ 0)]
    exact hr
  have he' := (two_iff hxy ht' hst').mp (Ordered.uniform_disk hxy ht' hst' hh) W h hw
  have hf := mul_nonneg he' hc.le
  rw [add_mul,add_mul,mul_right_comm (s/c) _ c,mul_right_comm (t/c) _ c,
    div_mul_cancel₀ _ hc.ne',div_mul_cancel₀ _ hc.ne',mul_comm W.trace.re] at hf
  exact hf

end E19.Dual

/-!
## Which witness eigendirections could violate the two-weight inequality?

For an ascending orthonormal eigenbasis, its first vector must have a
nonsingular three-by-three coefficient matrix. This statement applies to
every such eigenbasis, including in the presence of degeneracies.
-/
namespace E19.Dual
open Matrix Frames Rearrange Ordered Factors
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

variable {W V : Mat Sites}

theorem singular_leader (h : W.IsHermitian) (hw : Witness.Test W)
    (hv : V ∈ unitaryGroup Sites ℂ) (he : W = V * Ordered.diag (ascending h) * Vᴴ)
    (hz : (shape (V *ᵥ dir 0)).det = 0) :
    4*((max (-ascending h 0) 0)^2+(max (-ascending h 1) 0)^2) ≤ W.trace.re^2 := by
  apply (polar (monotone h (by decide : (0 : Fin 9) ≤ 1)) (trace_pos hw)).mp
  intro s t ht hst hd
  have hxy := (dir_pair (show (0 : Fin 9) ≠ 1 by decide)).map hv
  have hs : Separable (V * Ordered.diag (two s t) * Vᴴ) := by
    rw [two_diag,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,right hv,spikes_action]
    exact Boundary.leading_identity hxy ht hst hz hd
  have hh := (Witness.test_iff.mp hw).test hs
  rw [← cost_two]
  rwa [he,Hildebrand.rotate_trace,Hildebrand.inverse hv,trace_ordered,Complex.ofReal_re] at hh

theorem full_rank_needed (h : W.IsHermitian) (hw : Witness.Test W)
    (hbad : W.trace.re^2 < 4*((max (-ascending h 0) 0)^2+(max (-ascending h 1) 0)^2))
    (hv : V ∈ unitaryGroup Sites ℂ) (he : W = V * Ordered.diag (ascending h) * Vᴴ) :
    (shape (V *ᵥ dir 0)).det ≠ 0 :=
  fun hz => (not_le_of_gt hbad) (singular_leader h hw hv he hz)

end E19.Dual
