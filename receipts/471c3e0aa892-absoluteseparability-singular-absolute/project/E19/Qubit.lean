import E19.Cone
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Two-qubit PPT criterion

Adapted from PPTFaces, PPTPerturbation, PPTProduct, PPTSplit and TwoQubitPPT.
This local version uses `E19.pt` and `E19.Separable`
directly, so that the dependency can be replayed within this package.
-/

/-!
# Moving to lower-rank faces of the two-qubit PPT cone

Perturb both positive matrices along a single traceless Hermitian direction.
Work over the complex numbers until the final symmetrization. The direction
may be followed up to an endpoint on either side, where a kernel must grow.
-/
namespace E19.Qubit
open Matrix Module Set Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
noncomputable section
abbrev Idx := Fin 2 × Fin 2
abbrev Pair := Joint (Fin 2) (Fin 2)
abbrev Vec := Idx → ℂ
def nullSp (X : Pair) := LinearMap.ker (Matrix.toLin' X)
def dimNull (X : Pair) := finrank ℂ (nullSp X)

theorem rank_null (X : Pair) :
    finrank ℂ (LinearMap.range (Matrix.toLin' X)) + dimNull X = 4 := by
  unfold dimNull nullSp
  rw [LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi]
  simp

@[simp] theorem pt_pt (X : Pair) : pt (pt X) = X := rfl
@[simp] theorem pt_add (X Y : Pair) : pt (X+Y) = pt X+pt Y := rfl
@[simp] theorem pt_neg (X : Pair) : pt (-X) = -pt X := rfl
@[simp] theorem pt_smul (r : ℝ) (X : Pair) : pt (r • X) = r • pt X := rfl
@[simp] theorem pt_smul' (r : ℂ) (X : Pair) : pt (r • X) = r • pt X := rfl
@[simp] theorem pt_adjoint (X : Pair) : pt Xᴴ = (pt X)ᴴ := rfl

def Both (X : Pair) : Prop := X.PosSemidef ∧ (pt X).PosSemidef
def Supported (X Y : Pair) : Prop := ∃ C : Pair, C.IsHermitian ∧ Y = X*C*X

variable {X Y : Pair}

theorem Supported.neg (h : Supported X Y) : Supported X (-Y) := by
  obtain ⟨C,hC,rfl⟩ := h
  exact ⟨-C,hC.neg,by simp⟩

theorem Supported.extend (h : Supported X Y) (t : ℝ) :
    nullSp X ≤ nullSp (X+t • Y) := by
  obtain ⟨C,_,rfl⟩ := h
  intro v hv
  change X *ᵥ v = 0 at hv
  change (X + t • (X*C*X)) *ᵥ v = 0
  rw [add_mulVec,smul_mulVec,← mulVec_mulVec,hv,mulVec_zero,smul_zero,add_zero]

theorem Supported.persist (h : Supported X Y) (t : ℝ)
    (hX : X.IsHermitian) (hZ : (X+t • Y).IsHermitian)
    (same : dimNull X = dimNull (X+t • Y)) : Supported (X+t • Y) Y := by
  have he := Submodule.eq_of_le_of_finrank_eq (h.extend t) same
  obtain ⟨C,hC,rfl⟩ := h
  let A : Pair := 1 + t • (C * X)
  let Z := X + t • (X*C*X)
  have eq : X*A = Z := by simp [A,Z,Matrix.mul_add,Matrix.mul_assoc]
  have ha : IsUnit A := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    change Function.Injective (Matrix.toLin' A)
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    change A *ᵥ v = 0 at hv
    have hv' : v ∈ nullSp Z := by
      change Z *ᵥ v = 0
      rw [← eq,← mulVec_mulVec,hv,mulVec_zero]
    rw [← show nullSp X = nullSp Z from he] at hv'
    change X *ᵥ v = 0 at hv'
    unfold A at hv
    rw [add_mulVec,one_mulVec,smul_mulVec,← mulVec_mulVec,hv',mulVec_zero,smul_zero,add_zero] at hv
    exact hv
  have hz : Z*A⁻¹ = X := by
    rw [← eq, Matrix.mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).mp ha)]
  have hz' := congrArg Matrix.conjTranspose hz
  change Z.IsHermitian at hZ
  rw [conjTranspose_mul,hZ.eq,hX.eq] at hz'
  refine ⟨A⁻¹*C*(A⁻¹)ᴴ, ?_, ?_⟩
  · unfold Matrix.IsHermitian
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hC.eq,Matrix.mul_assoc]
  · change X*C*X = Z*(A⁻¹*C*(A⁻¹)ᴴ)*Z
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hz, Matrix.mul_assoc (X*C), hz']

theorem small_step {C : Pair} (hC : C.IsHermitian) :
    ∀ᶠ t : ℝ in 𝓝 0, (1 + t • C).PosSemidef := by
  have hc : Continuous (fun t : ℝ => ‖-(t • C)‖) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
    (show ‖-((0:ℝ) • C)‖ < 1 by simp))] with t ht
  have hs : IsSelfAdjoint (-(t • C)) :=
    Matrix.isHermitian_iff_isSelfAdjoint.mp (hC.smul (show IsSelfAdjoint t from star_trivial t)).neg
  have h := hs.le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one] at h
  have he : -(t • C) ≤ (1:Pair) :=
    h.trans (by
      have hj : (0:Pair) ≤ 1 := Matrix.PosSemidef.one.nonneg
      simpa using smul_le_smul_of_nonneg_right (show ‖-(t • C)‖ ≤ 1 from le_of_lt ht) hj)
  exact Matrix.nonneg_iff_posSemidef.mp (by simpa [add_comm] using sub_nonneg.mpr he)

theorem Supported.step (h : Supported X Y) (hx : X.PosSemidef) :
    ∀ᶠ t : ℝ in 𝓝 0, (X + t • Y).PosSemidef := by
  obtain ⟨C,hC,rfl⟩ := h
  obtain ⟨B,hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx.nonneg
  rw [Matrix.star_eq_conjTranspose] at hb
  have he : (B*C*Bᴴ).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hC.eq,Matrix.mul_assoc]
  filter_upwards [small_step he] with t ht
  have hw := ht.conjTranspose_mul_mul_same B
  rw [hb]
  simpa only [Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_assoc] using hw

def complexity (X : Pair) := 8 - (dimNull X + dimNull (pt X))

theorem common_step (hx : Both X) (hu : Supported X Y) (hv : Supported (pt X) (pt Y)) :
    ∃ t : ℝ, 0 < t ∧ Both (X+t • Y) := by
  have hw : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,h,k⟩ := (hw.and (((hu.step hx.1).and (hv.step hx.2)).filter_mono
    nhdsWithin_le_nhds)).exists
  exact ⟨t,ht,h,k⟩

theorem end_step (hx : Both X) (hu : Supported X Y) (hv : Supported (pt X) (pt Y))
    (hy : Y ≠ 0) (htr : Y.trace = 0) :
    ∃ t : ℝ, 0 < t ∧ Both (X+t • Y) ∧ complexity (X+t • Y) < complexity X := by
  let S := {t : ℝ | Both (X + t • Y)}
  have hc : IsClosed S := by
    change IsClosed ({t : ℝ | (X+t • Y).PosSemidef} ∩
      {t : ℝ | (pt X + t • pt Y).PosSemidef})
    simp_rw [← Matrix.nonneg_iff_posSemidef]
    exact (isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le continuous_const (by fun_prop))
  have hb : BddAbove S := by
    have hn : Y ∈ (Ici (0:Pair))ᶜ := fun h => hy ((LE.le.posSemidef h).trace_eq_zero_iff.mp htr)
    have ht : Tendsto (fun r : ℝ => r⁻¹ • X + Y) atTop (𝓝 Y) := by
      simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const X).add_const Y
    obtain ⟨a,ha⟩ := eventually_atTop.mp
      ((eventually_gt_atTop (0:ℝ)).and (ht.eventually (isClosed_Ici.isOpen_compl.mem_nhds hn)))
    refine ⟨a, fun t h => le_of_not_gt fun hlt => ?_⟩
    obtain ⟨ht,hn'⟩ := ha t hlt.le
    have hn'' := h.1.smul (inv_nonneg.mpr ht.le)
    rw [smul_add,inv_smul_smul₀ ht.ne'] at hn''
    exact hn' hn''.nonneg
  obtain ⟨t,ht,hmem⟩ := common_step hx hu hv
  let r := sSup S
  have hz : Both (X+r • Y) := hc.csSup_mem ⟨t,hmem⟩ hb
  refine ⟨r,ht.trans_le (le_csSup hb hmem),hz,?_⟩
  have h₁ : dimNull X ≤ dimNull (X+r • Y) := Submodule.finrank_mono (hu.extend r)
  have h₂ : dimNull (pt X) ≤ dimNull (pt (X+r • Y)) := Submodule.finrank_mono (hv.extend r)
  by_contra! hbad
  unfold complexity at hbad
  have h₃ := rank_null (X+r • Y)
  have h₄ := rank_null (pt (X+r • Y))
  have a := hu.persist r hx.1.isHermitian hz.1.isHermitian (by omega)
  have b := hv.persist r hx.2.isHermitian hz.2.isHermitian
    (show dimNull (pt X) = dimNull (pt (X+r • Y)) by omega)
  obtain ⟨u,hu',hw⟩ := common_step hz a b
  have hr : r+u ∈ S := by
    change Both (X+(r+u) • Y)
    rwa [add_smul,← add_assoc]
  exact (lt_add_of_pos_right r hu').not_ge (le_csSup hb hr)

end
end E19.Qubit

/-!
# A common direction when both ranks are at least three

Two three-dimensional compressions provide eighteen complex parameters.
Matching their images under partial transposition and fixing the trace
cost at most seventeen linear constraints.
-/
namespace E19.Qubit
open Matrix Module
open scoped ComplexOrder MatrixOrder Kronecker
noncomputable section
abbrev Col := Matrix Idx (Fin 3) ℂ
abbrev Tri := Matrix (Fin 3) (Fin 3) ℂ

theorem columns {X : Pair} (h : dimNull X ≤ 1) :
    ∃ (B : Col) (L : Matrix (Fin 3) Idx ℂ), L*(X*B) = 1 := by
  have hd : 3 ≤ finrank ℂ (LinearMap.range (Matrix.toLin' X)) := by
    have := rank_null X
    omega
  obtain ⟨f,hf⟩ := exists_linearIndependent_of_le_finrank hd
  choose v hv using fun i => (f i).property
  let B : Col := Matrix.of fun i j => v j i
  have hc : (X * B).col = (LinearMap.range (Matrix.toLin' X)).subtype ∘ f := by
    funext j
    exact hv j
  have hi : Function.Injective (Matrix.toLin' (X*B)) := by
    change Function.Injective (X*B).mulVec
    rw [Matrix.mulVec_injective_iff,hc]
    exact hf.map' _ (Submodule.ker_subtype _)
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨B,Matrix.toLin'.symm L,Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_mul,LinearEquiv.apply_symm_apply,Matrix.toLin'_one,hL]

def lift (A : Col) (U : Tri) : Pair := A * U * Aᴴ

theorem lift_zero {A : Col} {L : Matrix (Fin 3) Idx ℂ} (h : L*A = 1)
    {U : Tri} (hu : lift A U = 0) : U = 0 := by
  have he := congrArg (fun T : Pair => L*T*Lᴴ) hu
  have ht : Aᴴ * Lᴴ = 1 := by rw [← conjTranspose_mul,h,conjTranspose_one]
  dsimp only [lift] at he
  rwa [← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.one_mul,Matrix.mul_assoc,
    ht,Matrix.mul_one,Matrix.mul_zero,Matrix.zero_mul] at he

def constraints (A B : Col) : (Tri × Tri) →ₗ[ℂ] (Pair × ℂ) where
  toFun U := (pt (lift A U.1) - lift B U.2, (lift A U.1).trace)
  map_add' U V := by
    simp only [Prod.fst_add,Prod.snd_add,lift,Matrix.mul_add,Matrix.add_mul,pt_add,trace_add]
    exact Prod.ext (by dsimp; abel) rfl
  map_smul' c U := by
    simp [lift,Matrix.mul_smul,Matrix.smul_mul,smul_sub]

theorem nontrivial (A B : Col) :
    ∃ U : Tri × Tri, U ≠ 0 ∧ pt (lift A U.1) = lift B U.2 ∧ (lift A U.1).trace = 0 := by
  have hn : LinearMap.ker (constraints A B) ≠ ⊥ := by
    intro h
    have hw := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
    norm_num [finrank_prod,finrank_matrix,Tri,Pair,Idx] at hw
  obtain ⟨U,hu,hn'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  change (pt (lift A U.1) - lift B U.2, (lift A U.1).trace) = (0,0) at hu
  exact ⟨U, hn',sub_eq_zero.mp (congrArg Prod.fst hu),congrArg Prod.snd hu⟩

def herm (c : ℂ) (X : Pair) := c • X + (c • X)ᴴ

theorem herm_nonzero {Y : Pair} (hy : Y ≠ 0) : ∃ c, herm c Y ≠ 0 := by
  by_contra! h
  have he : Yᴴ = -Y := eq_neg_of_add_eq_zero_left (by simpa [herm,add_comm] using h 1)
  have hi := h Complex.I
  rw [herm,conjTranspose_smul,he,Complex.star_def,Complex.conj_I,neg_smul,smul_neg,
    neg_neg,← add_smul] at hi
  exact (smul_ne_zero (by intro h'; have := congrArg Complex.im h'; simp at this) hy) hi

theorem support_lift {X : Pair} (hx : X.IsHermitian) (c : ℂ) (B : Col) (U : Tri) :
    Supported X (herm c (lift (X*B) U)) := by
  let T := c • (B*U*Bᴴ)
  have he : c • lift (X*B) U = X*T*X := by
    simp only [T,lift,conjTranspose_mul,hx.eq,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
  refine ⟨T+Tᴴ,by simp [Matrix.IsHermitian,add_comm],?_⟩
  rw [herm,he,conjTranspose_mul,conjTranspose_mul,hx.eq,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_assoc X Tᴴ X]

theorem direction {X : Pair} (hx : Both X) (h : dimNull X ≤ 1) (g : dimNull (pt X) ≤ 1) :
    ∃ Y : Pair, Y ≠ 0 ∧ Y.trace = 0 ∧ Supported X Y ∧ Supported (pt X) (pt Y) := by
  obtain ⟨A,L,ha⟩ := columns h
  obtain ⟨B,M,hb⟩ := columns g
  obtain ⟨U,hu,he,ht⟩ := nontrivial (X*A) (pt X*B)
  have hn : lift (X*A) U.1 ≠ 0 := by
    intro hz
    have hy : lift (pt X*B) U.2 = 0 := by rw [← he,hz]; rfl
    exact hu (Prod.ext (lift_zero ha hz) (lift_zero hb hy))
  obtain ⟨c,hc⟩ := herm_nonzero hn
  refine ⟨_,hc,?_,support_lift hx.1.isHermitian c A U.1,?_⟩
  · simp [herm,trace_conjTranspose,ht]
  · rw [herm,pt_add,pt_adjoint,pt_smul',he]
    exact support_lift hx.2.isHermitian c B U.2

end
end E19.Qubit

/-! Every two-dimensional complex subspace of two qubits contains a
nonzero product vector. Applying an invertible local change of basis
takes such a kernel vector to the first coordinate. -/
namespace E19.Qubit
open Matrix Module
open scoped ComplexOrder MatrixOrder Kronecker
noncomputable section
abbrev QVec := Fin 2 → ℂ
abbrev QMat := Matrix (Fin 2) (Fin 2) ℂ
def tensor (a b : QVec) : Vec := fun i => a i.1 * b i.2
def minor (x : Vec) := x (0,0)*x (1,1) - x (0,1)*x (1,0)

theorem minor_zero {x : Vec} (hx : x ≠ 0) (hd : minor x = 0) :
    ∃ a b, a ≠ 0 ∧ b ≠ 0 ∧ x = tensor a b := by
  obtain ⟨⟨i,j⟩,h⟩ := Function.ne_iff.mp hx
  change x (i,j) ≠ 0 at h
  refine ⟨fun k => x (k,j),fun l => x (i,l)/x (i,j),
    fun e => h (congrFun e i),fun e => (div_ne_zero h h) (congrFun e j),?_⟩
  funext ⟨k,l⟩
  change x (k,l) = x (k,j)*(x (i,l)/x (i,j))
  rw [← mul_div_assoc,eq_div_iff h]
  unfold minor at hd
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [Fin.zero_eta,Fin.mk_one] at * <;> first | ring1 | (linear_combination hd) | (linear_combination -hd)

theorem pencil (x y : Vec) (hy : minor y ≠ 0) :
    ∃ z : ℂ, minor (x + z • y) = 0 := by
  let b := x (0,0)*y (1,1)+x (1,1)*y (0,0)-x (0,1)*y (1,0)-x (1,0)*y (0,1)
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (b^2-4*minor y*minor x) (n := 2) (by decide)
  have e (z : ℂ) : minor (x + z • y) = minor y * z^2 + b*z + minor x := by
    simp only [minor,Pi.add_apply,Pi.smul_apply,smul_eq_mul,b]
    ring
  refine ⟨(-b+u)/(2*minor y),?_⟩
  rw [e]
  field_simp
  linear_combination hu

theorem kernel_product {X : Pair} (h : 2 ≤ dimNull X) :
    ∃ a b, a ≠ 0 ∧ b ≠ 0 ∧ X *ᵥ tensor a b = 0 := by
  obtain ⟨f,hf⟩ := exists_linearIndependent_of_le_finrank h
  have hi := hf.map' (nullSp X).subtype (Submodule.ker_subtype _)
  let x : Vec := (f 0).val
  let y : Vec := (f 1).val
  have hx : x ∈ nullSp X := (f 0).property
  have hy : y ∈ nullSp X := (f 1).property
  suffices ∃ v ∈ nullSp X, v ≠ 0 ∧ minor v = 0 by
    obtain ⟨v,hv,hv',he⟩ := this
    obtain ⟨a,b,ha,hb,rfl⟩ := minor_zero hv' he
    exact ⟨a,b,ha,hb,hv⟩
  by_cases hd : minor y = 0
  · exact ⟨y,hy,hi.ne_zero 1,hd⟩
  obtain ⟨z,hz⟩ := pencil x y hd
  refine ⟨_, (nullSp X).add_mem hx ((nullSp X).smul_mem z hy),?_,hz⟩
  intro e
  let w : Fin 2 → ℂ := ![1,z]
  have ez : ∑ i, w i • ((nullSp X).subtype ∘ f) i = 0 := by
    simpa [Fin.sum_univ_two,w,x,y] using e
  have h1 := Fintype.linearIndependent_iff.mp hi w ez 0
  exact one_ne_zero h1

def frame (x : QVec) : QMat := !![x 0, -star (x 1); x 1, star (x 0)]

theorem frame_unit {x : QVec} (hx : x ≠ 0) : IsUnit (frame x).det := by
  have h : 0 < Complex.normSq (x 0) + Complex.normSq (x 1) := by
    by_cases h0 : x 0 = 0
    · have h1 : x 1 ≠ 0 := fun e => hx (by ext i; fin_cases i <;> simp [h0,e])
      exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr h1)
    · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h0) (Complex.normSq_nonneg _)
  have he : (frame x).det = ((Complex.normSq (x 0) + Complex.normSq (x 1) : ℝ) : ℂ) := by
    simp [frame,Matrix.det_fin_two,Complex.normSq_eq_conj_mul_self]
    ring
  rw [he,isUnit_iff_ne_zero,Complex.ofReal_ne_zero]
  exact h.ne'

end
end E19.Qubit

/-! A product in the kernel forces a two-block decomposition. -/
namespace E19.Qubit
open Matrix Module
open scoped ComplexOrder MatrixOrder Kronecker
noncomputable section

theorem change_basis (X : Pair) (A B : QMat) :
    pt ((A ⊗ₖ B)ᴴ * X * (A ⊗ₖ B)) =
    (A ⊗ₖ Bᴴᵀ)ᴴ * pt X * (A ⊗ₖ Bᴴᵀ) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [pt,Matrix.of_apply,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,
    Matrix.transpose_apply,kroneckerMap_apply,star_mul,star_star,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => by ring

theorem zero_column {X : Pair} (h : X.PosSemidef) {p : Idx} (he : X p p = 0)
    (i : Idx) : X i p = 0 := by
  have hh := (h.dotProduct_mulVec_zero_iff (Pi.single p 1)).mp (by
    rw [Pi.star_single,star_one,single_dotProduct,Matrix.mulVec_single_one,Matrix.col_apply,he,mul_zero])
  rw [Matrix.mulVec_single_one] at hh
  exact congrFun hh i

theorem zero_row {X : Pair} (h : X.PosSemidef) {p : Idx} (he : X p p = 0)
    (i : Idx) : X p i = 0 := by
  exact (congrArg (fun M : Pair => M p i) h.isHermitian.eq.symm).trans
    (by simp [zero_column h he])

def pin : QMat := diagonal fun i => if i = 1 then 1 else 0

theorem pin_positive : pin.PosSemidef := by
  rw [pin,posSemidef_diagonal_iff]
  intro i
  split <;> simp

theorem left_slice {X : Pair} (hx : X.PosSemidef)
    (h : ∀ i : Idx, i.1 = 0 → ∀ j, X i j = 0) : Separable X := by
  have he : X = pin ⊗ₖ (X.submatrix (fun i => (1,i)) (fun i => (1,i))) := by
    ext ⟨i,k⟩ ⟨j,l⟩
    have hh : X (1,k) (0,l) = 0 := zero_column hx (h (0,l) rfl _) _
    fin_cases i <;> fin_cases j <;> simp [pin,hh,h (0,k) rfl]
  rw [he]
  exact separable_product pin_positive (hx.submatrix _)

theorem right_slice {X : Pair} (hx : X.PosSemidef)
    (h : ∀ i : Idx, i.2 = 0 → ∀ j, X i j = 0) : Separable X := by
  have he : X = (X.submatrix (fun i => (i,1)) (fun i => (i,1))) ⊗ₖ pin := by
    ext ⟨k,i⟩ ⟨l,j⟩
    have hh : X (k,1) (l,0) = 0 := zero_column hx (h (l,0) rfl _) _
    fin_cases i <;> fin_cases j <;> simp [pin,hh,h (k,0) rfl]
  rw [he]
  exact separable_product (hx.submatrix _) pin_positive

def eliminate (X : Pair) (p : Idx) : Pair :=
  Matrix.of fun i j => if j = p then X i p / X p p else 0

theorem row_elim (X : Pair) (p i j : Idx) :
    (eliminate X p * X) i j = X i p / X p p * X p j := by
  simp [eliminate,Matrix.mul_apply,ite_mul]

theorem split {X : Pair} (hx : X.PosSemidef) (p : Idx) :
    X = (1-eliminate X p)*X*(1-eliminate X p)ᴴ + eliminate X p*X*(eliminate X p)ᴴ := by
  let T := eliminate X p
  have he (i : Idx) : ((1-T)*X) i p = 0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_apply,row_elim]
    by_cases h : X p p = 0
    · simp [zero_column hx h i,h]
    · rw [div_mul_cancel₀ _ h,sub_self]
  have hz : (1-T)*X*Tᴴ = 0 := by
    ext i j
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun a _ => by
      by_cases h : a = p
      · rw [h,he,zero_mul]
      · simp [T,eliminate,h]
  have hz' := congrArg Matrix.conjTranspose hz
  rw [conjTranspose_zero,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose,hx.isHermitian.eq,← Matrix.mul_assoc] at hz'
  have hz₁ : (1-T)*X*(1-T)ᴴ = (1-T)*X := by
    rw [conjTranspose_sub,conjTranspose_one,Matrix.mul_sub,hz,Matrix.mul_one,sub_zero]
  have hz₂ : T*X*Tᴴ = T*X := by
    rw [conjTranspose_sub,conjTranspose_one,Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at hz'
    exact hz'.symm
  change X = (1-T)*X*(1-T)ᴴ+T*X*Tᴴ
  rw [hz₁,hz₂,← Matrix.add_mul,sub_add_cancel,Matrix.one_mul]

theorem corner {X : Pair} (h : Both X) (he : X (0,0) (0,0) = 0) : Separable X := by
  let p : Idx := (0,1)
  have hc : X (1,0) (0,1) = 0 := zero_column h.2 (p := (0,0)) he (1,1)
  rw [split h.1 p]
  refine (left_slice (h.1.mul_mul_conjTranspose_same _) ?_).add
    (right_slice (h.1.mul_mul_conjTranspose_same _) ?_)
  · rintro ⟨a,b⟩ (ha : a = 0) j
    subst a
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_apply,row_elim]
    fin_cases b
    · simp [zero_row h.1 he]
    · by_cases hp : X p p = 0
      · change (X p k - X p p / X p p * X p k) * _ = _
        simp [zero_row h.1 hp]
      · change (X p k - X p p / X p p * X p k) * _ = _
        rw [div_self hp,one_mul,sub_self,zero_mul]
  · rintro ⟨a,b⟩ (hb : b = 0) j
    subst b
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [row_elim]
    fin_cases a <;> simp [p,hc,zero_row h.1 he]

theorem low {X : Pair} (hx : Both X) (hd : 2 ≤ dimNull X) : Separable X := by
  obtain ⟨a,b,ha,hb,he⟩ := kernel_product hd
  let A := frame a
  let B := frame b
  let W := A ⊗ₖ B
  have hc : W.col (0,0) = tensor a b := by
    ext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> simp [W,A,B,frame,tensor]
  have hz : Both (Wᴴ * X * W) := by
    refine ⟨hx.1.conjTranspose_mul_mul_same _, ?_⟩
    unfold W
    rw [change_basis]
    exact hx.2.conjTranspose_mul_mul_same _
  have he' : (Wᴴ * X * W) (0,0) (0,0) = 0 := by
    have h' : (Wᴴ * X * W) *ᵥ Pi.single (0,0) 1 = 0 := by
      rw [← mulVec_mulVec,mulVec_single_one,hc,← mulVec_mulVec,he,mulVec_zero]
    rw [mulVec_single_one] at h'
    exact congrFun h' (0,0)
  let V := A⁻¹ ⊗ₖ B⁻¹
  have hv : W*V = 1 := by
    unfold W V
    rw [← Matrix.mul_kronecker_mul,Matrix.mul_nonsing_inv _ (frame_unit ha),
      Matrix.mul_nonsing_inv _ (frame_unit hb)]
    simp
  have hw := (corner hz he').map (A⁻¹)ᴴ (B⁻¹)ᴴ
  rw [← Matrix.conjTranspose_kronecker,conjTranspose_conjTranspose] at hw
  change Separable (Vᴴ * (Wᴴ * X * W) * V) at hw
  rwa [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.conjTranspose_mul,hv,conjTranspose_one,
    Matrix.one_mul,Matrix.mul_assoc,hv,Matrix.mul_one] at hw

end
end E19.Qubit

/-!
# The positive partial transpose criterion for all two-qubit states

No trace normalization or nonsingularity is required. The induction
parameter is the sum of the two ranks, written using nullities.
-/
namespace E19.Qubit
open Matrix Module
open scoped ComplexOrder MatrixOrder Kronecker
noncomputable section

theorem transpose_separable {X : Pair} (h : Separable X) : Separable (pt X) := by
  obtain ⟨ι,_,a,b,ha,hb,rfl⟩ := h
  refine ⟨ι,inferInstance,a,fun i => (b i)ᵀ,ha,fun i => (hb i).transpose,?_⟩
  ext ⟨x,y⟩ ⟨z,w⟩
  simp [pt,Matrix.sum_apply]

theorem mix {X Y : Pair} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hp : Separable (X+r • Y)) (hn : Separable (X+s • (-Y))) : Separable X := by
  have h := (hp.smul (show 0 ≤ s/(s+r) by positivity)).add
    (hn.smul (show 0 ≤ r/(s+r) by positivity))
  rw [Complex.coe_smul,Complex.coe_smul,smul_add,smul_add,smul_smul,
    smul_smul,smul_neg,add_add_add_comm,← add_smul,
    show s/(s+r)+r/(s+r) = 1 by field_simp,one_smul,
    show s/(s+r)*r = r/(s+r)*s by ring,add_neg_cancel,add_zero] at h
  exact h

theorem sufficient {X : Pair} (hx : Both X) : Separable X := by
  induction hcx : complexity X using Nat.strong_induction_on generalizing X with
  | h n ih =>
    by_cases h : 2 ≤ dimNull X
    · exact low hx h
    by_cases g : 2 ≤ dimNull (pt X)
    · exact transpose_separable (low (X := pt X) ⟨hx.2,hx.1⟩ g)
    obtain ⟨Y,hy,ht,hu,hv⟩ := direction hx (by omega) (by omega)
    obtain ⟨r,hr,hp,h₁⟩ := end_step hx hu hv hy ht
    obtain ⟨s,hs,hn,h₂⟩ := end_step hx hu.neg hv.neg (neg_ne_zero.mpr hy) (by simp [ht])
    exact mix hr hs (ih _ (by omega : complexity (X+r • Y) < n) hp rfl)
      (ih _ (by omega : complexity (X+s • (-Y)) < n) hn rfl)

theorem iff_separable {X : Pair} (hx : X.PosSemidef) :
    (pt X).PosSemidef ↔ Separable X :=
  ⟨fun hp => sufficient ⟨hx,hp⟩,separable_ppt⟩

end
end E19.Qubit
