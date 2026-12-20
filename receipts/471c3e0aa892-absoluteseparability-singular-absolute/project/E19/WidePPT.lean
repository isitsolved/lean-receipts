import E19.Orbit
import E19.Projections
import E19.Budget
import E19.Ordered

/-!
# Local isometries on Bob's space

Each vector on a qutrit and an arbitrary second system of dimension at
least three is the image of a two-qutrit vector under such an isometry.
The unused identity block is a positive product.
-/
noncomputable section
namespace E19.Wide
open Matrix Frames Factors Spectral
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

variable {m n k : Type} [Fintype m] [Fintype n] [Fintype k]
  [DecidableEq m] [DecidableEq n] [DecidableEq k]

theorem embedding (hn : Fintype.card k ≤ Fintype.card n) :
    ∃ B : Matrix n k ℂ, Bᴴ*B = 1 := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hn
  let B : Matrix n k ℂ := Matrix.of fun i j => basisVec (f j) i
  refine ⟨B,?_⟩
  ext i j
  change star (basisVec (f i)) ⬝ᵥ basisVec (f j) = (1 : Mat k) i j
  simp [basis_dot,Matrix.one_apply,f.injective.eq_iff]

theorem polar (hn : Fintype.card k ≤ Fintype.card n) (X : Matrix n k ℂ) :
    ∃ (B : Matrix n k ℂ) (D : Mat k), Bᴴ*B = 1 ∧ B*D = X := by
  obtain ⟨V,hv⟩ := embedding hn
  let D := CFC.sqrt (Xᴴ*X)
  have hd : Dᴴ = D :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Xᴴ*X))).isHermitian.eq
  have he : (V*D)ᴴ * (V*D) = Xᴴ*X := by
    rw [conjTranspose_mul, hd, ← Matrix.mul_assoc,Matrix.mul_assoc D,hv,Matrix.mul_one]
    exact CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self X).nonneg
  obtain ⟨U,hu,heq⟩ := gram_unitary (V*D) X he
  exact ⟨U*V,D,by rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Vᴴ,
    left hu,Matrix.mul_one,hv],by rw [Matrix.mul_assoc,heq]⟩

theorem complement {B : Matrix n k ℂ} (hb : Bᴴ*B = 1) :
    ((1 : Mat n)-B*Bᴴ).PosSemidef := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self (1-B*Bᴴ)
  simpa only [conjTranspose_sub,conjTranspose_mul,conjTranspose_conjTranspose,
    conjTranspose_one, Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
    Matrix.mul_assoc,← Matrix.mul_assoc Bᴴ B,hb,sub_self,sub_zero,sub_sub_cancel] using hp

omit [DecidableEq n] [Fintype k] in
theorem kron_iso {B : Matrix n k ℂ} (hb : Bᴴ*B = 1) :
    ((1 : Mat m) ⊗ₖ B)ᴴ * ((1 : Mat m) ⊗ₖ B) = 1 := by
  rw [conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,conjTranspose_one,Matrix.one_mul,
    hb,one_kronecker_one]

omit [DecidableEq n] in
theorem dot_iso {B : Matrix n k ℂ} (hb : Bᴴ*B = 1) (x y : k → ℂ) :
    star (B *ᵥ x) ⬝ᵥ (B *ᵥ y) = star x ⬝ᵥ y := by
  rw [star_mulVec, ← dotProduct_mulVec,mulVec_mulVec,hb,one_mulVec]

omit [DecidableEq n] in
theorem pair_iso {B : Matrix n k ℂ} (hb : Bᴴ*B = 1) {x y : k → ℂ}
    (h : OrthoPair x y) : OrthoPair (B *ᵥ x) (B *ᵥ y) :=
  ⟨(dot_iso hb x x).trans h.left,(dot_iso hb y y).trans h.right,
    (dot_iso hb x y).trans h.perp⟩

theorem supported (hn : 3 ≤ Fintype.card n) (z : Three × n → ℂ) :
    ∃ (B : Matrix n Three ℂ) (x : Sites → ℂ), Bᴴ*B = 1 ∧ ((1 : Mat Three) ⊗ₖ B) *ᵥ x = z := by
  let X : Matrix n Three ℂ := Matrix.of fun j i => z (i,j)
  obtain ⟨B,D,hb,he⟩ := polar (by simpa [Three] using hn : Fintype.card Three ≤ _) X
  refine ⟨B,fun p => D p.2 p.1,hb,?_⟩
  funext ⟨i,j⟩
  simpa [X, Matrix.mul_apply,mulVec,dotProduct,Fintype.sum_prod_type, Matrix.one_apply,
    ite_mul] using congrArg (fun M : Matrix n Three ℂ => M j i) he

theorem extend_sep {B : Matrix n k ℂ} (hb : Bᴴ*B = 1) {c : ℝ} (hc : 0 ≤ c)
    {X : Joint m k} (hs : Separable (c • (1 : Joint m k)+X)) :
    Separable (c • (1 : Joint m n) + ((1 : Mat m) ⊗ₖ B)*X*((1 : Mat m) ⊗ₖ B)ᴴ) := by
  have hx := hs.map (1 : Mat m) B
  have hy := (separable_product (Matrix.PosSemidef.one (n := m) (R := ℂ))
    (complement hb)).scale hc
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    conjTranspose_kronecker,conjTranspose_one,← Matrix.mul_kronecker_mul,Matrix.one_mul] at hx
  have h := hy.add hx
  rw [← add_assoc,← smul_add,← kronecker_add,sub_add_cancel,one_kronecker_one] at h
  simpa only [conjTranspose_kronecker,conjTranspose_one] using h

theorem single (hn : 3 ≤ Fintype.card n) {x : Three × n → ℂ} (hx : star x ⬝ᵥ x = 1) :
    Separable ((1/2 : ℝ) • (1 : Joint Three n) + outer x x) := by
  obtain ⟨B,y,hb,rfl⟩ := supported hn x
  rw [dot_iso (kron_iso (m := Three) hb)] at hx
  simpa only [map_outer] using extend_sep hb (by norm_num) (RankOne.sharp hx)

theorem absolute_single (hn : 3 ≤ Fintype.card n) {x : Three × n → ℂ}
    (hx : star x ⬝ᵥ x = 1) :
    ASep ((1/2 : ℝ) • (1 : Joint Three n) + outer x x) := by
  intro U
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    right U.property,map_outer]
  exact single hn ((dot_unitary U.property x x).trans hx)

end E19.Wide

/-!
## Compressing a rank-two perturbation to two qutrits

For two columns the trace of the square of the Gram matrix controls the
absolute PPT test. Compression can only decrease that trace. We recover
orthonormal vectors for the compressed perturbation even at rank zero
or one by extending a Gram isometry.
-/
namespace E19.Wide
open Matrix Frames Factors Spectral
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

variable {m n k : Type} [Fintype m] [Fintype n] [Fintype k]
  [DecidableEq m] [DecidableEq n] [DecidableEq k]

omit [Fintype n] [DecidableEq n] in
theorem factor (x y : n → ℂ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∃ X : Matrix n Two ℂ, spikes x y s t = X*Xᴴ := by
  refine ⟨cols (Real.sqrt s • x) (Real.sqrt t • y),?_⟩
  rw [cols_mul,outer_square,outer_square,Real.sq_sqrt hs,Real.sq_sqrt ht]
  rfl

theorem compress_gram {W : Matrix n k ℂ} (hw : Wᴴ*W = 1) (X : Matrix n Two ℂ) :
    let Y := Wᴴ * X
    ((Yᴴ*Y)*(Yᴴ*Y)).trace.re ≤ ((Xᴴ*X)*(Xᴴ*X)).trace.re := by
  let Y := Wᴴ*X
  have hd : (Xᴴ*X-Yᴴ*Y).PosSemidef := by
    have h := (complement hw).conjTranspose_mul_mul_same X
    unfold Y
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
    simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.mul_assoc] using h
  have hp := Boundary.trace_product hd ((Matrix.posSemidef_conjTranspose_mul_self X).add
    (Matrix.posSemidef_conjTranspose_mul_self Y))
  rw [Matrix.sub_mul,Matrix.mul_add,Matrix.mul_add,trace_sub,trace_add,trace_add,
    trace_mul_comm (Yᴴ*Y) (Xᴴ*X),Complex.sub_re,Complex.add_re,Complex.add_re] at hp
  dsimp only
  change ((Yᴴ*Y)*(Yᴴ*Y)).trace.re ≤ _
  linarith only [hp]

private theorem directions (X : Matrix Sites Two ℂ) :
    ∃ (x y : Sites → ℂ) (s t : ℝ), OrthoPair x y ∧ 0 ≤ s ∧ 0 ≤ t ∧
      X*Xᴴ = spikes x y s t ∧ ((Xᴴ*X)*(Xᴴ*X)).trace.re = s^2+t^2 := by
  have h := Matrix.posSemidef_conjTranspose_mul_self X
  obtain ⟨V,hv,he⟩ := diagonalize h.isHermitian
  let d := h.isHermitian.eigenvalues
  let D := diagonal fun i => ((Real.sqrt (d i)) : ℂ)
  have hd : Dᴴ*D = diagonal fun i => (d i : ℂ) := by
    unfold D
    rw [diagonal_conjTranspose,diagonal_mul_diagonal]
    congr 1
    funext i
    change star (Real.sqrt (d i) : ℂ) * (Real.sqrt (d i) : ℂ) = (d i : ℂ)
    rw [Complex.star_def,Complex.conj_ofReal, ← pow_two]
    exact_mod_cast Real.sq_sqrt (show 0 ≤ d i from h.eigenvalues_nonneg i)
  let x := Ordered.dir 0
  let y := Ordered.dir 1
  have hp : OrthoPair x y := Ordered.dir_pair (by decide)
  have hg : (cols x y*D)ᴴ*(cols x y*D) = (X*V)ᴴ*(X*V) := by
    rw [conjTranspose_mul,← Matrix.mul_assoc, Matrix.mul_assoc Dᴴ, hp.gram,Matrix.mul_one,
      hd,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Vᴴ,he]
  obtain ⟨U,hu,e⟩ := gram_unitary _ _ hg
  have hcols : cols x y*D = cols (Real.sqrt (d 0) • x) (Real.sqrt (d 1) • y) := by
    ext i j
    fin_cases j <;> simp [D, cols, Matrix.mul_diagonal,Complex.real_smul,mul_comm]
  have hd0 : 0 ≤ d 0 := h.eigenvalues_nonneg _
  have hd1 : 0 ≤ d 1 := h.eigenvalues_nonneg _
  refine ⟨_,_,d 0,d 1,hp.map hu,hd0,hd1,?_,?_⟩
  · have heq : X*Xᴴ = X*V*(X*V)ᴴ := by
      rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc X,right hv,Matrix.mul_one]
    rw [heq, ← e, conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U,
      hcols, cols_mul, outer_square, outer_square,Real.sq_sqrt hd0,Real.sq_sqrt hd1]
    exact spikes_action x y (d 0) (d 1) U
  · rw [square_trace h.isHermitian, Fin.sum_univ_two]

theorem compressed_ppt {W : Matrix n Sites ℂ} (hw : Wᴴ*W = 1)
    {x y : n → ℂ} (h : OrthoPair x y) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hr : s^2+t^2 ≤ 4) : (pt (Wᴴ*(1 + spikes x y s t)*W)).PosSemidef := by
  obtain ⟨X,he⟩ := factor x y hs ht
  have hm := h.moments s t
  rw [he, moments_gram] at hm
  obtain ⟨u,v,r,w,hp,hu,hv,hz,htwo⟩ := directions (Wᴴ*X)
  have hg : r^2+w^2 ≤ 4 := htwo ▸ (compress_gram hw X).trans (hm.2.trans_le hr)
  have he' : Wᴴ*(X*Xᴴ)*W = (Wᴴ*X)*(Wᴴ*X)ᴴ := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
  rw [he, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul,hw,he',hz]
  exact Test.ppt_identity hp hu hv hg

end E19.Wide

/-!
## Exact absolute PPT on a qutrit and a system of size at least three

Every test vector uses at most three Bob dimensions. Conversely, the
two-qutrit adversary embeds in every such system.
-/
namespace E19.Wide
open Matrix Frames Factors Spectral
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

variable {m n k : Type} [Fintype m] [Fintype n] [Fintype k]
  [DecidableEq m] [DecidableEq n] [DecidableEq k]

omit [Fintype k] [DecidableEq k] [DecidableEq n] in
theorem pt_compress (X : Joint Three n) (B : Matrix n k ℂ) :
    pt (((1 : Mat Three) ⊗ₖ B)ᴴ * X * ((1 : Mat Three) ⊗ₖ B)) =
      ((1 : Mat Three) ⊗ₖ Bᴴᵀ)ᴴ * pt X * ((1 : Mat Three) ⊗ₖ Bᴴᵀ) := by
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

omit [DecidableEq n] [Fintype k] in
theorem conjugate_iso {B : Matrix n k ℂ} (hb : Bᴴ*B = 1) :
    (Bᴴᵀ)ᴴ * Bᴴᵀ = 1 := by
  rw [conjTranspose_transpose_eq_transpose_conjTranspose,conjTranspose_conjTranspose,
    ← transpose_mul,hb,transpose_one]

variable {x y : Three × n → ℂ} {s t : ℝ}

theorem ppt_identity (hn : 3 ≤ Fintype.card n) (h : OrthoPair x y)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : s^2+t^2 ≤ 4) :
    (pt (1 + spikes x y s t)).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · have hh : (1 + spikes x y s t)ᴴ = 1 + spikes x y s t := by simp [spikes]
    exact congrArg pt hh
  intro z
  obtain ⟨B,u,hb,rfl⟩ := supported hn z
  have hz := compressed_ppt (kron_iso (m := Three) (conjugate_iso hb)) h hs ht hr
  rw [pt_compress,conjTranspose_transpose_eq_transpose_conjTranspose,
    conjTranspose_conjTranspose,transpose_transpose] at hz
  rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec]
  exact hz.dotProduct_mulVec_nonneg u

omit [DecidableEq n] in
theorem spikes_back {W : Matrix n k ℂ} (hw : Wᴴ*W = 1) (u v : k → ℂ) (s t : ℝ) :
    Wᴴ * spikes (W *ᵥ u) (W *ᵥ v) s t * W = spikes u v s t := by
  rw [← show W * spikes u v s t * Wᴴ = spikes (W *ᵥ u) (W *ᵥ v) s t by
        simp only [spikes,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,map_outer],
    ← Matrix.mul_assoc,← Matrix.mul_assoc,hw,Matrix.one_mul,Matrix.mul_assoc,hw,Matrix.mul_one]

theorem appt_identity (hn : 3 ≤ Fintype.card n) (h : OrthoPair x y)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    APPT ((1 : Joint Three n) + spikes x y s t) ↔ s^2+t^2 ≤ 4 := by
  constructor
  · intro ha
    obtain ⟨B,hb⟩ := embedding (show Fintype.card Three ≤ Fintype.card n by
      simpa [Three] using hn)
    have hw := kron_iso (m := Three) hb
    obtain ⟨U,hu,hx,hy⟩ := Test.transport h (pair_iso hw Test.antisymmetric)
    have hp := ha ⟨U,hu⟩
    change (pt (U * (1 + spikes x y s t) * Uᴴ)).PosSemidef at hp
    rw [Matrix.mul_add, Matrix.add_mul,Matrix.mul_one,right hu,spikes_action,hx,hy] at hp
    have hp' := hp.conjTranspose_mul_mul_same ((1 : Mat Three) ⊗ₖ Bᴴᵀ)
    rw [← pt_compress,Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,hw,spikes_back hw] at hp'
    have hv := hp'.dotProduct_mulVec_nonneg (RankOne.ket ![2,s,t])
    rw [Test.negative_test] at hv
    linarith only [Complex.zero_le_real.mp hv]
  · intro hr U
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, right U.property,spikes_action]
    exact ppt_identity hn (h.map U.property) hs ht hr

def state (x y : Three × n → ℂ) (s t : ℝ) : Joint Three n :=
  (3*(Fintype.card n : ℝ)+s+t)⁻¹ • (1 + spikes x y s t)

omit [DecidableEq n] in
theorem positive (hn : 3 ≤ Fintype.card n) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 < 3*(Fintype.card n : ℝ)+s+t := by
  have hc : 0 < Fintype.card n := by omega
  positivity

theorem density (hn : 3 ≤ Fintype.card n) (h : OrthoPair x y) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (state x y s t).PosSemidef ∧ (state x y s t).trace = 1 := by
  have hp := positive hn hs ht
  constructor
  · exact (Matrix.PosSemidef.one.add (((outer_pos x).smul hs).add
      ((outer_pos y).smul ht))).smul (inv_nonneg.mpr hp.le)
  · rw [state,trace_smul,trace_add,trace_one,h.trace,Complex.real_smul,Complex.ofReal_inv]
    rw [Fintype.card_prod,Fintype.card_fin]
    convert inv_mul_cancel₀ (show ((3*(Fintype.card n : ℝ)+s+t : ℝ) : ℂ) ≠ 0 by
      exact_mod_cast hp.ne') using 1
    push_cast
    ring

theorem appt_iff (hn : 3 ≤ Fintype.card n) (h : OrthoPair x y) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    APPT (state x y s t) ↔ s^2+t^2 ≤ 4 := by
  have hp := positive hn hs ht
  rw [← appt_identity hn h hs ht,state]
  refine ⟨fun ha => ?_,fun ha => ha.scale (inv_nonneg.mpr hp.le)⟩
  have hp' := ha.scale hp.le
  rwa [smul_inv_smul₀ hp.ne'] at hp'

end E19.Wide
