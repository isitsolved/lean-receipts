import E19.Ordered
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# A trace minimum in the opposite order

The finite rearrangement inequality follows from a telescoping
potential. It applies directly to the matrix of squared moduli of a
unitary, so no extreme point theorem is needed.
-/
noncomputable section
namespace E19.Rearrange
open Matrix Frames Ordered
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {n : ℕ}

def step (b : Fin (n+1) → ℝ) (i : Fin (n+1)) (k : Fin n) :=
  if k.succ ≤ i then b k.succ - b k.castSucc else 0

theorem steps (b : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    ∑ k : Fin n, step b i k = b i-b 0 := by
  induction i using Fin.induction with
  | zero => simp [step]
  | succ i ih =>
    have h (k : Fin n) : step b i.succ k = step b i.castSucc k +
        if k = i then b i.succ - b i.castSucc else 0 := by
      by_cases hk : k = i
      · subst k
        simp [step, not_le.mpr i.castSucc_lt_succ]
      · have he : k.succ ≤ i.succ ↔ k.succ ≤ i.castSucc := by
          change k.val+1 ≤ i.val+1 ↔ k.val+1 ≤ i.val
          omega
        simp [step,hk,he]
    simp only [h,Finset.sum_add_distrib,ih,Fintype.sum_ite_eq']
    ring

def potential (a b : Fin (n+1) → ℝ) (i : Fin (n+1)) :=
  ∑ k : Fin n, a k.castSucc * step b i k

theorem support {a b : Fin (n+1) → ℝ} (ha : Antitone a) (hb : Monotone b)
    (i j : Fin (n+1)) :
    a i*b i + (potential a b j - potential a b i) ≤ a i*b j := by
  have aux (k : Fin n) :
      a k.castSucc * step b j k - a k.castSucc * step b i k ≤
        a i * step b j k - a i * step b i k := by
    have h := sub_nonneg.mpr (hb (Fin.castSucc_le_succ k))
    unfold step
    split_ifs with hj hi hi
    · simp
    · have hik : i ≤ k.castSucc := by
        change ¬ k.val+1 ≤ i.val at hi
        change i.val ≤ k.val
        omega
      simpa using mul_le_mul_of_nonneg_right (ha hik) h
    · simpa using mul_le_mul_of_nonneg_right (ha ((Fin.castSucc_le_succ k).trans hi)) h
    · simp
  have e := Finset.sum_le_sum (s := Finset.univ) fun k _ => aux k
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, steps, steps] at e
  unfold potential
  linarith only [e]

theorem lower {a b : Fin (n+1) → ℝ} (ha : Antitone a) (hb : Monotone b)
    (W : Fin (n+1) → Fin (n+1) → ℝ) (hw : ∀ i j, 0 ≤ W i j)
    (hr : ∀ i, ∑ j, W i j = 1) (hc : ∀ j, ∑ i, W i j = 1) :
    ∑ i, a i*b i ≤ ∑ i, ∑ j, a i*b j*W i j := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      mul_le_mul_of_nonneg_right (support ha hb i j) (hw i j)
  have hsum : (∑ i, ∑ j, potential a b j * W i j) = ∑ j, potential a b j := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hc, mul_one]
  simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hr, mul_one] at h
  rwa [hsum,sub_self,add_zero] at h

def weights (U : Mat Sites) (i j : Fin 9) : ℝ :=
  Complex.normSq (U (index.symm j) (index.symm i))

theorem rows {U : Mat Sites} (hu : U ∈ unitaryGroup Sites ℂ) (i : Fin 9) :
    ∑ j, weights U i j = 1 := by
  apply Complex.ofReal_injective
  have he := congrArg (fun M : Mat Sites => M (index.symm i) (index.symm i)) (left hu)
  simp only [mul_apply, conjTranspose_apply, Complex.star_def, one_apply_eq] at he
  rw [← Equiv.sum_comp index.symm] at he
  simpa only [weights, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_one] using he

theorem columns {U : Mat Sites} (hu : U ∈ unitaryGroup Sites ℂ) (j : Fin 9) :
    ∑ i, weights U i j = 1 := by
  simpa [weights] using rows (adj hu) j

def cost (a b : Fin 9 → ℝ) := ∑ i, a i * b i

def mixed (a b : Fin 9 → ℝ) (U : Mat Sites) :=
  ∑ i, ∑ j, a i * b j * weights U i j

theorem trace_mixed (a b : Fin 9 → ℝ) (U : Mat Sites) :
    trace (Ordered.diag b * (U * Ordered.diag a * Uᴴ)) = (mixed a b U : ℂ) := by
  rw [← Matrix.mul_assoc, trace_mul_comm, trace, ← Equiv.sum_comp index.symm]
  simp only [mixed, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply,Matrix.mul_apply,← Equiv.sum_comp index.symm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Ordered.diag,diagonal_mul,mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def,
    Equiv.apply_symm_apply,weights, Complex.ofReal_mul,Complex.normSq_eq_conj_mul_self]
  ring

theorem trace_ordered (a b : Fin 9 → ℝ) :
    trace (Ordered.diag b * Ordered.diag a) = (cost a b : ℂ) := by
  rw [Matrix.trace,← Equiv.sum_comp index.symm,cost,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Ordered.diag, mul_comm]

theorem minimum {a b : Fin 9 → ℝ} (ha : Antitone a) (hb : Monotone b)
    {U : Mat Sites} (hu : U ∈ unitaryGroup Sites ℂ) :
    cost a b ≤ mixed a b U :=
  lower ha hb (weights U) (fun _ _ => Complex.normSq_nonneg _) (rows hu) (columns hu)

end E19.Rearrange

/-!
## The partial transpose of a pure Schmidt vector

A real orthogonal change of basis fixes the three diagonal coordinates
and replaces each exchanged pair by its difference and sum. Both
possible orders of the two middle positive eigenvalues are included.
-/
namespace E19.Exchange
open Matrix Frames Factors RankOne Test
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

def witness (d : Three → ℝ) := pt (outer (ket d) (ket d))

theorem test (X : Mat Sites) (d : Three → ℝ) :
    star (ket d) ⬝ᵥ (pt X *ᵥ ket d) = trace (witness d * X) := by
  simp only [witness,trace,diag_apply, Matrix.mul_apply, dotProduct, mulVec,
    pt, Matrix.of_apply, outer_apply, Fintype.sum_prod_type, Pi.star_apply,
    Complex.star_def, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => enter [2,k]; rw [Finset.sum_comm]
  conv_rhs => enter [2,k,2,i]; rw [Finset.sum_comm]
  simp only [ket,flat,diagonal_apply]
  simp [ite_mul,mul_ite,apply_ite (starRingEnd ℂ)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem action (d : Three → ℝ) (x : Sites → ℂ) (i : Sites) :
    (witness d *ᵥ x) i = (d i.1 : ℂ) * d i.2 * x i.swap := by
  rcases i with ⟨i,j⟩
  simp [mulVec,dotProduct,witness,pt,outer_apply,ket,flat,diagonal_apply,
    Fintype.sum_prod_type,apply_ite (starRingEnd ℂ),mul_ite,ite_mul]

def a (i : Sites) : ℝ := if i.1 = i.2 then 1 else halfRoot
def b (i : Sites) : ℝ := if i.1 = i.2 then 0 else if i.1 < i.2 then -halfRoot else halfRoot
def mode (i : Sites) := a i • basisVec i + b i • basisVec i.swap
def val (d : Three → ℝ) (i : Sites) :=
  if i.1 < i.2 then -(d i.1*d i.2) else d i.1*d i.2

theorem read_mode (i : Sites) (x : Sites → ℂ) :
    star (mode i) ⬝ᵥ x = (a i : ℂ) * x i + (b i : ℂ) * x i.swap := by
  simp [mode,star_smul,add_dotProduct,smul_dotProduct,basisVec,
    Pi.star_single,single_dotProduct,Complex.real_smul]

theorem mode_ortho (i j : Sites) :
    star (mode i) ⬝ᵥ mode j = if i = j then 1 else 0 := by
  rw [read_mode]
  have hu : i.swap = j.swap ↔ i = j := Prod.swap_injective.eq_iff
  have hv : i = j.swap ↔ i.swap = j :=
    ⟨fun h => by rw [h,Prod.swap_swap],fun h => by rw [← h,Prod.swap_swap]⟩
  have hh : (halfRoot : ℂ)^2 = 1/2 := by
    rw [← Complex.ofReal_pow,halfRoot_sq]
    norm_num
  by_cases he : i=j
  · subst j
    by_cases h : i.1=i.2
    · simp [mode,a,b,h,basisVec]
    have hn : i.swap ≠ i := fun eq => h (congrArg Prod.snd eq)
    by_cases hlt : i.1 < i.2 <;> simp [mode,a,b,h,hlt,basisVec,hn,hn.symm,Complex.real_smul]
    all_goals linear_combination 2 * hh
  by_cases hf : i.swap = j
  · subst j
    have hn : i.1 ≠ i.2 := fun h => he (Prod.ext h h.symm)
    rcases lt_or_gt_of_ne hn with h|h
    · simp [mode,a,b,hn,hn.symm,h,not_lt_of_ge h.le,basisVec,
        Complex.real_smul,he,Ne.symm he]
    · simp [mode,a,b,hn,hn.symm,h,not_lt_of_ge h.le,basisVec,
        Complex.real_smul,he,Ne.symm he]
  simp [mode,basisVec,hu,hv,he,hf]

theorem eigen (d : Three → ℝ) (j i : Sites) :
    (witness d *ᵥ mode j) i = mode j i * (val d j : ℂ) := by
  rw [action]
  have hu : i.swap = j.swap ↔ i = j := Prod.swap_injective.eq_iff
  have hv : i = j.swap ↔ i.swap = j :=
    ⟨fun h => by rw [h,Prod.swap_swap],fun h => by rw [← h,Prod.swap_swap]⟩
  by_cases he : i=j
  · subst j
    by_cases h : i.1=i.2
    · have hn : i.swap=i := Prod.ext h.symm h
      simp [mode,a,b,h,basisVec,val,hn]
    have hn : i.swap ≠ i := fun eq => h (congrArg Prod.snd eq)
    by_cases hlt : i.1 < i.2 <;> simp [mode,a,b,h,hlt,basisVec,hn,hn.symm,Complex.real_smul,val] <;> ring
  by_cases hf : i.swap=j
  · subst j
    have hn : i.1 ≠ i.2 := fun h => he (Prod.ext h h.symm)
    by_cases hlt : i.2 < i.1 <;> simp [mode,a,b,hn.symm,hlt,basisVec,Complex.real_smul,he,Ne.symm he,val] <;> ring
  simp [mode,basisVec,hu,hv,he,hf]

/-- Order the differences first. Only positions 5 and 6 have to
interchange when the products of Schmidt coefficients change order. -/
def label (flip : Bool) : Fin 9 → Sites :=
  ![(0,1),(0,2),(1,2),(2,2),(2,1), if flip then (1,1) else (2,0),
    if flip then (2,0) else (1,1),(1,0),(0,0)]

theorem injective (flip : Bool) : Function.Injective (label flip) := by
  change ∀ i j, label flip i = label flip j → i = j
  cases flip <;> decide

def frame (flip : Bool) : Mat Sites := Matrix.of fun i j =>
  mode (label flip (Ordered.index j)) i

def spectrum (d : Three → ℝ) (flip : Bool) (k : Fin 9) := val d (label flip k)

theorem unitary (flip : Bool) : frame flip ∈ unitaryGroup Sites ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  ext i j
  rw [star_eq_conjTranspose]
  change star (mode (label flip (Ordered.index i))) ⬝ᵥ
    mode (label flip (Ordered.index j)) = _
  simp only [mode_ortho,(injective flip).eq_iff,Ordered.index.injective.eq_iff,Matrix.one_apply]

theorem diagonalize (d : Three → ℝ) (flip : Bool) :
    witness d = frame flip * Ordered.diag (spectrum d flip) * (frame flip)ᴴ := by
  have he : witness d * frame flip = frame flip * Ordered.diag (spectrum d flip) := by
    ext i j
    rw [Ordered.diag,Matrix.mul_diagonal]
    exact eigen d (label flip (Ordered.index j)) i
  rw [← he,Matrix.mul_assoc,right (unitary _),Matrix.mul_one]

theorem entries (d : Three → ℝ) (flip : Bool) :
    spectrum d flip = ![-(d 0*d 1),-(d 0*d 2),-(d 1*d 2),d 2^2,d 1*d 2,
      if flip then d 1^2 else d 0*d 2,if flip then d 0*d 2 else d 1^2,
      d 0*d 1,d 0^2] := by
  funext i
  cases flip <;> fin_cases i <;> simp +decide [spectrum,label,val,pow_two,mul_comm]

theorem sorted {d : Three → ℝ} (hd : ∀ i, 0 ≤ d i) (h : Antitone d) :
    ∃ flip, Monotone (spectrum d flip) := by
  have hx := hd 0
  have hy := hd 1
  have hz := hd 2
  have h₁ := h (by decide : (0 : Three) ≤ 1)
  have h₂ := h (by decide : (1 : Three) ≤ 2)
  have e₁ := mul_le_mul_of_nonneg_left h₂ hx
  have e₂ := mul_le_mul_of_nonneg_right h₁ hz
  have e₃ := mul_le_mul_of_nonneg_right h₂ hz
  have e₄ := mul_le_mul_of_nonneg_left h₂ hy
  have e₅ := mul_le_mul_of_nonneg_right h₁ hy
  have e₆ := mul_le_mul_of_nonneg_left h₁ hx
  rcases le_total (d 1^2) (d 0*d 2) with he|he
  · refine ⟨true, Fin.monotone_iff_le_succ.mpr ?_⟩
    rw [entries]
    intro i
    fin_cases i <;> simp <;> linarith only [e₁,e₂,e₃,e₄,e₅,e₆,he,mul_nonneg hy hz,sq_nonneg (d 2)]
  · refine ⟨false, Fin.monotone_iff_le_succ.mpr ?_⟩
    rw [entries]
    intro i
    fin_cases i <;> simp <;> linarith only [e₁,e₂,e₃,e₄,e₅,e₆,he,mul_nonneg hy hz,sq_nonneg (d 2)]


end E19.Exchange
end

/-!
## Absolute PPT from the full two-qutrit spectrum

We prove the two 3-by-3 matrix tests of Hildebrand, "Positive partial
transpose from spectra", Phys. Rev. A 76, 052325 (2007), directly from
the definition. The tests include multiplicities and zero eigenvalues.
-/
noncomputable section
namespace E19.Hildebrand
open Matrix Frames Factors RankOne Test Rearrange
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

theorem sorted_svd (A : Mat Three) :
    ∃ (U V : Mat Three) (d : Three → ℝ),
      U ∈ unitaryGroup Three ℂ ∧ V ∈ unitaryGroup Three ℂ ∧
      (∀ i, 0 ≤ d i) ∧ Antitone d ∧ U * A * V = diagonal fun i => (d i : ℂ) := by
  obtain ⟨U,V,d,hu,hv,hd,he⟩ := svd A
  let e := Tuple.sort (fun i => -d i)
  let P := (1 : Mat Three).submatrix e id
  have hp (Y : Mat Three) : P*Y*Pᴴ=Y.submatrix e e := by
    ext i j
    simp [P,Matrix.mul_apply,Matrix.one_apply,ite_mul,mul_ite]
  have hP : P ∈ unitaryGroup Three ℂ := by
    have hm := hp 1
    rw [Matrix.mul_one] at hm
    apply Matrix.mem_unitaryGroup_iff.mpr
    rw [star_eq_conjTranspose,hm]
    ext i j
    simp [Matrix.one_apply,e.injective.eq_iff]
  refine ⟨P*U,V*Pᴴ,d ∘ e,mul_mem hP hu,mul_mem hv (adj hP),fun _ => hd _,?_,?_⟩
  · intro i j hij
    have hh := Tuple.monotone_sort (fun i => -d i) hij
    exact neg_le_neg_iff.mp hh
  · rw [Matrix.mul_assoc P,← Matrix.mul_assoc,Matrix.mul_assoc P,he,hp]
    ext i j
    simp [diagonal_apply,e.injective.eq_iff]

theorem inverse {X U : Mat Sites} (hu : U ∈ unitaryGroup Sites ℂ) :
    Uᴴ*(U*X*Uᴴ)*U=X := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,left hu,Matrix.one_mul,Matrix.mul_assoc,
    left hu,Matrix.mul_one]

theorem rotate_trace (A B U : Mat Sites) :
    trace ((U*A*Uᴴ)*B) = trace (A*(Uᴴ*B*U)) := by
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm U]
  simp only [Matrix.mul_assoc]

def tests (a : Fin 9 → ℝ) : Prop :=
  ∀ d : Three → ℝ, ∀ flip : Bool, 0 ≤ cost a (Exchange.spectrum d flip)

theorem necessary {a : Fin 9 → ℝ} (h : APPT (Ordered.diag a)) : tests a := by
  intro d flip
  have hu := Exchange.unitary flip
  have hv := (h ⟨_,hu⟩).dotProduct_mulVec_nonneg (ket d)
  change 0 ≤ star (ket d) ⬝ᵥ
    (pt (Exchange.frame flip * Ordered.diag a * (Exchange.frame flip)ᴴ) *ᵥ ket d) at hv
  rwa [Exchange.test, Exchange.diagonalize d flip, rotate_trace,
    inverse hu, trace_ordered, Complex.zero_le_real] at hv

theorem sorted_test {a : Fin 9 → ℝ} (ha : Antitone a) (h : tests a)
    {U : Mat Sites} (hu : U ∈ unitaryGroup Sites ℂ)
    {d : Three → ℝ} (hd : ∀ i, 0 ≤ d i) (hs : Antitone d) :
    0 ≤ star (ket d) ⬝ᵥ (pt (U * Ordered.diag a * Uᴴ) *ᵥ ket d) := by
  obtain ⟨f,hf⟩ := Exchange.sorted hd hs
  let V := (Exchange.frame f)ᴴ * U
  have hv : V ∈ unitaryGroup Sites ℂ := mul_mem (adj (Exchange.unitary f)) hu
  have hV : (Exchange.frame f)ᴴ * (U * Ordered.diag a * Uᴴ) * Exchange.frame f =
      V * Ordered.diag a * Vᴴ := by
    simp only [V,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [Exchange.test, Exchange.diagonalize d f, rotate_trace, hV, trace_mixed, Complex.zero_le_real]
  exact (h d f).trans (minimum ha hf hv)

theorem sufficient {a : Fin 9 → ℝ} (ha : Antitone a) (h : tests a) :
    APPT (Ordered.diag a) := by
  intro W
  let L := (W : Mat Sites)
  have hD : (Ordered.diag a)ᴴ = Ordered.diag a := by
    ext i j
    by_cases e : i=j
    · simp [Ordered.diag,e]
    · simp [Ordered.diag,e,Ne.symm e]
  have hh : (L * Ordered.diag a * Lᴴ)ᴴ = L * Ordered.diag a * Lᴴ := by
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hD,Matrix.mul_assoc]
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨congrArg pt hh,?_⟩
  intro z
  change 0 ≤ star z ⬝ᵥ (pt (L * Ordered.diag a * Lᴴ) *ᵥ z)
  obtain ⟨U,V,d,hu,hv,hd,hs,he⟩ := sorted_svd (shape z)
  have hket : (U ⊗ₖ Vᵀ) *ᵥ z = ket d := by
    simpa only [flat_action, flat_shape, ket] using congrArg flat he
  have hW : U ⊗ₖ Vᴴ ∈ unitaryGroup Sites ℂ := by
    simpa only [transpose_transpose] using
      local_unitary hu (Matrix.transpose_mem_unitaryGroup_iff.mpr (adj hv))
  rw [← transport_test _ (local_unitary hu hv) z,hket,← covariance]
  simpa only [conjTranspose_mul,Matrix.mul_assoc,L] using
    sorted_test ha h (mul_mem hW W.property) hd hs

theorem spectral {ρ : Mat Sites} (h : ρ.IsHermitian) :
    APPT ρ ↔ tests (Ordered.values h) := by
  obtain ⟨U,hu,he⟩ := Ordered.realized h
  constructor
  · intro hp
    apply necessary
    have hh := hp.conjugate (adj hu)
    rw [conjTranspose_conjTranspose, he, inverse hu] at hh
    exact hh
  · intro ht
    exact he.symm ▸ (sufficient (Ordered.descending h) ht).conjugate hu

/-- The two linear matrix inequalities, with eigenvalue indices starting
at zero. Only the two entries depending on indices 5 and 6 change. -/
def matrix (a : Fin 9 → ℝ) (flip : Bool) : Matrix Three Three ℝ :=
  let l := if flip then a 6 else a 5
  let m := if flip then a 5 else a 6
  !![2*a 8, a 7-a 0, l-a 1;
      a 7-a 0, 2*m, a 4-a 2;
      l-a 1, a 4-a 2, 2*a 3]

theorem symmetry (a : Fin 9 → ℝ) (flip : Bool) :
    (matrix a flip).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix]

theorem quadratic (a : Fin 9 → ℝ) (d : Three → ℝ) (flip : Bool) :
    star d ⬝ᵥ (matrix a flip *ᵥ d) = 2*cost a (Exchange.spectrum d flip) := by
  rw [Exchange.entries]
  cases flip <;> simp [matrix, mulVec,dotProduct,cost,Fin.sum_univ_succ] <;> ring

def feasible (a : Fin 9 → ℝ) : Prop :=
  (matrix a false).PosSemidef ∧ (matrix a true).PosSemidef

theorem matrices_iff (a : Fin 9 → ℝ) : tests a ↔ feasible a := by
  have he (f : Bool) : (matrix a f).PosSemidef ↔
      ∀ d : Three → ℝ, 0 ≤ cost a (Exchange.spectrum d f) := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec,and_iff_right (symmetry _ _)]
    apply forall_congr'
    intro d
    rw [quadratic]
    constructor <;> intro h <;> linarith
  rw [feasible, he, he]
  refine ⟨fun h => ⟨fun d => h d false, fun d => h d true⟩,?_⟩
  rintro ⟨hl,hr⟩ d (_|_)
  · exact hl d
  · exact hr d

/-- Exact APPT criterion for any Hermitian matrix on two qutrits. -/
theorem appt_iff {ρ : Mat Sites} (h : ρ.IsHermitian) :
    APPT ρ ↔ feasible (Ordered.values h) :=
  (spectral h).trans (matrices_iff _)


end E19.Hildebrand

/-!
## Scalar tests for the two-qutrit absolute PPT matrices

A leading principal minor and the determinant suffice for each matrix.
The ordering of the spectrum supplies the remaining inequalities,
including the case where the first diagonal entry vanishes.
-/
namespace E19.Hildebrand
open Matrix
open scoped ComplexOrder MatrixOrder
variable {x y z r s t : ℝ}

theorem binary (a b c : ℝ) :
    (∀ u v : ℝ, 0 ≤ a*u^2+b*v^2-2*c*u*v) ↔
      0 ≤ a ∧ 0 ≤ b ∧ c^2 ≤ a*b := by
  have hzero (ha : a=0) (h : ∀ u v : ℝ, 0 ≤ a*u^2+b*v^2-2*c*u*v) : c=0 := by
    by_contra hc
    have hn : 2*c ≠ 0 := mul_ne_zero (by norm_num) hc
    have he := h ((b+1)/(2*c)) 1
    rw [ha, mul_div_cancel₀ _ hn] at he
    linarith only [he]
  constructor
  · intro h
    have ha : 0 ≤ a := by simpa using h 1 0
    have hb : 0 ≤ b := by simpa using h 0 1
    refine ⟨ha,hb,?_⟩
    rcases ha.eq_or_lt with ha|ha
    · rw [hzero ha.symm h,← ha]
      simp
    · apply le_of_mul_le_mul_left _ ha
      linarith only [h c a]
  · rintro ⟨ha,hb,hc⟩ u v
    rcases ha.eq_or_lt with ha|ha
    · rw [← ha,zero_mul] at hc
      have he : c=0 := by nlinarith only [hc]
      rw [← ha,he]
      simpa using mul_nonneg hb (sq_nonneg v)
    · apply nonneg_of_mul_nonneg_right _ ha
      linarith only [sq_nonneg (a*u-c*v),mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg v)]

def form (x y z r s t u v w : ℝ) : ℝ :=
  x*u^2+y*v^2+z*w^2-r*u*v-s*u*w-t*v*w

def disc (x y z r s t : ℝ) : ℝ :=
  4*x*y*z-x*t^2-y*s^2-z*r^2-r*s*t

theorem eliminate (hx : 0 < x) :
    (∀ u v w, 0 ≤ form x y z r s t u v w) ↔
    ∀ v w, 0 ≤ (4*x*y-r^2)*v^2+(4*x*z-s^2)*w^2-2*(2*x*t+r*s)*v*w := by
  have e (u v w : ℝ) :
      4*x*form x y z r s t u v w = (2*x*u-r*v-s*w)^2+
        ((4*x*y-r^2)*v^2+(4*x*z-s^2)*w^2-2*(2*x*t+r*s)*v*w) := by
    unfold form
    ring
  constructor
  · intro h v w
    have ht := mul_nonneg (show 0 ≤ 4*x by positivity) (h ((r*v+s*w)/(2*x)) v w)
    rw [e,mul_div_cancel₀ _ (by positivity : 2*x ≠ 0)] at ht
    linarith only [ht]
  · intro h u v w
    apply nonneg_of_mul_nonneg_right _ (show 0 < 4*x by positivity)
    rw [e]
    exact add_nonneg (sq_nonneg _) (h _ _)

theorem criterion (hx : 0 ≤ x) (hy : x ≤ y) (hz : y ≤ z)
    (hs : 0 ≤ s) (hsr : s ≤ r) (htr : t ≤ r) (ht : 0 ≤ t) :
    (∀ u v w, 0 ≤ form x y z r s t u v w) ↔
      r^2 ≤ 4*x*y ∧ 0 ≤ disc x y z r s t := by
  rcases hx.eq_or_lt with h|h
  · have hy' : 0 ≤ y := hx.trans hy
    have hz' : 0 ≤ z := hy'.trans hz
    subst x
    constructor
    · intro H
      have he : r = 0 := by
        by_contra hn
        have hl := H ((y+1)/r) 1 0
        rw [form,mul_div_cancel₀ _ hn] at hl
        linarith only [hl]
      have he' : s=0 := le_antisymm (hsr.trans_eq he) hs
      have he'' : t=0 := le_antisymm (htr.trans_eq he) ht
      simp [he,he',he'',disc]
    · rintro ⟨hr',_⟩ u v w
      have he : r=0 := by nlinarith only [hr']
      have he' : s=0 := le_antisymm (hsr.trans_eq he) hs
      have he'' : t=0 := le_antisymm (htr.trans_eq he) ht
      simpa [form,he,he',he''] using add_nonneg (mul_nonneg hy' (sq_nonneg v))
        (mul_nonneg hz' (sq_nonneg w))
  · have he : (4*x*y-r^2)*(4*x*z-s^2)-(2*x*t+r*s)^2 = 4*x*disc x y z r s t := by
      unfold disc
      ring
    rw [eliminate h,binary]
    constructor
    · rintro ⟨ha,_,hc⟩
      refine ⟨sub_nonneg.mp ha,?_⟩
      apply nonneg_of_mul_nonneg_right _ (show 0 < 4*x by positivity)
      rwa [← he,sub_nonneg]
    · rintro ⟨ha,hc⟩
      refine ⟨sub_nonneg.mpr ha,sub_nonneg.mpr ?_,?_⟩
      · exact (pow_le_pow_left₀ hs hsr 2).trans
          (ha.trans (mul_le_mul_of_nonneg_left hz (by positivity)))
      · rw [← sub_nonneg,he]
        positivity

def scalar (a : Fin 9 → ℝ) (f : Bool) : Prop :=
  let y := if f then a 5 else a 6
  let s := a 1-(if f then a 6 else a 5)
  (a 0-a 7)^2 ≤ 4*a 8*y ∧
    0 ≤ disc (a 8) y (a 3) (a 0-a 7) s (a 2-a 4)

theorem scalar_iff {a : Fin 9 → ℝ} (ha : Antitone a) (h₀ : 0 ≤ a 8) (f : Bool) :
    (matrix a f).PosSemidef ↔ scalar a f := by
  let y := if f then a 5 else a 6
  let s := a 1-(if f then a 6 else a 5)
  let r := a 0-a 7
  let t := a 2-a 4
  have hy : a 8 ≤ y := by unfold y; split <;> apply ha <;> decide
  have hz : y ≤ a 3 := by unfold y; split <;> apply ha <;> decide
  have hs : 0 ≤ s := by unfold s; split <;> apply sub_nonneg.mpr <;> apply ha <;> decide
  have hsr : s ≤ r := by unfold s r; split <;> apply sub_le_sub <;> apply ha <;> decide
  have ht : 0 ≤ t := sub_nonneg.mpr (ha (by decide))
  have htr : t ≤ r := sub_le_sub (ha (by decide)) (ha (by decide))
  have he (d : Three → ℝ) : star d ⬝ᵥ matrix a f *ᵥ d =
      2*form (a 8) y (a 3) r s t (d 0) (d 1) (d 2) := by
    cases f <;> simp [matrix,form,y,r,s,t,dotProduct,mulVec,Fin.sum_univ_succ] <;> ring
  rw [Matrix.posSemidef_iff_dotProduct_mulVec,and_iff_right (symmetry _ _)]
  change _ ↔ r^2 ≤ 4*a 8*y ∧ 0 ≤ disc (a 8) y (a 3) r s t
  rw [← criterion h₀ hy hz hs hsr htr ht]
  constructor
  · intro h u v w
    have hh := h ![u,v,w]
    rw [he] at hh
    change 0 ≤ 2 * form (a 8) y (a 3) r s t u v w at hh
    linarith only [hh]
  · intro h d
    rw [he]
    exact mul_nonneg (by norm_num) (h _ _ _)

theorem polynomial {ρ : Mat Sites} (h : ρ.PosSemidef) :
    APPT ρ ↔ scalar (Ordered.values h.isHermitian) false ∧
      scalar (Ordered.values h.isHermitian) true := by
  have hd := Ordered.descending h.isHermitian
  have hz : 0 ≤ Ordered.values h.isHermitian 8 := by
    simpa only [← Ordered.index_values,Equiv.apply_symm_apply] using h.eigenvalues_nonneg (Ordered.index.symm 8)
  rw [appt_iff h.isHermitian,feasible,scalar_iff hd hz,scalar_iff hd hz]

end E19.Hildebrand
