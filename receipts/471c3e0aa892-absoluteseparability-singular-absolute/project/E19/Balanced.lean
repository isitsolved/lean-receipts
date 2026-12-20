import E19.WidePPT
import Mathlib.Topology.Instances.Matrix
import E19.Path
import E19.Budget
import E19.Reduction
import E19.Normalized

/-!
# Three slices of a two-column isometry

The reduced matrix on Alice's space is the Gram matrix of the three
rows obtained by folding the column index onto Bob's side.
-/
noncomputable section
namespace E19.Balanced
open Matrix Frames Spectral
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev Frame (n : Type) := Matrix (Three × n) Two ℂ

def slab (V : Frame n) (i : Three) : Matrix n Two ℂ :=
  Matrix.of fun j k => V (i,j) k

def rowGram (V : Frame n) (i : Three) := (slab V i)ᴴ * slab V i

def foldRows (V : Frame n) : Matrix Three (n × Two) ℂ :=
  Matrix.of fun i b => V (i,b.1) b.2

def reduced (V : Frame n) : Mat Three := foldRows V * (foldRows V)ᴴ

def rotate (U : Mat Three) (V : Frame n) : Frame n := (U ⊗ₖ (1 : Mat n))*V

omit [DecidableEq n] [Fintype n] in
theorem part_frame (V : Frame n) (i j : Three) :
    part (V*Vᴴ) i j = slab V i * (slab V j)ᴴ := rfl

omit [DecidableEq n] in
theorem sum_gram {V : Frame n} (h : Vᴴ * V = 1) :
    rowGram V 0 + rowGram V 1 + rowGram V 2 = 1 := by
  rw [← h]
  ext i j
  simp only [rowGram,slab,Matrix.mul_apply,Matrix.add_apply,Matrix.of_apply,
    conjTranspose_apply,Fintype.sum_prod_type]
  rw [Fin.sum_univ_succ,Fin.sum_univ_two]
  simp [add_assoc]

omit [DecidableEq n] in
theorem diagonal_reduced (V : Frame n) (i : Three) :
    reduced V i i = (rowGram V i).trace := by
  simp only [reduced,foldRows,rowGram,slab,trace,diag_apply,Matrix.mul_apply,Matrix.of_apply,
    Fintype.sum_prod_type,conjTranspose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq n] in
theorem trace_reduced {V : Frame n} (h : Vᴴ * V = 1) : (reduced V).trace = 2 := by
  have he := congrArg Matrix.trace (sum_gram h)
  rw [trace_add,trace_add,trace_one] at he
  simp only [trace,diag_apply,diagonal_reduced,Fin.sum_univ_succ,
    Fin.succ_zero_eq_one]
  simpa [Two,add_assoc,trace,Fin.sum_univ_two] using he

theorem rotation {U : Mat Three} (hu : U ∈ unitaryGroup Three ℂ) :
    (U ⊗ₖ (1 : Mat n)) ∈ unitaryGroup (Three × n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff',star_eq_conjTranspose,conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul,left hu,conjTranspose_one,Matrix.one_mul,one_kronecker_one]

theorem rotated_iso {V : Frame n} (h : Vᴴ*V = 1) {U : Mat Three}
    (hu : U ∈ unitaryGroup Three ℂ) : (rotate U V)ᴴ * rotate U V = 1 := by
  rw [rotate,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Vᴴ,left (rotation hu),
    Matrix.mul_one,h]

theorem rotate_apply (U : Mat Three) (V : Frame n) (i : Three) (j : n) (k : Two) :
    rotate U V (i,j) k = ∑ l, U i l * V (l,j) k := by
  simp [rotate,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,mul_ite,ite_mul]

theorem reduced_action (U : Mat Three) (V : Frame n) :
    reduced (rotate U V) = U * reduced V * Uᴴ := by
  have e : foldRows (rotate U V) = U * foldRows V := by
    ext i ⟨j,k⟩
    exact rotate_apply U V i j k
  simp only [reduced,e,conjTranspose_mul,Matrix.mul_assoc]

theorem rotate_mul (U W : Mat Three) (V : Frame n) :
    rotate (U*W) V = rotate U (rotate W V) := by
  rw [rotate,rotate,rotate,← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.one_mul]

theorem undo {V : Frame n} {U : Mat Three} (hu : U ∈ unitaryGroup Three ℂ) {c r : ℝ}
    (hs : Separable (c • (1 : Joint Three n) + r • (rotate U V * (rotate U V)ᴴ))) :
    Separable (c • (1 : Joint Three n) + r • (V*Vᴴ)) := by
  let W := U ⊗ₖ (1 : Mat n)
  have h := hs.map Uᴴ (1 : Mat n)
  have he : Uᴴ ⊗ₖ (1 : Mat n) = Wᴴ := by simp [W,conjTranspose_kronecker]
  have hw : Wᴴ*W = 1 := left (rotation hu)
  rw [he] at h
  change Separable (Wᴴ * (c • 1 + r • (W*V*(W*V)ᴴ)) * Wᴴᴴ) at h
  rw [conjTranspose_conjTranspose, conjTranspose_mul, Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hw,Matrix.mul_smul,Matrix.smul_mul,
    ← Matrix.mul_assoc Wᴴ,← Matrix.mul_assoc Wᴴ, hw,Matrix.one_mul,← Matrix.mul_assoc V,
    Matrix.mul_assoc,hw,Matrix.mul_one] at h
  exact h

omit [DecidableEq n] in
theorem gram_cont {f : ℝ → Frame n} (hf : Continuous f) (i : Three) :
    Continuous (fun u => rowGram (f u) i) := by
  have h : Continuous (fun u => slab (f u) i) :=
    continuous_matrix fun x y => hf.matrix_elem (i,x) y
  exact h.matrix_conjTranspose.matrix_mul h

theorem rotate_cont {U : ℝ → Mat Three} (hu : Continuous U) (V : Frame n) :
    Continuous (fun u => rotate (U u) V) := by
  apply continuous_matrix
  rintro ⟨i,j⟩ k
  simp only [rotate_apply]
  exact continuous_finsetSum _ (fun l _ => (hu.matrix_elem i l).mul continuous_const)

end E19.Balanced

/-!
## A continuous cyclic path of flat three-by-three unitaries

The circle is parametrized rationally. At 0 the parameter is 1, and
at 1 it is a primitive cube root of unity. This changes the speed along
the arc without changing the endpoint permutation.
-/
namespace E19.Balanced
open Matrix Frames Spectral
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

variable {n : Type} [Fintype n] [DecidableEq n]

namespace Fourier

def phase (t : ℝ) : ℂ :=
  (1 + (((Real.sqrt 3*t : ℝ) : ℂ) * Complex.I)) /
  (1 - (((Real.sqrt 3*t : ℝ) : ℂ) * Complex.I))

theorem denominator (t : ℝ) :
    1 - (((Real.sqrt 3*t : ℝ) : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  simp at he

theorem numerator (t : ℝ) :
    1 + (((Real.sqrt 3*t : ℝ) : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  simp at he

theorem phase_cont : Continuous phase := by
  unfold phase
  apply Continuous.div _ _ denominator <;> fun_prop

theorem phase_unit (t : ℝ) : phase t * conj (phase t) = 1 := by
  unfold phase
  rw [map_div₀,map_add,map_sub,map_one,map_mul,Complex.conj_ofReal,Complex.conj_I,
    mul_neg, sub_neg_eq_add,← sub_eq_add_neg]
  rw [div_mul_div_comm, mul_comm (1- _), div_self (mul_ne_zero (numerator t) (denominator t))]

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

def ζ := phase 1

theorem quad : 1 + ζ + ζ^2 = 0 := by
  let z : ℂ := ((Real.sqrt 3*(1:ℝ) : ℝ) : ℂ) * Complex.I
  have h : z^2 = -3 := by
    unfold z
    rw [mul_pow,Complex.I_sq,← Complex.ofReal_pow,mul_one,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  have hd : 1-z ≠ 0 := denominator 1
  change 1 + (1+z)/(1-z) + ((1+z)/(1-z))^2 = 0
  field_simp
  linear_combination h

theorem cube : ζ^3 = 1 := by
  linear_combination (ζ-1)*quad

theorem fourth : ζ^4 = ζ := by
  rw [show 4 = 3+1 from rfl,pow_succ,cube,one_mul]

theorem conjugate : conj ζ = ζ^2 := by
  have h : ζ * conj ζ = 1 := phase_unit 1
  have hn : ζ ≠ 0 := left_ne_zero_of_mul (h.trans_ne one_ne_zero)
  exact mul_left_cancel₀ hn (by rw [h,← pow_succ',cube])

def root (i : Three) : ℂ := ζ^i.val

theorem root_unit (i : Three) : root i * conj (root i) = 1 := by
  rw [root,map_pow,← mul_pow,show ζ * conj ζ = 1 from phase_unit 1,one_pow]

theorem root_next (i : Three) : root (i+1) = root i * ζ := by
  fin_cases i
  · change ζ^1 = ζ^0*ζ
    ring
  · change ζ^2 = ζ^1*ζ
    ring
  · change ζ^0 = ζ^2*ζ
    rw [← pow_succ,cube,pow_zero]

theorem character (i j : Three) :
    1 + root i * conj (root j) + (root i * conj (root j))^2 =
      if i = j then 3 else 0 := by
  by_cases h : i = j
  · subst j
    rw [root_unit,if_pos rfl]
    norm_num
  rw [if_neg h]
  have e : root i * conj (root j) = ζ ∨ root i * conj (root j) = ζ^2 := by
    fin_cases i <;> fin_cases j <;>
      first | exact (h rfl).elim
            | norm_num [root,conjugate,← pow_mul,← pow_succ',← pow_succ,cube,fourth]
    · right
      ring
    · left
      rw [← pow_add,show 2+2=4 from rfl,fourth]
  rcases e with h|h <;> rw [h]
  · exact quad
  · rw [← pow_mul,show 2*2=4 from rfl,fourth]
    linear_combination quad

def wave (t : ℝ) : Mat Three :=
  Matrix.of fun i j => ((Real.sqrt (1/3) : ℝ) : ℂ) * (root i * phase t)^j.val

theorem wave_cont : Continuous wave := by
  apply continuous_matrix
  intro i j
  exact continuous_const.mul ((continuous_const.mul phase_cont).pow _)

theorem wave_next (i j : Three) : wave 1 i j = wave 0 (i+1) j := by
  simp only [wave,Matrix.of_apply,phase_zero,mul_one,root_next,ζ]

theorem entry (t : ℝ) (i j k : Three) :
    wave t i k * conj (wave t j k) = (1/3 : ℂ) * (root i * conj (root j))^k.val := by
  have hr : (((Real.sqrt (1/3) : ℝ) : ℂ))^2 = (1/3 : ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/3)]
    norm_num
  simp only [wave,Matrix.of_apply,map_mul,Complex.conj_ofReal,map_pow]
  rw [mul_mul_mul_comm,← pow_two,hr,← mul_pow,mul_mul_mul_comm (root i),phase_unit,mul_one]

theorem flat (t : ℝ) (i k : Three) : wave t i k * conj (wave t i k) = 1/3 := by
  rw [entry,root_unit,one_pow,mul_one]

theorem unitary (t : ℝ) : wave t ∈ unitaryGroup Three ℂ := by
  rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose]
  ext i j
  simp only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def,entry,
    ← Finset.mul_sum,Matrix.one_apply]
  have hs (x : ℂ) : ∑ k : Three, x^k.val = 1 + x + x^2 := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_two]
    change x^0+(x^1+x^2) = _
    ring
  rw [hs,character]
  split <;> norm_num

theorem uniform (d : Three → ℂ) (hd : (diagonal d).trace = 2) (t : ℝ) (i : Three) :
    (wave t * diagonal d * (wave t)ᴴ) i i = 2/3 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,conjTranspose_apply,Complex.star_def]
  have he (k : Three) : wave t i k * d k * conj (wave t i k) = d k * (1/3) := by
    rw [mul_comm (wave t i k),mul_assoc,flat]
  simp only [he,← Finset.sum_mul]
  rw [trace_diagonal] at hd
  rw [hd]
  ring

end Fourier
end E19.Balanced

/-!
## An Alice basis with equal row traces and two equal largest lengths

The square of a Bloch vector length is computed as 1 minus nine times
the determinant. This makes continuity independent of any choices of
eigenvalues or eigenvectors along the path.
-/
namespace E19.Balanced
open Matrix Frames Spectral
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

variable {n : Type} [Fintype n] [DecidableEq n]

theorem cyclic (f : Three → ℝ → ℝ) (hc : ∀ i, Continuous (f i))
    (h : ∀ i, f i 1 = f (i+1) 0) :
    ∃ (t : ℝ) (e : Equiv.Perm Three), f (e 0) t = f (e 1) t ∧ f (e 2) t ≤ f (e 0) t := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => f j 0)
    Finset.univ_nonempty
  have he : i+2+1 = i := by fin_cases i <;> rfl
  have h₀ : max (f (i+1) 0) (f (i+2) 0) ≤ f i 0 :=
    max_le (hi _ (Finset.mem_univ _)) (hi _ (Finset.mem_univ _))
  have h₁ : f i 1 ≤ max (f (i+1) 1) (f (i+2) 1) := by
    apply le_max_of_le_right
    rw [h,h,he]
    exact hi _ (Finset.mem_univ _)
  obtain ⟨t,_,ht⟩ := tie (hc i) (hc (i+1)) (hc (i+2)) h₀ h₁
  rcases ht with ht|ht
  · exact ⟨t,Equiv.addLeft i,by simpa using ht⟩
  · refine ⟨t,(Equiv.swap 1 2).trans (Equiv.addLeft i),?_⟩
    simpa [show (Equiv.swap 1 2) (0:Three) = 0 by decide] using ht

def lengthSq (M : Mat Two) := 1-9*M.det.re

def relabel (U : Mat Three) (e : Equiv.Perm Three) := U.submatrix e id

theorem relabel_unitary {U : Mat Three} (hu : U ∈ unitaryGroup Three ℂ) (e : Equiv.Perm Three) :
    relabel U e ∈ unitaryGroup Three ℂ := by
  rw [Matrix.mem_unitaryGroup_iff,star_eq_conjTranspose]
  ext i j
  change (U*Uᴴ) (e i) (e j) = (1 : Mat Three) i j
  rw [right hu]
  simp [Matrix.one_apply]

theorem relabel_gram (U : Mat Three) (e : Equiv.Perm Three) (V : Frame n) (i : Three) :
    rowGram (rotate (relabel U e) V) i = rowGram (rotate U V) (e i) := by
  have he : slab (rotate (relabel U e) V) i = slab (rotate U V) (e i) := by
    ext j k
    simp [slab,rotate_apply,relabel]
  rw [rowGram,he]
  rfl

structure Suitable (V : Frame n) : Prop where
  trace : ∀ i, (rowGram V i).trace = 2/3
  tie : lengthSq (rowGram V 0) = lengthSq (rowGram V 1)
  longest : lengthSq (rowGram V 2) ≤ lengthSq (rowGram V 0)

theorem choose_basis {V : Frame n} (h : Vᴴ*V = 1) :
    ∃ U : Mat Three, U ∈ unitaryGroup Three ℂ ∧ Suitable (rotate U V) := by
  have hr : (reduced V).IsHermitian := (Matrix.posSemidef_self_mul_conjTranspose _).isHermitian
  obtain ⟨W,hw,he⟩ := diagonalize hr
  let d := fun i => (hr.eigenvalues i : ℂ)
  have hd : (diagonal d).trace = 2 := by
    unfold d
    rw [← he, cycle hw, trace_reduced h]
  let T := rotate Wᴴ V
  have ht : reduced T = diagonal d := by
    rw [show T = rotate Wᴴ V from rfl,reduced_action,conjTranspose_conjTranspose]
    exact he
  let f := fun (i : Three) (t : ℝ) => lengthSq (rowGram (rotate (Fourier.wave t) T) i)
  have hc (i : Three) : Continuous (f i) := by
    have hg := gram_cont (rotate_cont Fourier.wave_cont T) i
    exact continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp hg.matrix_det))
  have hn (i : Three) : f i 1 = f (i+1) 0 := by
    have e : slab (rotate (Fourier.wave 1) T) i =
        slab (rotate (Fourier.wave 0) T) (i+1) := by
      ext j k
      simp only [slab,Matrix.of_apply,rotate_apply,Fourier.wave_next]
    simp only [f,rowGram,e]
  obtain ⟨t,e,h₁,h₂⟩ := cyclic f hc hn
  let U := Fourier.wave t * Wᴴ
  have hu : U ∈ unitaryGroup Three ℂ := mul_mem (Fourier.unitary t) (adj hw)
  refine ⟨relabel U e,relabel_unitary hu e,?_⟩
  have hg (i : Three) :
      rowGram (rotate (relabel U e) V) i = rowGram (rotate (Fourier.wave t) T) (e i) := by
    unfold U T
    rw [relabel_gram,rotate_mul]
  constructor
  · intro i
    rw [hg,← diagonal_reduced,reduced_action,ht]
    exact Fourier.uniform d hd t (e i)
  · rw [hg,hg]
    exact h₁
  · rw [hg,hg]
    exact h₂

end E19.Balanced
end

/-!
## Lengths and squared edge norms from two-dimensional Gram matrices

All formulas use only traces and determinants. The comparison of squared
operator norms is expressed directly in the positive semidefinite order.
-/
noncomputable section
namespace E19.Balanced
open Matrix Frames Spectral
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

variable {n : Type} [Fintype n] [DecidableEq n]

theorem spectrum {M : Mat Two} (hp : M.PosSemidef) :
    ∃ r w : ℝ, 0 ≤ w ∧ w ≤ r ∧ M ≤ r • 1 ∧
      M.trace.re = r+w ∧ (M*M).trace.re = r^2+w^2 ∧ M.det = ((r*w : ℝ) : ℂ) := by
  let d := hp.isHermitian.eigenvalues
  have hu : M ≤ max (d 0) (d 1) • 1 :=
    (sandwich hp.isHermitian (a := 0) hp.eigenvalues_nonneg
      (by intro i; fin_cases i; exact le_max_left _ _; exact le_max_right _ _)).2
  rw [real_trace hp.isHermitian, square_trace hp.isHermitian,
    hp.isHermitian.det_eq_prod_eigenvalues, Fin.sum_univ_two,Fin.sum_univ_two,Fin.prod_univ_two]
  rcases le_total (d 1) (d 0) with h|h
  · rw [max_eq_left h] at hu
    exact ⟨_,_,hp.eigenvalues_nonneg 1,h,hu,rfl,rfl,(Complex.ofReal_mul _ _).symm⟩
  · rw [max_eq_right h] at hu
    refine ⟨_,_,hp.eigenvalues_nonneg 0,h,hu,add_comm _ _,add_comm _ _,?_⟩
    rw [Complex.ofReal_mul,mul_comm]
    rfl

structure Row (M : Mat Two) (a : ℝ) : Prop where
  pos : M.PosSemidef
  trace : M.trace = 2/3
  length : lengthSq M = a

theorem Row.facts {M : Mat Two} {a : ℝ} (h : Row M a) :
    0 ≤ a ∧ a ≤ 1 ∧ M.det = (((1-a)/9 : ℝ) : ℂ) ∧
      (M*M).trace.re = 2*(1+a)/9 := by
  obtain ⟨r,w,hw,hr,_,ht,hs,hd⟩ := spectrum h.pos
  have e : a = 1 - 9*(r*w) := by
    rw [← h.length,lengthSq,hd,Complex.ofReal_re]
  have hu : r+w = 2/3 := by
    rw [← ht,h.trace]
    norm_num
  have hp := hw.trans hr
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith only [e,congrArg (fun x : ℝ => x^2) hu, sq_nonneg (r-w)]
  · nlinarith only [e,mul_nonneg hp hw]
  · rw [hd]
    congr 1
    linarith only [e]
  · nlinarith only [e,hs,congrArg (fun x : ℝ => x^2) hu]

theorem Row.tr {M : Mat Two} {a : ℝ} (h : Row M a) : M.trace.re = 2/3 := by
  rw [h.trace]
  norm_num

theorem overlap {A B C : Mat Two} {a b c : ℝ}
    (ha : Row A a) (hb : Row B b) (hc : Row C c) (hs : A+B+C = 1) :
    (A*B).trace.re = (2+c-a-b)/9 := by
  have hz : A+B = 1-C := eq_sub_of_add_eq hs
  have he := congrArg (fun M : Mat Two => (M*M).trace.re) hz
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul,Matrix.mul_one,trace_sub,trace_add,trace_mul_comm B A,
    Complex.add_re,Complex.sub_re,ha.facts.2.2.2,hb.facts.2.2.2,hc.facts.2.2.2,
    hc.tr,trace_one] at he
  norm_num [Two] at he
  linarith only [he]

theorem flip {Z : Matrix n Two ℂ} {r : ℝ} (hr : 0 ≤ r) (hz : Zᴴ*Z ≤ r • 1) :
    Z*Zᴴ ≤ r • 1 := by
  rcases hr.eq_or_lt with rfl|hr
  · rw [zero_smul] at hz
    have he := Matrix.conjTranspose_mul_self_eq_zero.mp
      (le_antisymm hz (Matrix.posSemidef_conjTranspose_mul_self _).nonneg)
    simp [he]
  have hu := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hz)).mul_mul_conjTranspose_same Z
  rw [Matrix.mul_sub,Matrix.sub_mul] at hu
  have h := sub_nonneg.mp hu.nonneg
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,← Matrix.mul_assoc,Matrix.mul_assoc
    (Z*Zᴴ)] at h
  have hp := Matrix.posSemidef_conjTranspose_mul_self (r • 1-Z*Zᴴ)
  have he : 0 ≤ r • (r • 1-Z*Zᴴ) := by
    convert add_nonneg hp.nonneg (sub_nonneg.mpr h) using 1
    simp only [conjTranspose_sub,conjTranspose_mul,conjTranspose_conjTranspose,
      conjTranspose_smul,conjTranspose_one,star_trivial,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one]
    module
  have hh := smul_nonneg (inv_nonneg.mpr hr.le) he
  rw [inv_smul_smul₀ hr.ne'] at hh
  exact sub_nonneg.mp hh

theorem edge_data (A B C : Matrix n Two ℂ) {a b c : ℝ}
    (ha : Row (Aᴴ*A) a) (hb : Row (Bᴴ*B) b) (hc : Row (Cᴴ*C) c)
    (hs : Aᴴ*A+Bᴴ*B+Cᴴ*C = 1) :
    ∃ r w : ℝ, 0 ≤ w ∧ w ≤ r ∧ (A*Bᴴ)ᴴ*(A*Bᴴ) ≤ r • 1 ∧
      r+w = (2+c-a-b)/9 ∧ r*w = (1-a)*(1-b)/81 := by
  let H := CFC.sqrt (Aᴴ*A)
  have hh : Hᴴ = H := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  have hh' : H*H = Aᴴ*A := CFC.sqrt_mul_sqrt_self _ ha.pos.nonneg
  let Z := B*H
  have ht : Zᴴ*Z = H*(Bᴴ*B)*H := by
    unfold Z
    rw [conjTranspose_mul,hh]
    simp only [Matrix.mul_assoc]
  obtain ⟨r,w,hw,hr,hu,htr,_,hd⟩ := spectrum (Matrix.posSemidef_conjTranspose_mul_self Z)
  refine ⟨r,w,hw,hr,?_,?_,?_⟩
  · have he : (A*Bᴴ)ᴴ*(A*Bᴴ) = Z*Zᴴ := by
      unfold Z
      rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,hh]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc H H, hh']
    rw [he]
    exact flip (hw.trans hr) hu
  · rw [← htr, ht,trace_mul_cycle,hh']
    exact overlap ha hb hc hs
  · have he : (Zᴴ*Z).det = (Aᴴ*A).det * (Bᴴ*B).det := by
      rw [ht,det_mul,det_mul,mul_right_comm,← det_mul,hh']
    rw [hd,ha.facts.2.2.1,hb.facts.2.2.1,← Complex.ofReal_mul,Complex.ofReal_inj] at he
    linarith only [he]

end E19.Balanced

/-!
## From the three Gram eigenvalue pairs to an identity allocation

The squared norms on the two shorter edges agree. The remaining scalar
inequality is precisely the balanced allocation lemma.
-/
namespace E19.Balanced
open Matrix Frames Spectral
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

variable {n : Type} [Fintype n] [DecidableEq n]

private theorem numerical {a c r w R W : ℝ}
    (hc : 0 ≤ c) (hca : c ≤ a) (ha : a ≤ 1)
    (hw : 0 ≤ w) (hr : w ≤ r) (hW : 0 ≤ W) (hR : W ≤ R)
    (hs : r+w = (2+c-a-a)/9) (hp : r*w = (1-a)*(1-a)/81)
    (hs' : R+W = (2+a-a-c)/9) (hp' : R*W = (1-a)*(1-c)/81) :
    Real.sqrt (27*r) + 27*R/2 ≤ 4 := by
  let x := Real.sqrt (3*c/4)
  let y := Real.sqrt (3-3*a+x^2)
  let z := 27*(R-W)/2
  let g := 27*(r-w)/2
  let D := a*c-c^2/4
  have ha0 := hc.trans hca
  have hr0 := hw.trans hr
  have hR0 := hW.trans hR
  have hg : g^2 = 9*(c-D) := by
    calc
      g^2 = (27/2)^2*((r+w)^2-4*(r*w)) := by unfold g; ring
      _ = _ := by rw [hs,hp]; unfold D; ring
  have hz : z^2 = 9*(a-D) := by
    calc
      z^2 = (27/2)^2*((R+W)^2-4*(R*W)) := by unfold z; ring
      _ = _ := by rw [hs',hp']; unfold D; ring
  have hx : 0 ≤ 3-3*a+x^2 := by linarith only [ha,sq_nonneg x]
  have hb := allocation (a := Real.sqrt a) (c := Real.sqrt c) (x := x) (y := y)
    (D := D) (z := z) (w := g) (A := Real.sqrt (27*R)) (C := Real.sqrt (27*r))
    (Real.sqrt_nonneg c) (Real.sqrt_le_sqrt hca)
    (by rw [Real.sq_sqrt ha0,show (4:ℕ)=2*2 from rfl,pow_mul,Real.sq_sqrt hc])
    (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt hc]; exact Real.sq_sqrt (by positivity))
    (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt ha0]; exact Real.sq_sqrt hx)
    (by rw [Real.sq_sqrt ha0]; exact hz)
    (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hr)) (by norm_num))
    (by rw [Real.sq_sqrt hc]; exact hg)
    (by rw [Real.sq_sqrt (by positivity),Real.sq_sqrt hc]; unfold z; linarith only [hs'])
    (Real.sqrt_nonneg _)
    (by rw [Real.sq_sqrt (by positivity),Real.sq_sqrt hc,Real.sq_sqrt ha0]
        unfold g
        linarith only [hs])
  rwa [Real.sq_sqrt (by positivity)] at hb

def factor : ℝ := 3*Real.sqrt 3

theorem factor_pos : 0 < factor := by unfold factor; positivity

theorem factor_squared : factor^2 = 27 := by
  rw [factor,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  norm_num

theorem scale_edge {T : Mat n} {r : ℝ} (h : Tᴴ*T ≤ r • 1) :
    (factor • T)ᴴ * (factor • T) ≤ (27*r) • 1 := by
  have e := smul_le_smul_of_nonneg_left h (sq_nonneg factor)
  rw [smul_smul,factor_squared] at e
  rw [conjTranspose_smul, star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    ← pow_two,factor_squared]
  exact e

theorem edge_bounds {V : Frame n} (h : Vᴴ*V = 1) (hv : Suitable V) :
    let T := fun i j => factor • part (V*Vᴴ) i j
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ C+B/2 ≤ 4 ∧
      (T 0 1)ᴴ * T 0 1 ≤ (C*C) • 1 ∧
      (T 0 2)ᴴ * T 0 2 ≤ (B/2*2) • 1 ∧
      (T 1 2)ᴴ * T 1 2 ≤ (B/2*2) • 1 := by
  let a := lengthSq (rowGram V 0)
  let c := lengthSq (rowGram V 2)
  have h₀ : Row (rowGram V 0) a :=
    ⟨Matrix.posSemidef_conjTranspose_mul_self _,hv.trace _,rfl⟩
  have h₁ : Row (rowGram V 1) a :=
    ⟨Matrix.posSemidef_conjTranspose_mul_self _,hv.trace _,hv.tie.symm⟩
  have h₂ : Row (rowGram V 2) c :=
    ⟨Matrix.posSemidef_conjTranspose_mul_self _,hv.trace _,rfl⟩
  have hsum := sum_gram h
  obtain ⟨r,w,hw,hr,he,hs,hp⟩ :=
    edge_data (slab V 0) (slab V 1) (slab V 2) h₀ h₁ h₂ hsum
  obtain ⟨R,W,hW,hR,hE,hS,hP⟩ :=
    edge_data (slab V 0) (slab V 2) (slab V 1) h₀ h₂ h₁ (by
      rw [add_right_comm]; exact hsum)
  obtain ⟨u,v,hv',hu,hf,hs',hp'⟩ :=
    edge_data (slab V 1) (slab V 2) (slab V 0) h₁ h₂ h₀ (by
      rw [add_comm _ ((slab V 0)ᴴ * _), ← add_assoc]; exact hsum)
  have heq : u = R := by
    have eh : (u-v)^2 = (R-W)^2 := by
      nlinarith only [hp',hP,congrArg (fun x : ℝ => x^2) (hs'.trans hS.symm)]
    have eh' := (sq_eq_sq₀ (sub_nonneg.mpr hu) (sub_nonneg.mpr hR)).mp eh
    linarith only [eh',hs',hS]
  have hr0 := hw.trans hr
  have hR0 := hW.trans hR
  have hb := numerical h₂.facts.1 hv.longest h₀.facts.2.1 hw hr hW hR hs hp hS hP
  refine ⟨Real.sqrt (27*r),27*R,by positivity,by positivity,hb,?_,?_,?_⟩
  · rw [← pow_two,Real.sq_sqrt (by positivity)]
    exact scale_edge he
  · rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact scale_edge hE
  · rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),← heq]
    exact scale_edge hf

end E19.Balanced

/-!
## A rank-two projection on a qutrit and any finite system

The balanced basis and three two-level contractions give absolute
separability at 3√3/4. The rank-one endpoint gives the weighted test.
-/
namespace E19.Balanced
open Matrix Frames Spectral
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

variable {n : Type} [Fintype n] [DecidableEq n]

open Factors

theorem assemble {V : Frame n} (h : Vᴴ*V = 1) (hv : Suitable V) :
    Separable ((4 : ℝ) • (1 : Joint Three n) + factor • (V*Vᴴ)) := by
  obtain ⟨C,B,hc,hb,hc',he,hf,hg⟩ := edge_bounds h hv
  have hp := Matrix.posSemidef_self_mul_conjTranspose V
  have hs := Boundary.contraction_nonneg (0 : Three) 1 hc hc he
  have hB := div_nonneg hb (by norm_num : (0:ℝ) ≤ 2)
  have ht := Boundary.contraction_nonneg (0 : Three) 2 hB (by norm_num) hf
  have hu := Boundary.contraction_nonneg (1 : Three) 2 hB (by norm_num) hg
  have hd (i : Three) : Separable (atom i i ⊗ₖ (factor • part (V*Vᴴ) i i)) :=
    separable_product (atom_pos i) ((hp.submatrix (i, ·)).smul factor_pos.le)
  have hr (i : Three) :=
    separable_product (atom_pos i)
      ((Matrix.PosSemidef.one (n := n) (R := ℂ)).smul (sub_nonneg.mpr hc'))
  have hsum := (((((((hs.add ht).add hu).add (hd 0)).add (hd 1)).add (hd 2)).add
    (hr 0)).add (hr 1))
  convert hsum using 1
  apply part_ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [block, Band.part_adj,hp.isHermitian.eq]
  all_goals module

theorem at_factor {V : Frame n} (h : Vᴴ*V = 1) :
    Separable ((4 : ℝ) • (1 : Joint Three n) + factor • (V*Vᴴ)) := by
  obtain ⟨U,hu,hv⟩ := choose_basis h
  exact undo hu (assemble (rotated_iso h hu) hv)

theorem pair {x y : Three × n → ℂ} (h : OrthoPair x y) :
    ASep ((4 : ℝ) • (1 : Joint Three n) + factor • (outer x x + outer y y)) := by
  intro U
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    right U.property,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,
    map_outer,map_outer,← cols_mul]
  exact at_factor (h.map U.property).gram

theorem projection {P : Joint Three n} (h : P.IsHermitian) (hi : P*P=P) (hr : P.rank = 2) :
    ASep ((4 : ℝ) • (1 : Joint Three n) + factor • P) := by
  obtain ⟨x,y,hxy,rfl⟩ := rank_two_frame h hi hr
  exact pair hxy

theorem weighted (hn : 3 ≤ Fintype.card n) {x y : Three × n → ℂ}
    (h : OrthoPair x y) {s t : ℝ} (ht : 0 ≤ t) (hst : t ≤ s)
    (hc : (s-t)/2+4*t/(3*Real.sqrt 3) ≤ 1) :
    ASep (Wide.state x y s t) := by
  have hp := Wide.positive hn (ht.trans hst) ht
  have h₁ := (Wide.absolute_single hn h.left).scale (sub_nonneg.mpr hst)
  have h₂ := (pair h).scale (div_nonneg ht factor_pos.le)
  change (s-t)/2+4*t/factor ≤ 1 at hc
  have h₃ := (absolute_one (m := Three) (n := n)).scale (sub_nonneg.mpr hc)
  have h₄ := (h₁.add h₂).add h₃
  rw [smul_add (t/factor),smul_smul (t/factor) factor,div_mul_cancel₀ _ factor_pos.ne'] at h₄
  apply ASep.scale _ (inv_nonneg.mpr hp.le)
  convert h₄ using 1
  simp only [spikes,div_eq_mul_inv]
  module

theorem rank_two (hn : 3 ≤ Fintype.card n) {P : Joint Three n}
    (h : P.IsHermitian) (hi : P*P=P) (hr : P.rank = 2) {t : ℝ} (ht : 0 ≤ t) :
    let ρ := (3*(Fintype.card n : ℝ)+2*t)⁻¹ • ((1 : Joint Three n) + t • P)
    ρ.PosSemidef ∧ ρ.trace = 1 ∧ (APPT ρ ↔ t ≤ Real.sqrt 2) ∧
      (t ≤ 3*Real.sqrt 3/4 → ASep ρ) := by
  obtain ⟨x,y,hxy,rfl⟩ := rank_two_frame h hi hr
  dsimp only
  rw [show 3*(Fintype.card n : ℝ)+2*t = 3*Fintype.card n+t+t by ring,smul_add t]
  change (Wide.state x y t t).PosSemidef ∧ (Wide.state x y t t).trace = 1 ∧
    (APPT (Wide.state x y t t) ↔ t ≤ Real.sqrt 2) ∧
    (t ≤ 3*Real.sqrt 3/4 → ASep (Wide.state x y t t))
  have hd := Wide.density hn hxy ht ht
  refine ⟨hd.1,hd.2,?_,?_⟩
  · rw [Wide.appt_iff hn hxy ht ht,Real.le_sqrt ht (by norm_num : (0:ℝ) ≤ 2)]
    constructor <;> intro he <;> linarith
  · intro ha
    apply weighted hn hxy ht le_rfl
    rw [sub_self,zero_div,zero_add,div_le_iff₀ (by positivity : 0 < 3*Real.sqrt 3)]
    linarith

end E19.Balanced

/-!
## Bounds for operators nonnegative on every product vector

The hypotheses here can be read directly as quadratic-form inequalities.
They imply block positivity by decomposing the two positive inputs into
their spectral sums. Each separable decomposition then gives a dual bound.
-/
namespace E19
open Matrix Frames Factors
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

namespace Witness
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

def product (x : m → ℂ) (y : n → ℂ) : m × n → ℂ := fun i => x i.1 * y i.2

def Test (W : Joint m n) : Prop :=
  ∀ x y, 0 ≤ (star (product x y) ⬝ᵥ (W *ᵥ product x y)).re

omit [DecidableEq m] [DecidableEq n] in
theorem pairing (W : Joint m n) (x : m → ℂ) (y : n → ℂ) :
    (W * (outer x x ⊗ₖ outer y y)).trace = star (product x y) ⬝ᵥ (W *ᵥ product x y) := by
  have he : outer x x ⊗ₖ outer y y = outer (product x y) (product x y) := by
    ext i j
    simp only [kroneckerMap_apply,outer_apply,product,map_mul]
    ring
  rw [he, ← outer_trace]
  unfold outer
  rw [Matrix.mul_vecMulVec]

theorem test_iff {W : Joint m n} : Test W ↔ BlockPositive W := by
  constructor
  · intro h A B ha hb
    obtain ⟨p,u,hp,_,rfl⟩ := Convex.spectral ha
    obtain ⟨q,v,hq,_,rfl⟩ := Convex.spectral hb
    rw [Convex.tensor_sums,Matrix.mul_sum,trace_sum,Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Matrix.mul_sum,trace_sum,Complex.re_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [Matrix.mul_smul,trace_smul,pairing,Complex.real_smul,Complex.re_ofReal_mul]
    exact mul_nonneg (mul_nonneg (hp i) (hq j)) (h _ _)
  · intro h x y
    rw [← pairing]
    exact h _ _ (outer_pos x) (outer_pos y)

theorem rank_two {P W : Joint Three n} (hw : Test W) (h : P.IsHermitian) (hi : P*P=P)
    (hr : P.rank = 2) :
    -(W*P).trace.re ≤ 4/(3*Real.sqrt 3)*W.trace.re := by
  have hs : Separable ((4:ℝ) • (1 : Joint Three n) + Balanced.factor • P) := by
    simpa using Balanced.projection h hi hr 1
  have he := (test_iff.mp hw).test hs
  rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul,trace_add,
    trace_smul,trace_smul,Complex.add_re,Complex.real_smul,Complex.real_smul,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul] at he
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < 3*Real.sqrt 3)]
  unfold Balanced.factor at he
  linarith only [he]

theorem rank_one (hn : 3 ≤ Fintype.card n) {W : Joint Three n} (hw : Test W)
    {x : Three × n → ℂ} (hx : star x ⬝ᵥ x = 1) :
    -(star x ⬝ᵥ (W *ᵥ x)).re ≤ W.trace.re/2 := by
  have he := (test_iff.mp hw).test (Wide.single hn hx)
  have hz : (W*outer x x).trace = star x ⬝ᵥ (W *ᵥ x) := by
    rw [← outer_trace]
    unfold outer
    rw [Matrix.mul_vecMulVec]
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, trace_add,trace_smul,hz,
    Complex.add_re,Complex.real_smul,Complex.re_ofReal_mul] at he
  linarith only [he]

theorem weighted {W : Joint Three Three} (hw : Test W) {x y : Sites → ℂ}
    (h : OrthoPair x y) {s t : ℝ} (ht : 0 ≤ t) (hst : t ≤ s) :
    -(W*spikes x y s t).trace.re ≤ threshold s t/2 * W.trace.re := by
  have he := (test_iff.mp hw).test (separable_threshold h ht hst)
  rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,trace_add,trace_smul,Complex.add_re,
    Complex.real_smul,Complex.re_ofReal_mul] at he
  linarith only [he]

end Witness
end E19
