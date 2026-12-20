import A49.Capped

/-!
# A quadratic trace bound

Q is a subprojection of P. Two coordinate masks M and N distinguish
the positive and negative parts of a remaining witness. We estimate
the size of Q using traces involving P alone.
-/

noncomputable section
namespace A49.Frob
open Matrix
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

structure Projection (X : Matrix ι ι ℂ) : Prop where
  herm : X.IsHermitian
  idem : X * X = X

def pair (X Y : Matrix ι ι ℂ) := (X * Y).trace.re
def quad (X Y Z W : Matrix ι ι ℂ) := (X * Y * Z * W).trace.re

variable {X Y Z W : Matrix ι ι ℂ}

omit [DecidableEq ι] in
lemma rot (X Y Z W : Matrix ι ι ℂ) : quad X Y Z W = quad W X Y Z := by
  unfold quad
  rw [trace_mul_comm (X * Y * Z)]
  simp only [Matrix.mul_assoc]

omit [DecidableEq ι] in
lemma flip (hx : X.IsHermitian) (hy : Y.IsHermitian) (hz : Z.IsHermitian)
    (hw : W.IsHermitian) : quad X Y Z W = quad X W Z Y := by
  rw [rot,rot,rot]
  have h := Matrix.trace_conjTranspose (X * W * Z * Y)
  -- Reverse the word using the adjoint, then take the real part.
  have ht := congrArg Complex.re h
  simp only [conjTranspose_mul, hy.eq, hz.eq, hw.eq, hx.eq, Matrix.mul_assoc,
    Complex.star_def, Complex.conj_re] at ht
  simpa only [quad,Matrix.mul_assoc] using ht

omit [DecidableEq ι] in
lemma positive (hx : Projection X) (hz : Projection Z) (hy : Y.IsHermitian) :
    0 ≤ quad X Y Z Y := by
  have h := (Complex.nonneg_iff.mp
    (Matrix.posSemidef_self_mul_conjTranspose (X * Y * Z)).trace_nonneg).1
  have he : X * Y * Z * (X * Y * Z)ᴴ = X * Y * Z * Y * X := by
    rw [conjTranspose_mul,conjTranspose_mul,hx.herm.eq,hy.eq,hz.herm.eq,
      ← Matrix.mul_assoc, Matrix.mul_assoc (X * Y) Z Z,hz.idem,← Matrix.mul_assoc]
  rw [he,trace_mul_comm _ X] at h
  simp only [← Matrix.mul_assoc,hx.idem] at h
  exact h

lemma Projection.compl (hx : Projection X) : Projection (1 - X) := by
  constructor
  · show (1 - X)ᴴ = 1 - X
    rw [conjTranspose_sub,conjTranspose_one,hx.herm.eq]
  · rw [sub_mul,mul_sub X,mul_one,hx.idem,sub_self,sub_zero,one_mul]

lemma Projection.diff (hx : Projection X) (hy : Projection Y) (hl : X * Y = X)
    (hr : Y * X = X) : Projection (Y - X) := by
  constructor
  · show (Y - X)ᴴ = Y - X
    rw [conjTranspose_sub,hy.herm.eq,hx.herm.eq]
  · rw [sub_mul,mul_sub,mul_sub,hy.idem,hl,hr,hx.idem,sub_self,sub_zero]

lemma upper (hx : Projection X) (hy : Projection Y) (hz : Projection Z) :
    quad X Y X Z ≤ pair X Z := by
  have h := positive hy.compl hz hx.herm
  rw [rot] at h
  simp only [quad,mul_sub,mul_one,hx.idem,sub_mul,trace_sub,Complex.sub_re] at h
  exact sub_nonneg.mp h

lemma lower (hx : Projection X) (hy : Projection Y) :
    4 * pair X Y - X.trace.re ≤ 4 * quad X Y X Y := by
  have ha : ((2:ℂ) • Y - 1).IsHermitian := by
    show ((2:ℂ) • Y - 1)ᴴ = (2:ℂ) • Y - 1
    simp [hy.herm.eq]
  have h := positive hx hx ha
  have hr : (X * Y * X).trace = (X * Y).trace := by
    rw [trace_mul_cycle,hx.idem]
  simp only [quad,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,hx.idem,
    trace_sub,trace_smul,smul_eq_mul,hr,Complex.sub_re,Complex.mul_re,Complex.re_ofNat,
    Complex.im_ofNat,zero_mul,sub_zero] at h
  unfold quad pair
  linarith

lemma mixed (hx : Projection X) (hy : Projection Y) (hz : Projection Z)
    (hw : Projection W) :
    8 * quad X Y Z W ≤ 6 * quad X Y Z Y + 3 * pair X W := by
  have ha : ((3:ℂ) • Y - (2:ℂ) • W).IsHermitian := by
    show ((3:ℂ) • Y - (2:ℂ) • W)ᴴ = (3:ℂ) • Y - (2:ℂ) • W
    simp [hy.herm.eq,hw.herm.eq]
  have h := positive hx hz ha
  have he := flip hx.herm hw.herm hz.herm hy.herm
  have hu : quad X W Z W ≤ pair X W := by
    rw [rot,show pair X W = pair W X by unfold pair; rw [trace_mul_comm]]
    rw [rot,rot]
    exact upper hw hz hx
  have hp := positive hx hz hw.herm
  simp only [quad,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    trace_sub,trace_smul,smul_eq_mul,Complex.sub_re,Complex.mul_re,Complex.re_ofNat,
    Complex.im_ofNat,zero_mul,sub_zero] at h
  unfold quad at *
  linarith only [h,he,hu,hp]

theorem bound {P Q M N : Matrix ι ι ℂ} (hp : Projection P) (hq : Projection Q)
    (hl : Q * P = Q) (hr : P * Q = Q) (hm : Projection M) (hn : Projection N)
    (hs : Q.trace.re ≤ 2 * pair Q M - 2 * pair Q N) :
    11 * Q.trace.re ≤ 12 * quad P M P M - 16 * quad P M P N + 16 * pair P M := by
  let R := P - Q
  have hd : Projection R := hq.diff hp hl hr
  have he : Q + R = P := by simp [R]
  have split (Y : Matrix ι ι ℂ) (hy : Projection Y) :
      quad P M P Y = quad Q M Q Y + quad R M R Y + 2 * quad Q M R Y := by
    have h : quad R M Q Y = quad Q M R Y := by
      rw [rot,rot,flip hq.herm hy.herm hd.herm hm.herm]
    rw [← he]
    simp only [quad,add_mul,mul_add,trace_add,Complex.add_re] at h ⊢
    linarith
  have ht : pair P M = pair Q M + pair R M := by
    rw [← he]
    simp only [pair,add_mul,trace_add,Complex.add_re]
  have hg : quad R M R N ≤ pair R M := by
    rw [rot,rot]
    exact upper hd hn hm
  linarith only [split M hm,split N hn,ht,hs,hg,lower hq hm,positive hd hd hm.herm,
    upper hq hm hn,mixed hq hm hd hn]

end A49.Frob
end
