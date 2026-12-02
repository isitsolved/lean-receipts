import SineFold
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

namespace ErdosPolynomial
open Real Finset
noncomputable def rectangle (A B : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ range (A+1), ∑ j ∈ range (B+1), z^(i*j)

theorem rectangle_comm (a b : ℕ) (z : ℂ) : rectangle a b z=rectangle b a z := by
  unfold rectangle
  rw [sum_comm]
  simp_rw [Nat.mul_comm]

theorem rectangle_im (a b : ℕ) (θ : ℝ) :
  (rectangle a b (Complex.exp ((θ:ℂ)*Complex.I))).im=rect a b θ := by
  have imag (i j : ℕ) : ((Complex.exp ((θ:ℂ)*Complex.I))^(i*j)).im=sin ((j:ℝ)*((i:ℝ)*θ)) := by
    rw [←Complex.exp_nat_mul,show ((i*j:ℕ):ℂ)*((θ:ℂ)*Complex.I)=(((j:ℝ)*((i:ℝ)*θ):ℝ):ℂ)*Complex.I by push_cast;ring,Complex.exp_ofReal_mul_I_im]
  unfold rectangle rect sineRow
  rw [Complex.im_sum]
  simp_rw [Complex.im_sum,imag]
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero,zero_mul,mul_zero,sin_zero,Finset.sum_const_zero,add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_range_succ']
  simp

private theorem full_boundary (m a b : ℕ) (hm : 0<m) (z : ℂ) (order : z^m=1)
    (boundary : foldSide m b=0) : 0 < (rectangle a b z).re := by
  have modlt := Nat.mod_lt b hm
  have bd : b%m=0 ∨ b%m=m-1 := by unfold foldSide at boundary;omega
  have cap : ∃ q, b+1=m*q ∨ b+1=m*q+1 := by
    have div := Nat.mod_add_div b m
    rcases bd with h|h
    · exact ⟨b/m,Or.inr (by omega)⟩
    · exact ⟨b/m+1,Or.inl (by rw [Nat.mul_add,Nat.mul_one];omega)⟩
  obtain ⟨q,hq⟩ := cap
  have row (i : ℕ) : 0 ≤ (∑ j ∈ range (b+1),z^(i*j)).re := by
    simp_rw [pow_mul]
    let x:=z^i
    change 0 ≤ (∑ j ∈ range (b+1),x^j).re
    by_cases one : x=1
    · simp [one];positivity
    have xm : x^m=1 := by unfold x;rw [←pow_mul,Nat.mul_comm,pow_mul,order,one_pow]
    have fact := geom_sum_mul x (b+1)
    have xn : x^(m*q)=1 := by rw [pow_mul,xm,one_pow]
    rcases hq with hq|hq
    · rw [hq,xn,sub_self] at fact
      have zero := (mul_eq_zero.mp fact).resolve_right (sub_ne_zero.mpr one)
      simp [hq,zero]
    · rw [hq,pow_succ,xn,one_mul] at fact
      have val : (∑ j ∈ range (m*q+1), x^j)=1 := mul_right_cancel₀ (sub_ne_zero.mpr one) (fact.trans (one_mul _).symm)
      simp [hq,val]
  unfold rectangle
  rw [Complex.re_sum]
  apply Finset.sum_pos' (fun i _ => row i)
  exact ⟨0,by simp,by simp; positivity⟩

theorem rectangle_nonzero (a b m : ℕ) (hm : 0<m) :
    rectangle a b (Complex.exp (2*π*Complex.I/(m:ℂ))) ≠ 0 := by
  let θ : ℝ := 2*π/m
  let z := Complex.exp (2*π*Complex.I/(m:ℂ))
  have root : z^m=1 := (Complex.isPrimitiveRoot_exp m hm.ne').pow_eq_one
  have from_re (c d : ℕ) (hd : foldSide m d=0) : rectangle c d z ≠ 0 := by
    have positive:=full_boundary m c d hm z root hd
    rintro h
    simp [h] at positive
  by_cases lowa : foldSide m a=0
  · change rectangle a b z ≠ 0
    rw [rectangle_comm];exact from_re b a lowa
  by_cases lowb : foldSide m b=0
  · exact from_re a b lowb
  have mp : (0:ℝ)<m := by exact_mod_cast hm
  have abound:=fold_bound (a:=a) hm
  have bbound:=fold_bound (a:=b) hm
  have highm : (2:ℝ)<m := by exact_mod_cast (show 2<m by omega)
  have per : (m:ℝ)*θ=2*π := by dsimp [θ];field_simp
  have zθ : z=Complex.exp ((θ:ℂ)*Complex.I) := by dsimp [z,θ];push_cast;congr 1;ring
  have rhs : 0<rect (foldSide m a) (foldSide m b) θ := by
    apply rect_pos (θ:=θ) _ _ (by dsimp [θ];positivity) ((div_lt_iff₀ mp).mpr (by nlinarith [mul_lt_mul_of_pos_right highm Real.pi_pos])) (by omega) (by omega)
    · dsimp [θ];rw [←mul_div_assoc]; apply (div_le_iff₀ mp).mpr
      have aa : (2:ℝ)*(foldSide m a:ℕ)≤m := by exact_mod_cast abound.le
      nlinarith [mul_le_mul_of_nonneg_right aa Real.pi_pos.le]
    · dsimp [θ];rw [←mul_div_assoc]; apply (div_le_iff₀ mp).mpr
      have bb : (2:ℝ)*(foldSide m b:ℕ)≤m := by exact_mod_cast bbound.le
      nlinarith [mul_le_mul_of_nonneg_right bb Real.pi_pos.le]
  have high : 0<(rectangle a b z).im := by rw [zθ,rectangle_im,rect_fold a b m hm θ per];exact rhs
  intro hz
  change rectangle a b z=0 at hz
  simp [hz] at high

noncomputable def rectPoly (a b : ℕ) : Polynomial ℚ :=
 ∑ i ∈ range (a+1), ∑ j ∈ range (b+1), Polynomial.X^(i*j)

theorem no_cyclotomic_factor (a b m : ℕ) (hm : 0<m) : ¬Polynomial.cyclotomic m ℚ ∣ rectPoly a b := by
  let z:=Complex.exp (2*π*Complex.I/(m:ℂ))
  have prim : IsPrimitiveRoot z m := Complex.isPrimitiveRoot_exp m hm.ne'
  have eq : Polynomial.aeval z (rectPoly a b)=rectangle a b z := by simp [rectPoly,rectangle]
  rintro ⟨g,e⟩
  have zero : Polynomial.aeval z (Polynomial.cyclotomic m ℚ)=0 := by
    rw [Polynomial.aeval_def,Polynomial.eval₂_eq_eval_map,Polynomial.map_cyclotomic,←Polynomial.IsRoot.def]
    exact prim.isRoot_cyclotomic hm
  exact rectangle_nonzero a b m hm (by rw [←eq,e,map_mul,zero,zero_mul])

#print axioms rectangle_nonzero
#print axioms no_cyclotomic_factor
end ErdosPolynomial
