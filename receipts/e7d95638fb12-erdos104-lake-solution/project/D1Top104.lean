import D1Shape104
import Mathlib.Algebra.Polynomial.Roots

namespace Erdos104D1
open Finset Polynomial
noncomputable section
open scoped Classical
variable {K : Type} [Field K] [Infinite K] {ι : Type} {b d e : ℕ}

theorem gather (A : Finset ι) (n : ι → ℕ) (f : ι → K) (u : ι)
    (zero : ∀ t : K, t ≠ 0 → ∑ j ∈ A, f j*t^(n j) = 0) :
    ∑ j ∈ A.filter (fun j => n j=n u), f j=0 := by
  have idn : (∑ j ∈ A, C (f j) * X^(n j)) * X = (0 : K[X]) := by
    apply Polynomial.funext
    intro t
    simp only [eval_mul, eval_zero, eval_finsetSum, eval_pow, eval_X, eval_C]
    by_cases e : t=0
    · simp [e]
    rw [zero t e,zero_mul]
  have g := congrArg (fun p : K[X] => p.coeff (n u+1)) idn
  simp only [coeff_mul_X,finsetSum_coeff,coeff_C_mul_X_pow,coeff_zero] at g
  rw [sum_filter]
  simpa only [eq_comm (a:=n u)] using g

theorem diverse {c : Label d e → K} (nc : c ≠ 0) :
    ∃ z : Jet K, law c z ≠ 0 := by
  by_contra! a
  apply nc
  funext i
  let A := univ.filter (fun j : Label d e => j.2.2.val=i.2.2.val)
  let B := A.filter (fun j => j.2.1.val=i.2.1.val)
  let D := B.filter (fun j => j.1.2.val=i.1.2.val)
  have f (z w u : K) :
      ∑ j ∈ A, c j * z^j.1.1.val * w^j.1.2.val * u^j.2.1.val = 0 := by
    apply gather univ (fun j => j.2.2.val) _ i
    intro v _
    simpa only [law,mono4,mul_assoc] using a ((z,w),(u,v))
  have g (z w : K) : ∑ j ∈ B, c j * z^j.1.1.val * w^j.1.2.val = 0 :=
    gather A (fun j => j.2.1.val) _ i (fun u _ => f z w u)
  have h (z : K) : ∑ j ∈ D, c j * z^j.1.1.val = 0 :=
    gather B (fun j => j.1.2.val) _ i (fun w _ => g z w)
  have l := gather D (fun j => j.1.1.val) c i (fun z _ => h z)
  rw [sum_eq_single_of_mem i (by simp [A,B,D])] at l
  · exact l
  intro j hj ne
  simp only [A,B,D,mem_filter,mem_univ,true_and] at hj
  exact (ne (Prod.ext (Prod.ext (Fin.ext hj.2) (Fin.ext hj.1.2))
    (Prod.ext (Fin.ext hj.1.1.2) (Fin.ext hj.1.1.1)))).elim

def score (j : Label b b) := j.2.1.val+j.2.2.val

omit [Infinite K] in
theorem term (a q : K) (j k s : ℕ) (le : j+k ≤ s) :
    ((C q*X + C a)^k * X^j).coeff s = if j+k=s then q^k else 0 := by
  have m : (C q*X+C a).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp)
  split_ifs with h
  · rw [←h,Nat.add_comm,coeff_mul_X_pow]
    have t := coeff_pow_of_natDegree_le (m:=k) m
    simpa only [Nat.mul_one,coeff_add,coeff_C_mul,coeff_X,coeff_C,ite_true,one_ne_zero,
      ite_false,mul_one,add_zero] using t
  apply coeff_eq_zero_of_natDegree_lt
  apply lt_of_le_of_lt (natDegree_mul_le)
  rw [natDegree_X_pow,natDegree_pow]
  have r := Nat.mul_le_mul_left k m
  omega

def face (c : Label b b → K) (s : ℕ) (q z w : K) :=
  ∑ j ∈ univ.filter (fun j => score j=s), c j*z^j.1.1.val*w^j.1.2.val*q^j.2.2.val

theorem top {c : Label b b → K} {s : ℕ}
    (hi : ∀ j, c j≠0 → score j ≤ s)
    {z w q a : K} (null : ∀ u, law c ((z,w),(u,q*u+a)) = 0) :
    face c s q z w = 0 := by
  let p (j : Label b b) : K[X] :=
    C (c j*z^j.1.1.val*w^j.1.2.val) * ((C q*X+C a)^j.2.2.val * X^j.2.1.val)
  have idn : ∑ j, p j=0 := by
    apply Polynomial.funext
    intro u
    simp only [eval_finsetSum,p,eval_mul,eval_pow,eval_C,eval_X,eval_add,eval_zero]
    rw [←null u]
    apply sum_congr rfl
    intro i _
    simp only [mono4]
    ring
  have g := congrArg (fun f : K[X] => f.coeff s) idn
  rw [finsetSum_coeff,coeff_zero] at g
  rw [face,sum_filter]
  refine Eq.trans ?_ g
  refine sum_congr rfl fun j _ => ?_
  unfold p
  rw [coeff_C_mul]
  by_cases e : c j=0
  · simp [e]
  rw [term a q _ _ s (hi j e),score,mul_ite,mul_zero]

def Live (c : Label b b → K) (a : Jet K) :=
  ∃ x y, x^(3*b)*law c (psi a x y) ≠ 0

theorem faceNZ [CharZero K] {c : Label b b → K} {i : Label b b} (k : c i≠0) :
    ∃ t z w : K, t ≠ 0 ∧ face c (score i) (-4*t^2) z w ≠ 0 := by
  let A := univ.filter (fun j : Label b b => score j=score i)
  let B := A.filter (fun j => 2*j.2.2.val=2*i.2.2.val)
  let D := B.filter (fun j => j.1.2.val=i.1.2.val)
  by_contra! a
  have f (z w : K) : ∑ j ∈ B, c j*(-4)^j.2.2.val*z^j.1.1.val*w^j.1.2.val = 0 := by
    refine gather A (fun j => 2*j.2.2.val) _ i ?_
    intro t e
    refine Eq.trans ?_ (a t z w e)
    unfold face
    refine sum_congr rfl fun j _ => ?_
    rw [mul_pow,pow_mul]
    ring
  have g (z : K) : ∑ j ∈ D, c j*(-4)^j.2.2.val*z^j.1.1.val = 0 :=
    gather B (fun j => j.1.2.val) _ i (fun w _ => f z w)
  have h := gather D (fun j => j.1.1.val) (fun j => c j*(-4)^j.2.2.val) i (fun z _ => g z)
  rw [sum_eq_single_of_mem i (by simp [A,B,D])] at h
  · exact mul_ne_zero k (pow_ne_zero _ (by norm_num)) h
  intro j hj ne
  simp only [D,B,A,mem_filter] at hj
  have e := hj.1.1.1.2
  unfold score at e
  exact (ne (Prod.ext (Prod.ext (Fin.ext hj.2) (Fin.ext hj.1.2))
    (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))).elim

theorem obstruct [CharZero K] {c : Label b b → K} (k : c ≠ 0) :
    ∃ s : ℕ, ∃ x y q : K,
      (∃ z w : K, face c s q (z+x) (w+y) ≠ 0) ∧
      ∀ a : Jet K, ¬Live c a → face c s q (a.1.1+x) (a.1.2+y) = 0 := by
  obtain ⟨j,ne⟩ := Function.ne_iff.mp k
  obtain ⟨i,hi,h⟩ := (univ.filter fun j => c j≠0).exists_max_image score
    ⟨j,mem_filter.mpr ⟨mem_univ _,ne⟩⟩
  obtain ⟨t,z,w,l,f⟩ := faceNZ (mem_filter.mp hi).2
  refine ⟨score i,t⁻¹,4/t⁻¹,-4*t^2,⟨z-t⁻¹,w-4/t⁻¹,by simpa only [sub_add_cancel] using f⟩,?_⟩
  intro a g
  refine top (fun j j0 => h _ (mem_filter.mpr ⟨mem_univ _,j0⟩))
    (a:=a.2.2+4*a.2.1*t^2) ?_
  intro u
  have m : law c (psi a t⁻¹ u)=0 := by
    by_contra d
    exact g ⟨t⁻¹,u,mul_ne_zero (pow_ne_zero _ (inv_ne_zero l)) d⟩
  have eq : -4*t^2*u+(a.2.2+4*a.2.1*t^2)=a.2.2-4*(u-a.2.1)/(t⁻¹)^2 := by
    rw [inv_pow,div_inv_eq_mul]
    ring
  rw [eq]
  exact m

end
end Erdos104D1
#print axioms Erdos104D1.top
#print axioms Erdos104D1.diverse

#print axioms Erdos104D1.obstruct
