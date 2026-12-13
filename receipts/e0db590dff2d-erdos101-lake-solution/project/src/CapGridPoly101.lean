import CapGridData101
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Roots
namespace CapGridPoly101
open Filter Classical
noncomputable section

open CapImplicit101 MvPolynomial
variable {f:Poly} {D:ℕ} {x y:ℝ}

theorem vanish (h : ∀x y, ev f x y=0) : f=0 := by
  apply MvPolynomial.funext
  intro z
  rw [map_zero]
  have e : atXY (z false) (z true)=z := by funext j;cases j <;> rfl
  simpa only [ev,e] using h (z false) (z true)

theorem powers (hd:f.totalDegree≤D) {s:Bool→₀ℕ} (hs:s∈f.support) :
    s true + s false ≤ D := by
  have hh := (le_totalDegree hs).trans hd
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_bool] at hh

theorem lower (hd:f.totalDegree≤D) (j:Bool) :
    (pderiv j f).totalDegree≤D-1 := by
  conv_lhs => rw [f.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro s hs
  rw [pderiv_monomial]
  by_cases h:s j=0
  · simp [h]
  apply (totalDegree_monomial_le _ _).trans
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fintype.sum_bool]
  have := powers hd hs
  cases j <;> simp <;> omega

theorem pointwise (f:Poly) (A B:Polynomial ℝ) :
    let q := eval₂Hom Polynomial.C (atXY A B) f
    ∀ t, q.eval t=ev f (A.eval t) (B.eval t) := by
  dsimp only
  intro t
  induction f using MvPolynomial.induction_on with
  | C a => simp [ev]
  | add p q h k => simp only [ev,map_add,Polynomial.eval_add] at *;rw [h,k]
  | mul_X p i h =>
    simp only [ev,map_mul,Polynomial.eval_mul,eval₂Hom_X',eval_X] at *
    rw [h]
    cases i <;> rfl

theorem bound (hd:f.totalDegree≤D) (A B:Polynomial ℝ) (ha:A.natDegree≤1)
    (hb:B.natDegree≤1) : (eval₂Hom Polynomial.C (atXY A B) f).natDegree≤D := by
  conv_lhs => rw [f.as_sum,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s hs
  rw [eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp),Fintype.prod_bool]
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_C,zero_add]
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_pow,Polynomial.natDegree_pow]
  exact (Nat.add_le_add (by simpa [atXY] using Nat.mul_le_mul_left (s true) hb)
    (by simpa [atXY] using Nat.mul_le_mul_left (s false) ha)).trans (powers hd hs)

def Slice (h : ℝ→ℝ) (D:ℕ) := ∃p : Polynomial ℝ,p.natDegree≤D ∧ ∀x,p.eval x=h x

theorem vertical (hd:f.totalDegree≤D) (x:ℝ) : Slice (ev f x) D := by
  refine ⟨_,bound hd (Polynomial.C x) Polynomial.X (by simp) (by simp),fun y => ?_⟩
  rw [pointwise,Polynomial.eval_C,Polynomial.eval_X]

theorem horizontal (hd:f.totalDegree≤D) (y:ℝ) : Slice (fun x => ev f x y) D := by
  refine ⟨_,bound hd Polynomial.X (Polynomial.C y) (by simp) (by simp),fun x => ?_⟩
  rw [pointwise,Polynomial.eval_X,Polynomial.eval_C]

theorem zeroes {h:ℝ→ℝ} (hs:Slice h D) (hn:∃t,h t≠0) :
    ∃s:Finset ℝ,s.card≤D ∧ ∀t,h t=0 → t∈s := by
  obtain ⟨p,hp,he⟩ := hs
  obtain ⟨t,ht⟩ := hn
  have nz : p≠0 := fun hz => ht (by rw [←he,hz,Polynomial.eval_zero])
  exact ⟨p.roots.toFinset,(Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hp),
    fun x hx => Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nz).mpr ((he x).trans hx))⟩

theorem continuousX (f:Poly) (y:ℝ) : Continuous (fun x => ev f x y) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [ev];exact continuous_const
  | add p q h k => simp only [ev,map_add] at *;exact h.add k
  | mul_X p i h =>
    simp only [ev,map_mul,eval_X] at *
    apply h.mul
    cases i
    · exact continuous_id
    exact continuous_const

theorem derivative (f:Poly) (x y:ℝ) :
    HasDerivAt (fun t => ev f x t) (ev (pderiv true f) x y) y := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [ev,pderiv_C,map_zero,eval_C]
    exact hasDerivAt_const _ _
  | add p q h k =>
    simpa only [ev,map_add] using h.fun_add k
  | mul_X p i h =>
    have hy : HasDerivAt (fun u => ev (X i) x u) (ev (pderiv true (X i)) x y) y := by
      cases i
      · simp only [ev,eval_X,pderiv_X_of_ne (by decide : false≠true),map_zero]
        exact hasDerivAt_const _ _
      simp only [ev,eval_X,pderiv_X_self,map_one]
      exact hasDerivAt_id _
    simpa only [ev,pderiv_mul,map_mul,map_add] using h.fun_mul hy

def shift (p q:ℝ) (f:Poly) :=
  eval₂Hom C (atXY (X false) (C q + X true*(X false-C p))) f

theorem shifted (p q:ℝ) (f:Poly) (x m:ℝ) :
    ev (shift p q f) x m = ev f x (q+m*(x-p)) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [ev,shift]
  | add f g h k => simp only [ev,shift,map_add] at *;rw [h,k]
  | mul_X f i h =>
    simp only [ev,shift,map_mul,eval₂Hom_X',eval_X] at *
    rw [h]
    cases i <;> simp [atXY]

theorem shift_nz (p q:ℝ) (h:f≠0) : shift p q f ≠0 := by
  intro bad
  apply h
  apply vanish
  intro x y
  apply congrFun (g:=fun _ : ℝ => (0:ℝ))
    (Continuous.ext_on (dense_compl_singleton p) (continuousX f y) continuous_const ?_) x
  intro t ht
  have ne : t≠p := ht
  have eq := shifted p q f t ((y-q)/(t-p))
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ne),add_sub_cancel,bad] at eq
  change ev f t y=0
  rw [←eq]
  exact map_zero _

theorem shift_degree (p q:ℝ) (hd:f.totalDegree≤D) : (shift p q f).totalDegree ≤ 2*D := by
  have hq : (C q + X true*(X false-C p)).totalDegree ≤ 2 := by
    apply (totalDegree_add _ _).trans
    apply max_le (by simp)
    apply (totalDegree_mul _ _).trans
    have hh := totalDegree_sub (X false) (C p)
    simp only [totalDegree_X,totalDegree_C] at *
    omega
  unfold shift
  conv_lhs => rw [f.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro s hs
  rw [eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp),Fintype.prod_bool]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_mul _ _).trans
  apply (Nat.add_le_add (totalDegree_pow _ _) (totalDegree_pow _ _)).trans
  simp [atXY,totalDegree_X]
  have h' := Nat.mul_le_mul_left (s true) hq
  have := powers hd hs
  omega

theorem continuousY (f:Poly) (x:ℝ) : Continuous (ev f x) :=
  continuous_iff_continuousAt.mpr fun y => (derivative f x y).continuousAt

theorem flat (h:pderiv true f=0) (x a b:ℝ) : ev f x a=ev f x b := by
  apply is_const_of_deriv_eq_zero (f:=ev f x) (fun y => (derivative f x y).differentiableAt)
  intro y
  rw [(derivative f x y).deriv,h]
  exact map_zero _

theorem interval {a b z:ℝ} (hz:z∈Set.Icc a b) (hr:ev f x z=0) :
    0∈Set.uIcc (ev f x a) (ev f x b) ∨ ∃c∈Set.Icc a b,ev (pderiv true f) x c=0 := by
  by_cases ha : ev f x a=0
  · exact .inl (ha ▸ Set.left_mem_uIcc)
  by_cases hb : ev f x b=0
  · exact .inl (hb ▸ Set.right_mem_uIcc)
  have ax : a<z := lt_of_le_of_ne hz.1 (by rintro rfl;exact ha hr)
  have xb : z<b := lt_of_le_of_ne hz.2 (by rintro rfl;exact hb hr)
  let h := ev f x
  have cont := continuousY f x
  have rol (u v:ℝ) (hu:a≤u) (hv:v≤b) (huv:u<v) (he:h u=h v) :
      ∃c∈Set.Icc a b,ev (pderiv true f) x c=0 := by
    obtain ⟨c,hc,he'⟩ := exists_hasDerivAt_eq_zero (f':=ev (pderiv true f) x) huv
      cont.continuousOn he (fun t _ => derivative f x t)
    exact ⟨c,⟨hu.trans hc.1.le,hc.2.le.trans hv⟩,he'⟩
  have alt : 0∈Set.uIcc (h a) (h b) ∨ h a∈Set.uIcc (h z) (h b) ∨
      h b∈Set.uIcc (h a) (h z) := by
    simp only [h,Set.mem_uIcc,hr]
    grind
  rcases alt with ht|ht|ht
  · exact .inl ht
  · obtain ⟨t,ht,he⟩ := intermediate_value_uIcc (f:=h) cont.continuousOn ht
    rw [Set.uIcc_of_le xb.le] at ht
    exact .inr (rol a t le_rfl ht.2 (ax.trans_le ht.1) he.symm)
  obtain ⟨t,ht,he⟩ := intermediate_value_uIcc (f:=h) cont.continuousOn ht
  rw [Set.uIcc_of_le ax.le] at ht
  exact .inr (rol t b ht.1 le_rfl (ht.2.trans_lt xb) he)

theorem rectangle {a b c d:ℝ} (hx:x∈Set.Icc a b) (hy:y∈Set.Icc c d) (hr:ev f x y=0) :
    (∃t∈Set.Icc a b,ev f t c=0) ∨ (∃t∈Set.Icc a b,ev f t d=0) ∨
    (∃t∈Set.Icc c d,ev f a t=0) ∨
    (∃u∈Set.Icc a b,∃t∈Set.Icc c d,ev (pderiv true f) u t=0) := by
  rcases interval hy hr with h|⟨t,ht,e⟩
  · have alt : 0∈Set.uIcc (ev f a c) (ev f x c) ∨ 0∈Set.uIcc (ev f a d) (ev f x d) ∨
        0∈Set.uIcc (ev f a c) (ev f a d) := by
      simp only [Set.mem_uIcc] at h ⊢
      grind
    have aux (z:ℝ) (h:0∈Set.uIcc (ev f a z) (ev f x z)) : ∃t∈Set.Icc a b,ev f t z=0 := by
      obtain ⟨t,ht,he⟩ := intermediate_value_uIcc (continuousX f z).continuousOn h
      rw [Set.uIcc_of_le hx.1] at ht
      exact ⟨t,⟨ht.1,ht.2.trans hx.2⟩,he⟩
    rcases alt with h'|h'|h'
    · exact .inl (aux _ h')
    · exact .inr (.inl (aux _ h'))
    obtain ⟨t,ht,he⟩ := intermediate_value_uIcc (continuousY f a).continuousOn h'
    rw [Set.uIcc_of_le (hy.1.trans hy.2)] at ht
    exact .inr (.inr (.inl ⟨t,ht,he⟩))
  exact .inr (.inr (.inr ⟨x,hx,t,ht,e⟩))


end
end CapGridPoly101
#print axioms CapGridPoly101.powers
#print axioms CapGridPoly101.lower
#print axioms CapGridPoly101.vertical
#print axioms CapGridPoly101.horizontal
#print axioms CapGridPoly101.zeroes
#print axioms CapGridPoly101.derivative
#print axioms CapGridPoly101.shifted
#print axioms CapGridPoly101.shift_nz
#print axioms CapGridPoly101.shift_degree
#print axioms CapGridPoly101.rectangle
