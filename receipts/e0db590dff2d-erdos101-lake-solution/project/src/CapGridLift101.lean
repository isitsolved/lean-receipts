import CapGridRecord101
import CapBackedAD101
namespace CapGridLift101
open Filter Classical
noncomputable section

open CapImplicit101 CapVal101 CapGridPoly101 MvPolynomial
set_option maxHeartbeats 500000
variable {d:ℕ} {c:ℕ→ℝ}

abbrev Vec := XYZ→ℝ
def expn (l:List XYZ) : XYZ→₀ℕ := Finsupp.equivFunOnFinite.symm (fun i => l.count i)
theorem cons_exp (i:XYZ) (l:List XYZ) : expn (i::l) = Finsupp.single i 1 + expn l := by
  ext j
  simp [expn,List.count_cons,Finsupp.single_apply]
  split <;> omega

theorem eval_exp (l:List XYZ) (x:Vec) (a:ℝ) :
    eval x (monomial (expn l) a) = word x l*a := by
  induction l with
  | nil =>
    have eq : expn []=0 := by ext; simp [expn]
    rw [eq,← C_apply,eval_C];simp [word]
  | cons i l ih =>
    rw [cons_exp,← one_mul a,← monomial_mul,← X, map_mul,eval_X,ih]
    simp [word,mul_assoc]

def hom (d:ℕ) (c:ℕ→ℝ) :=
  ∑j∈(plane d).cols.toFinset,monomial (expn ((plane d).mon j)) (c j)

theorem hom_nz (h:∃j∈(plane d).cols,c j≠0) : hom d c≠0 := by
  obtain ⟨i,hi,hc⟩ := h
  intro e
  let s := expn ((plane d).mon i)
  have main : coeff s (hom d c) = c i := by
    rw [hom,coeff_sum]
    rw [Finset.sum_eq_single_of_mem i (List.mem_toFinset.mpr hi)]
    · rw [coeff_monomial,if_pos rfl]
    intro j hj ne
    rw [coeff_monomial,if_neg]
    intro eq
    apply ne
    apply plane_unique d j i (List.mem_toFinset.mp hj) hi
    apply List.perm_iff_count.mpr
    intro k
    exact congrArg (fun (s:XYZ→₀ℕ) => s k) eq
  exact hc (by rw [←main,e,coeff_zero])

theorem hom_eval (x:Vec) : eval x (hom d c)=poly101 d c x := by
  unfold hom poly101 fs
  rw [map_sum,List.sum_toFinset _ (plane d).nd]
  simp only [eval_exp]

theorem hom_cont (f:MvPolynomial XYZ ℝ) (x y:ℝ) :
    Continuous (fun t:ℝ => eval ![x,y,t] f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp;exact continuous_const
  | add p q h k => simp only [map_add];exact h.add k
  | mul_X p i h =>
    simp only [map_mul,eval_X]
    apply h.mul
    fin_cases i
    · exact continuous_const
    · exact continuous_const
    exact continuous_id

structure Lens where
  u : ℝ
  v : ℝ
  t : ℝ

namespace Lens
variable (l:Lens)
def h (a:Vec) := a 2+l.u*a 0+l.v*a 1
def x (a:Vec) := (a 0+l.t*a 1)/l.h a
def y (a:Vec) := a 1/l.h a
def pre (x y:ℝ) : Vec := ![x-l.t*y,y,1-l.u*(x-l.t*y)-l.v*y]
def linear : XYZ→Poly :=
  ![X false-C l.t*X true,X true,1-C l.u*(X false-C l.t*X true)-C l.v*X true]
def translated (d:ℕ) (c:ℕ→ℝ) := eval₂Hom C l.linear (hom d c)

theorem lens_eq {a:Vec} (ha:l.h a≠0) (i:XYZ) :
    l.h a*l.pre (l.x a) (l.y a) i=a i := by
  fin_cases i <;> simp [x,y,pre] <;> field_simp <;> try unfold h
  all_goals ring

theorem coordinate (x y:ℝ) (i:XYZ) : CapImplicit101.ev (l.linear i) x y=l.pre x y i := by
  fin_cases i <;> simp [linear,CapImplicit101.ev,atXY,pre]

theorem point (x y:ℝ) (f:MvPolynomial XYZ ℝ) :
    CapImplicit101.ev (eval₂Hom C l.linear f) x y = eval (l.pre x y) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [CapImplicit101.ev]
  | add p q hp hq => simp only [CapImplicit101.ev,map_add] at *;rw [hp,hq]
  | mul_X p i hp =>
    have hh := l.coordinate x y i
    simp only [CapImplicit101.ev,eval₂Hom_X',map_mul,eval_X] at *
    rw [hp,hh]

theorem degree_one (i:XYZ) : (l.linear i).totalDegree≤1 := by
  have hx : ((X false:Poly)-C l.t*X true).totalDegree≤1 := by
    refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
    exact (totalDegree_mul _ _).trans (by simp)
  fin_cases i
  · exact hx
  · exact (totalDegree_X _).le
  change (1-C l.u*((X false:Poly)-C l.t*X true)-C l.v*X true).totalDegree≤1
  apply (totalDegree_sub _ _).trans
  refine max_le ?_ ((totalDegree_mul _ _).trans (by simp))
  apply (totalDegree_sub _ _).trans
  exact max_le (by simp) ((totalDegree_mul _ _).trans (by simpa))

theorem degree_word (p:List XYZ) (a:ℝ) :
    (eval₂Hom C l.linear (monomial (expn p) a)).totalDegree ≤ p.length := by
  induction p with
  | nil =>
    have eq : expn []=0 := by ext; simp [expn]
    rw [eq,←C_apply,eval₂Hom_C];simp
  | cons i p ih =>
    rw [cons_exp,← one_mul a,←monomial_mul,←X,map_mul,eval₂Hom_X',List.length_cons,Nat.add_comm]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (l.degree_one i) ih)

theorem degree (d:ℕ) (c:ℕ→ℝ) : (l.translated d c).totalDegree≤d := by
  unfold translated hom
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro j hj
  exact (l.degree_word _ _).trans ((plane d).degree _ (List.mem_toFinset.mp hj)).le

theorem row {a:Vec} (ha:l.h a≠0) (p:List XYZ) :
    word a p=l.h a ^ p.length * word (l.pre (l.x a) (l.y a)) p := by
  induction p with
  | nil => simp [word]
  | cons i p ih =>
    simp only [word,List.map_cons,List.prod_cons,List.length_cons,pow_succ] at *
    rw [ih]
    nth_rw 1 [←l.lens_eq ha i]
    ring

theorem scaled {a:Vec} (ha:l.h a≠0) (d:ℕ) (c:ℕ→ℝ) :
    poly101 d c a=l.h a^d*CapImplicit101.ev (l.translated d c) (l.x a) (l.y a) := by
  rw [translated,point,hom_eval]
  unfold poly101 fs
  rw [←List.sum_toFinset _ (plane d).nd,←List.sum_toFinset _ (plane d).nd,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [row l ha,(plane d).degree _ (List.mem_toFinset.mp hj),mul_assoc]

theorem nonzero (hc:∃j∈(plane d).cols,c j≠0) : l.translated d c ≠ 0 := by
  intro e
  apply hom_nz hc
  apply MvPolynomial.funext
  intro a
  rw [map_zero]
  have eq : (fun t:ℝ => eval ![a 0,a 1,t] (hom d c)) = (fun _ => 0) := by
    apply Continuous.ext_on (dense_compl_singleton (-(l.u*a 0+l.v*a 1)))
      (hom_cont _ _ _) continuous_const
    intro t ht
    have hn : l.h ![a 0,a 1,t]≠0 := by
      intro h0
      change t+l.u*a 0+l.v*a 1=0 at h0
      apply ht
      exact show t=-(l.u*a 0+l.v*a 1) by linarith
    dsimp only
    rw [hom_eval,l.scaled hn,e,CapImplicit101.ev,map_zero,mul_zero]
  have lift : ![a 0,a 1,a 2]=a := by ext i;fin_cases i <;> rfl
  have hit := congrFun eq (a 2)
  rwa [lift] at hit

theorem vanishes {a:Vec} (ha:l.h a≠0) (hz:poly101 d c a=0) :
    CapImplicit101.ev (l.translated d c) (l.x a) (l.y a)=0 :=
  (mul_eq_zero.mp ((l.scaled ha d c).symm.trans hz)).resolve_left (pow_ne_zero _ ha)
end Lens


end
end CapGridLift101
#print axioms CapGridLift101.hom_nz
#print axioms CapGridLift101.hom_eval
#print axioms CapGridLift101.Lens.point
#print axioms CapGridLift101.Lens.degree
#print axioms CapGridLift101.Lens.scaled
#print axioms CapGridLift101.Lens.nonzero
#print axioms CapGridLift101.Lens.vanishes
