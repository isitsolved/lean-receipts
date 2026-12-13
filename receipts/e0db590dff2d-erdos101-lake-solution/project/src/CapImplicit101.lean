import CapFlex101
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace CapImplicit101
open CapFlex101 Filter MvPolynomial
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {α β : Type} {d : ℕ}
abbrev Poly := MvPolynomial Bool ℝ
def atXY {K:Type} (x y:K) : Bool→K := fun j => if j then y else x
def ev (p:Poly) (x y:ℝ) := eval (atXY x y) p
variable {a:β→α} {u:Ultrafilter β}


theorem support_bound (d:ℕ) :
    ∃ S:Finset (Bool →₀ ℕ),∀p:Poly,p.totalDegree≤d → p.support⊆S := by
  let ex : (Bool→Fin (d+1))→(Bool→₀ℕ) := fun w=>
    Finsupp.equivFunOnFinite.symm (fun i=>(w i).val)
  refine ⟨Finset.univ.image ex,?_⟩
  intro p hp s hs
  have h (i:Bool) : s i<d+1 :=
    Nat.lt_succ_of_le ((le_degreeOf_of_mem_support i hs).trans
      ((degreeOf_le_totalDegree p i).trans hp))
  refine Finset.mem_image.mpr ⟨fun i=>⟨s i,h i⟩,Finset.mem_univ _,?_⟩
  exact Finsupp.ext fun _=>rfl

theorem package (p:α→Poly) (hp:∀i,(p i).totalDegree≤d) :
    ∃P : MvPolynomial Bool (α→ℝ),∀i,MvPolynomial.map (Pi.evalRingHom _ i) P=p i := by
  obtain ⟨S,h⟩:=support_bound d
  refine ⟨∑t∈S,monomial t (fun i=>coeff t (p i)),fun i=>?_⟩
  rw [map_sum]
  simp only [map_monomial,Pi.evalRingHom_apply]
  refine Eq.trans ?_ (as_sum (p i)).symm
  have hi:=h (p i) (hp i)
  exact (Finset.sum_subset hi (fun t _ ht=>by simp [notMem_support_iff.mp ht])).symm

def out (u:Ultrafilter β) (a:β→α) (x y:β→ℝ)
    (p:MvPolynomial Bool (α→ℝ)) : Limit u :=
  g u (fun b=>ev (MvPolynomial.map (Pi.evalRingHom _ (a b)) p) (x b) (y b))

theorem chain (δ:Motion u a) (x y:β→ℝ) (p:MvPolynomial Bool (α→ℝ)) :
    δ (out u a x y p) =
      out u a x y (pderiv false p) * δ (g u x) + out u a x y (pderiv true p) * δ (g u y) := by
  have add (r s:MvPolynomial Bool (α→ℝ)) :
      out u a x y (r+s) = out u a x y r + out u a x y s := by
    simp only [out,ev,map_add]
    rfl
  have mul (r s:MvPolynomial Bool (α→ℝ)) :
      out u a x y (r*s) = out u a x y r * out u a x y s := by
    simp only [out,ev,map_mul]
    rfl
  have o : out u a x y 1=1 := by simp only [out,ev,map_one];rfl
  have z : out u a x y 0=0 := by simp only [out,ev,map_zero];rfl
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [pderiv_C,pderiv_C,z,zero_mul,zero_mul,add_zero]
    simp only [out,ev,map_C,eval_C,Pi.evalRingHom_apply]
    exact fixed u a δ c
  | add r s hr hs =>
    rw [add,map_add,map_add,map_add,add,add,hr,hs]
    ring
  | mul_X r i hr =>
    rw [mul,Derivation.leibniz,pderiv_mul,pderiv_mul,add,add,mul,mul,mul,mul,hr]
    have hx : out u a x y (X false) = g u x := by simp only [out,ev,map_X,eval_X];rfl
    have hy : out u a x y (X true) = g u y := by simp only [out,ev,map_X,eval_X];rfl
    cases i <;> simp [pderiv_X,hx,hy,z,o] <;> ring

structure Jet (F:Type) where
  x : F
  y : F
  u : F
  v : F

variable {K F : Type} [Field K] [Field F] [Algebra K F]
def Travels (δ:Derivation K F F) (j:Jet F) :=
  δ j.y = j.u * δ j.x ∧ δ j.u = j.v * δ j.x ∧ (δ j.x=0 → δ j.v=0)

def Regular (p:Poly) (j:Jet ℝ) : Prop :=
  let f := fun q => ev q j.x j.y
  f p=0 ∧ f (pderiv true p)≠0 ∧
    f (pderiv false p) + f (pderiv true p)*j.u=0 ∧
    f (pderiv false (pderiv false p)) + f (pderiv true (pderiv false p))*j.u +
    (f (pderiv false (pderiv true p)) + f (pderiv true (pderiv true p))*j.u)*j.u +
    f (pderiv true p)*j.v=0

def liftJet (u:Ultrafilter β) (j:β→Jet ℝ) : Jet (Limit u) :=
  ⟨g u (fun b=>(j b).x),g u (fun b=>(j b).y),
   g u (fun b=>(j b).u),g u (fun b=>(j b).v)⟩

theorem same {r s:β→ℝ} (h:∀b,r b=s b) : g u r=g u s := congrArg (g u) (funext h)
theorem diff {r s:β→ℝ} (h:∀b,r b≠s b) : g u r≠g u s := by
  intro eq
  obtain ⟨b,hb⟩:=(show ∀ᶠ b in (u:Filter β),r b=s b from Germ.coe_eq.mp eq).exists
  exact h b hb

theorem jet_eq {j:β→Jet ℝ} {p:α→Poly} {P:MvPolynomial Bool (α→ℝ)}
    (h:∀i,MvPolynomial.map (Pi.evalRingHom _ i) P=p i)
    (hj:∀b,Regular (p (a b)) (j b)) :
    let f := out u a (fun b=>(j b).x) (fun b=>(j b).y)
    let t := liftJet u j
    f P=0 ∧ f (pderiv true P)≠0 ∧
      f (pderiv false P) + f (pderiv true P)*t.u=0 ∧
      f (pderiv false (pderiv false P)) + f (pderiv true (pderiv false P))*t.u +
      (f (pderiv false (pderiv true P)) + f (pderiv true (pderiv true P))*t.u)*t.u +
      f (pderiv true P)*t.v=0 := by
  have l := fun b=>hj b
  simp only [Regular,←h,pderiv_map] at l
  exact ⟨same (u:=u) (r:=_) (s:=fun _=>0) (fun b=>(l b).1),
    diff (u:=u) (r:=_) (s:=fun _=>0) (fun b=>(l b).2.1),
    same (u:=u) (r:=_) (s:=fun _=>0) (fun b=>(l b).2.2.1),
    same (u:=u) (r:=_) (s:=fun _=>0) (fun b=>(l b).2.2.2)⟩

theorem travels (δ:Motion u a) (j:β→Jet ℝ) (p:α→Poly)
    (deg:∀t,(p t).totalDegree≤d) (hj:∀b,Regular (p (a b)) (j b)) :
    Travels δ (liftJet u j) := by
  obtain ⟨P,hP⟩ := package p deg
  let f := out u a (fun b=>(j b).x) (fun b=>(j b).y)
  let t := liftJet u j
  obtain ⟨h,hy,h₁,h₂⟩ := jet_eq (u:=u) hP hj
  change f P=0 at h
  change f (pderiv true P)≠0 at hy
  change f (pderiv false P) + f (pderiv true P)*t.u=0 at h₁
  change f (pderiv false (pderiv false P)) + f (pderiv true (pderiv false P))*t.u +
      (f (pderiv false (pderiv true P)) + f (pderiv true (pderiv true P))*t.u)*t.u +
      f (pderiv true P)*t.v=0 at h₂
  have dn (r:MvPolynomial Bool (α→ℝ)) :
      δ (f r) = f (pderiv false r)*δ t.x + f (pderiv true r)*δ t.y :=
    chain δ _ _ _
  have dy : δ t.y=t.u*δ t.x := by
    have dh:=congrArg δ h
    rw [map_zero,dn] at dh
    apply mul_left_cancel₀ hy
    linear_combination dh - δ t.x*h₁
  have du : δ t.u=t.v*δ t.x := by
    have dh:=congrArg δ h₁
    rw [map_zero,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,dn,dn,dy] at dh
    apply mul_left_cancel₀ hy
    linear_combination dh - δ t.x*h₂
  refine ⟨dy,du,?_⟩
  intro dx
  change δ t.x=0 at dx
  have dz (r:MvPolynomial Bool (α→ℝ)) : δ (f r)=0 := by
    rw [dn,dy,dx];ring
  have dh:=congrArg δ h₂
  simp only [map_zero,map_add,Derivation.leibniz,smul_eq_mul,dz,du,dx,mul_zero,zero_add,
    add_zero] at dh
  exact (mul_eq_zero.mp dh).resolve_left hy
end
end CapImplicit101
#print axioms CapImplicit101.support_bound
#print axioms CapImplicit101.package
#print axioms CapImplicit101.chain
#print axioms CapImplicit101.travels
