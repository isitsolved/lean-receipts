import CapChordImplicit101

namespace CapChordFlatJets101
open CapBandPoly101 CapChordImplicit101 CapChordFlex101 Filter
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {K F α β : Type} [Field K] [Field F] [Algebra K F]
    {u:Ultrafilter β} {a:β→α}

def fixedField (δ:Derivation K F F) : Subfield F where
  carrier := {z | δ z=0}
  mul_mem' := by
    intro x y hx hy
    change δ x=0 at hx
    change δ y=0 at hy
    change δ (x*y)=0
    simp [Derivation.leibniz,hx,hy]
  one_mem' := δ.map_one_eq_zero
  add_mem' := by
    intro x y hx hy
    exact (map_add δ x y).trans (by rw [show δ x=0 from hx,show δ y=0 from hy,zero_add])
  zero_mem' := map_zero δ
  neg_mem' := fun {x} hx=>(map_neg δ x).trans (by rw [show δ x=0 from hx,neg_zero])
  inv_mem' := fun {x} hx=>(δ.leibniz_inv x).trans (by rw [show δ x=0 from hx,smul_zero])

def withConstants (δ:Derivation K F F) : Derivation (fixedField δ) F F where
  toFun := δ
  map_add' := map_add δ
  map_smul' := by
    intro r x
    change δ (r.val*x)=r.val*δ x
    rw [Derivation.leibniz,show δ r.val=0 from r.property,smul_eq_mul,smul_zero,add_zero]
  map_one_eq_zero' := δ.map_one_eq_zero
  leibniz' := δ.leibniz


open Polynomial in
theorem free [CharZero F] (δ:Derivation K F F) (x:F) (dx:δ x=1)
    (p:Polynomial (fixedField δ)) (h:aeval x p=0) : p=0 := by
  by_cases d:p.natDegree=0
  · rw [eq_C_of_natDegree_eq_zero d] at h ⊢
    rw [aeval_C] at h
    rw [(map_eq_zero_iff _ (algebraMap (fixedField δ) F).injective).mp h,map_zero]
  have eq:=congrArg (withConstants δ) h
  rw [Derivation.map_aeval,map_zero,smul_eq_mul,show withConstants δ x=1 from dx,mul_one] at eq
  exact (derivative_ne_zero.mpr d (free δ x dx p.derivative eq)).elim
termination_by p.natDegree
decreasing_by exact Polynomial.natDegree_derivative_lt d

def frozen (δ:Motion u a) : (α→ℂ)→+*(fixedField δ) where
  toFun c := ⟨g u (c ∘ a),fixed u a δ c⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' := by intros;rfl
  map_mul' := by intros;rfl

def pull (δ:Motion u a) (m c:fixedField δ) :
    MvPolynomial Bool (α→ℂ) →+* Polynomial (fixedField δ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (frozen δ))
    (atXY Polynomial.X (Polynomial.C m * Polynomial.X + Polynomial.C c))

theorem along (δ:Motion u a) (m c:fixedField δ)
    (M B x:β→ℂ) (hm:m.val=g u M) (hc:c.val=g u B)
    (p:MvPolynomial Bool (α→ℂ)) :
    Polynomial.aeval (g u x) (pull δ m c p) =
      out u a x (fun b=>M b*x b+B b) p := by
  have add (r s:MvPolynomial Bool (α→ℂ)) :
      out u a x (fun b=>M b*x b+B b) (r+s) =
        out u a x (fun b=>M b*x b+B b) r + out u a x (fun b=>M b*x b+B b) s := by
    simp only [out,ev,map_add]
    rfl
  have mul (r s:MvPolynomial Bool (α→ℂ)) :
      out u a x (fun b=>M b*x b+B b) (r*s) =
        out u a x (fun b=>M b*x b+B b) r * out u a x (fun b=>M b*x b+B b) s := by
    simp only [out,ev,map_mul]
    rfl
  induction p using MvPolynomial.induction_on with
  | C t =>
    simp only [pull,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,Polynomial.aeval_C,out,ev,
      MvPolynomial.map_C,MvPolynomial.eval_C]
    rfl
  | add r s hr hs => rw [map_add,map_add,hr,hs,add]
  | mul_X r i hr =>
    rw [map_mul,map_mul,hr,mul]
    congr 1
    simp only [pull,MvPolynomial.eval₂Hom_X',out,ev,MvPolynomial.map_X,MvPolynomial.eval_X]
    cases i
    · exact Polynomial.aeval_X _
    change Polynomial.aeval _ (Polynomial.C m * Polynomial.X + Polynomial.C c)=_
    rw [map_add,map_mul,Polynomial.aeval_C,Polynomial.aeval_X,Polynomial.aeval_C]
    change m.val * g u x+c.val=_
    rw [hm,hc]
    rfl

def Straight (f:Poly) (j:Jet ℂ) :=
  ∀s:ℂ,ev f s (j.u*s+(j.y-j.u*j.x))=0

structure Critical (d:ℕ) where
  f : Poly
  j : Jet ℂ
  deg : f.totalDegree≤d
  reg : Regular f j
  flat : j.v=0
  extra : ¬Straight f j

def spec {d:ℕ} (b:Critical d) := (⟨b.f,b.deg⟩:{p:Poly // p.totalDegree≤d})

theorem critical (d:ℕ) : Bounded (@spec d) (fun b=>b.j.x) := by
  apply bound
  intro U δ dx
  let j := liftJet U (@Critical.j d)
  let M := fun b:Critical d=>b.j.u
  let B := fun b:Critical d=>b.j.y-b.j.u*b.j.x
  have h : Travels δ j :=
    travels δ _ (fun r=>r.val) (fun r=>r.property) (fun b=>b.reg)
  have dv : j.v=0 := same (u:=U) (s:=fun _=>0) (fun b:Critical d=>b.flat)
  have dm : δ j.u=0 := by rw [h.2.1,dv,zero_mul]
  have db : δ (j.y-j.u*j.x)=0 := by
    rw [map_sub,Derivation.leibniz,dm,smul_zero,add_zero,h.1,smul_eq_mul,sub_self]
  let m : fixedField δ := ⟨j.u,dm⟩
  let c : fixedField δ := ⟨j.y-j.u*j.x,db⟩
  obtain ⟨P,hP⟩ := package (fun r:{p:Poly // p.totalDegree≤d}=>r.val) (fun r=>r.property)
  have e (x:Critical d→ℂ) :
      Polynomial.aeval (g U x) (pull δ m c P) =
        g U (fun b=>ev b.f (x b) (M b*x b+B b)) := by
    rw [along δ m c M B x rfl rfl P]
    simp only [out,hP]
    rfl
  have zero : pull δ m c P=0 := by
    apply free δ _ dx
    rw [e]
    refine same (u:=U) (s:=fun _=>0) ?_
    intro b
    dsimp only [M,B]
    rw [add_sub_cancel]
    exact b.reg.1
  have hh (b:Critical d) : ∃s:ℂ,ev b.f s (M b*s+B b)≠0 :=
    not_forall.mp b.extra
  choose x hx using hh
  have he:=e x
  rw [zero,map_zero] at he
  exact diff (u:=U) (s:=fun _=>0) hx he.symm
end
end CapChordFlatJets101
#print axioms CapChordFlatJets101.free
#print axioms CapChordFlatJets101.along
#print axioms CapChordFlatJets101.critical
