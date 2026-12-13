import CapChordAnchors101

namespace CapChordDual101
open CapBandPoly101 CapChordImplicit101 CapChordData101 CapChordWeb101 CapChordSmooth101
open CapChordLaw101
noncomputable section
open Classical Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {ι α β:Type} {E F G:Finset ι} {n m D J L p K:ℕ}
  {X Z P b:ι→ℂ} {Y:ℂ→ℂ} {f g:Poly}

variable {U T:Finset ℂ} {r s t:ℂ→ℂ} {u v w:ℂ}

structure Lin where
  a:ℂ
  b:ℂ
  c:ℂ

def Lin.val (q:Lin) (Y:ℂ→ℂ) (x:ℂ) := q.a*x+q.b*Y x+q.c
def Aff (Y:ℂ→ℂ) (r:ℂ→ℂ) := ∃q:Lin,∀x,q.val Y x=r x

theorem Aff.sub (hr:Aff Y r) (hs:Aff Y s) : Aff Y (fun x=>r x-s x):=by
  obtain ⟨q,hq⟩:=hr
  obtain ⟨p,hp⟩:=hs
  refine ⟨⟨q.a-p.a,q.b-p.b,q.c-p.c⟩,?_⟩
  intro x;dsimp only;rw [←hq,←hp]
  simp only [Lin.val]
  ring

theorem Aff.scale (hr:Aff Y r) (c:ℂ) : Aff Y (fun x=>c*r x):=by
  obtain ⟨q,hq⟩:=hr
  refine ⟨⟨c*q.a,c*q.b,c*q.c⟩,?_⟩
  intro x;dsimp only;rw [←hq]
  simp only [Lin.val]
  ring

theorem Aff.div (hr:Aff Y r) (c:ℂ) : Aff Y (fun x=>r x/c):=by
  simpa only [div_eq_inv_mul] using hr.scale c⁻¹

theorem opposite (Y:ℂ→ℂ) (g:Poly) (s:ℂ→ℂ) (z:ℂ) :
    Aff Y (fun x=>-tang Y g s z x):=by
  let u:=(jet Y g z).u
  refine ⟨⟨-s z*u,s z,s z*(u*z-Y z)⟩,?_⟩
  intro x
  simp only [Lin.val,tang,u]
  ring

structure Form where
  A:Lin
  B:Lin
  C:Lin

def Form.val (H:Form) (Y:ℂ→ℂ) (x z:ℂ) :=
  H.A.val Y x*z+H.B.val Y x*Y z+H.C.val Y x
def Fits (H:Form) (Y:ℂ→ℂ) (f:Poly) (r:ℂ→ℂ) (x:ℂ) :=
  H.A.val Y x=r x*(jet Y f x).u ∧ H.B.val Y x= -r x ∧
  H.C.val Y x=r x*(Y x-(jet Y f x).u*x)
theorem Fits.eval {H:Form} {x:ℂ} (h:Fits H Y f r x) (z:ℂ) :
    H.val Y x z=tang Y f r x z:=by
  rw [Form.val,h.1,h.2.1,h.2.2,tang];ring

theorem tang_eq (hl:linear E X Z Y f g r s) {x z:ℂ} (h:neighbor E X Z x z) :
    -tang Y g s z x=tang Y f r x z:=by
  obtain ⟨i,hi,rfl,rfl⟩:=h
  linear_combination -(hl.2 i hi)
theorem interpolate (hl:linear E X Z Y f g r s) (tri:Tri Y u v w)
    (h:∀i∈F,neighbor E X Z (X i) u ∧ neighbor E X Z (X i) v ∧ neighbor E X Z (X i) w) :
    ∃H:Form,∀x∈F.image X,Fits H Y f r x:=by
  let R (z x:ℂ):= -tang Y g s z x
  let l:=slope Y u v
  let t:=Y w-Y u-l*(w-u)
  let q (x:ℂ):=(R v x-R u x)/(v-u)
  let b (x:ℂ):=(R w x-R u x-(w-u)*q x)/t
  let a (x:ℂ):=q x-l*b x
  let c (x:ℂ):=R u x-u*a x-Y u*b x
  have hr (z:ℂ):Aff Y (R z):=opposite Y g s z
  have hq:Aff Y q:=((hr v).sub (hr u)).div _
  have hb:Aff Y b:=(((hr w).sub (hr u)).sub (hq.scale _)).div _
  have ha:Aff Y a:=hq.sub (hb.scale _)
  have hc:Aff Y c:=((hr u).sub (ha.scale _)).sub (hb.scale _)
  obtain ⟨A,eA⟩:=ha
  obtain ⟨B,eB⟩:=hb
  obtain ⟨C,eC⟩:=hc
  refine ⟨⟨A,B,C⟩,?_⟩
  intro x hx
  obtain ⟨i,hi,eq⟩:=mem_image.mp hx
  obtain ⟨x₁,x₂,x₃⟩:=h i hi
  rw [eq] at x₁ x₂ x₃
  have p:R u x=tang Y f r x u:=tang_eq hl x₁
  have p':R v x=tang Y f r x v:=tang_eq hl x₂
  have p'':R w x=tang Y f r x w:=tang_eq hl x₃
  have ne:=sub_ne_zero.mpr tri.1
  have e:l*(v-u)=Y v-Y u:=div_mul_cancel₀ _ ne
  have qv:q x=r x*((jet Y f x).u-l):=by
    unfold q
    rw [p',p,div_eq_iff ne,tang,tang]
    linear_combination r x * e
  have bv:b x= -r x:=by
    unfold b
    rw [p'',p,qv,div_eq_iff (show t≠0 from tri.2),tang,tang]
    unfold t
    ring
  have av:a x=r x*(jet Y f x).u:=by unfold a;rw [qv,bv];ring
  refine ⟨(eA x).trans av,(eB x).trans bv,(eC x).trans ?_⟩
  unfold c
  rw [av,bv,p,tang]
  ring
end
end CapChordDual101
#print axioms CapChordDual101.opposite
#print axioms CapChordDual101.Fits.eval
#print axioms CapChordDual101.interpolate
