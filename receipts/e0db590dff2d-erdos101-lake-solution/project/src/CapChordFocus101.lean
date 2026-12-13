import CapChordDiagonal101

namespace CapChordDual101
open CapBandPoly101 CapChordImplicit101 CapChordData101 CapChordWeb101 CapChordSmooth101
open CapChordLaw101
noncomputable section
open Classical Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {ι α β:Type} {E F G:Finset ι} {n m D J L p K:ℕ}
  {X Z P b:ι→ℂ} {Y:ℂ→ℂ} {f g:Poly}

open CapChordFlex101
variable {r:ℂ→ℂ} {H:Form}

structure Focus (D:ℕ) where
  p:Poly
  deg:p.totalDegree≤D
  a:ℂ
  b:ℂ
  c:ℂ
  j:Jet ℂ
  reg:Regular p j
  bend:j.v≠0
  unit:c-a*j.x≠0
  eq:a*j.y+b+(c-a*j.x)*j.u=0

def spec (t:Focus D) := ((⟨t.p,t.deg⟩:{p:Poly // p.totalDegree≤D}),t.a,t.b,t.c)

theorem bounded (D:ℕ) : Bounded (@spec D) (fun t=>t.j.x):=by
  apply bound
  intro U δ dx
  let j:=liftJet U (@Focus.j D)
  let a:=g U (@Focus.a D)
  let b:=g U (@Focus.b D)
  let c:=g U (@Focus.c D)
  have da:δ a=0:=fixed U spec δ (fun w=>w.2.1)
  have db:δ b=0:=fixed U spec δ (fun w=>w.2.2.1)
  have dc:δ c=0:=fixed U spec δ (fun w=>w.2.2.2)
  have t:Travels δ j:=travels δ _ (fun r=>r.1.val) (fun r=>r.1.property) (fun s=>s.reg)
  have eq:a*j.y+b+(c-a*j.x)*j.u=0:=
    same (u:=U) (s:=fun _=>0) (fun w:Focus D=>w.eq)
  have nz:c-a*j.x≠0:=diff (u:=U) (s:=fun _=>0) (fun w:Focus D=>w.unit)
  have bend:j.v≠0:=diff (u:=U) (s:=fun _=>0) (fun w:Focus D=>w.bend)
  change δ j.x=1 at dx
  have e:=congrArg δ eq
  simp only [map_add,map_sub,Derivation.leibniz,smul_eq_mul,da,db,dc,t.1,t.2.1,dx,map_zero] at e
  apply mul_ne_zero nz bend
  linear_combination e

theorem avoid (D J:ℕ) : ∃N:ℕ,∀{ι:Type} {n:ℕ} {E:Finset ι} {X Z P b:ι→ℂ}
    {Y:ℂ→ℂ} {f:Poly} {r:ℂ→ℂ} {H:Form},N≤n → n^2≤J*E.card →
    Record D n E X Z P b Y → Smooth D E X P Y f →
    (∀x∈E.image X,r x≠0) → (∀x∈E.image X,Fits H Y f r x) → ¬Alternating H:=by
  obtain ⟨M,bound'⟩:=bounded D
  refine ⟨J*M+1,?_⟩
  intro ι n E X Z P b Y f r H hn den recd sm nz fit ha
  obtain ⟨T,ht,cover⟩:=bound' (⟨f,sm.deg⟩,H.A.b,H.A.c,H.B.c)
  have sub:E.image X⊆T:=by
    intro x hx
    obtain ⟨i,hi,hx'⟩:=mem_image.mp hx
    subst x
    have hr:=nz (X i) (mem_image_of_mem _ hi)
    obtain ⟨a,b',_⟩:=fit (X i) (mem_image_of_mem _ hi)
    obtain ⟨aa,ab,bb⟩:=ha
    rw [Lin.val,aa,zero_mul,zero_add] at a
    rw [Lin.val,bb,zero_mul,add_zero] at b'
    have e:H.B.c-H.A.b*X i= -r (X i):=by
      linear_combination b' - X i * ab
    have h₀:H.B.c-H.A.b*X i≠0:=by rw [e];exact neg_ne_zero.mpr hr
    let j:=jet Y f (X i)
    have eq:H.A.b*j.y+H.A.c+(H.B.c-H.A.b*j.x)*j.u=0:=by
      change H.A.b*Y (X i)+H.A.c+(H.B.c-H.A.b*X i)*(jet Y f (X i)).u=0
      rw [a,e]
      ring
    exact cover ⟨f,sm.deg,H.A.b,H.A.c,H.B.c,j,sm.reg i hi,sm.bend i hi,h₀,eq⟩ rfl
  have ub:E.card≤M*n:=by
    apply le_trans _ (Nat.mul_le_mul ht recd.nz)
    rw [←card_product]
    exact card_le_card_of_injOn _ (fun _ hi=>mem_product.mpr
      ⟨sub (mem_image_of_mem _ hi),mem_image_of_mem _ hi⟩) recd.xz
  have l:=den.trans (Nat.mul_le_mul_left J ub)
  rw [sq,←Nat.mul_assoc] at l
  exact (not_le.mpr (show J*M<n from hn)) (Nat.le_of_mul_le_mul_right l (by omega : 0<n))
end
end CapChordDual101
#print axioms CapChordDual101.bounded
#print axioms CapChordDual101.avoid
