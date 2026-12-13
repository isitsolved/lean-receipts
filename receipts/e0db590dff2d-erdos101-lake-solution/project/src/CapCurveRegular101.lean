import CapSmooth101
import CapGridRecord101

namespace CapCurveRegular101
open CapImplicit101 CapGridData101 CapArc101 CapGridPoly101 CapGridRecord101 CapSmooth101
open MvPolynomial
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {ι:Type} {n J D d k:ℕ} {E F:Finset ι} {role:Fin 4→ι→ℝ} {A X:ι→ℝ} {Y:ℝ→ℝ}

def OnRole (d:ℕ) (E:Finset ι) (X:ι→ℝ) (Y:ℝ→ℝ) : Prop :=
  ∃f:Poly, f≠0 ∧ f.totalDegree≤d ∧ ∀e∈E,ev f (X e) (Y (X e))=0

def Ready (d:ℕ) (E:Finset ι) (X A:ι→ℝ) (Y:ℝ→ℝ) : Prop :=
  ∃f:Poly, f≠0 ∧ f.totalDegree≤d ∧ ∀e∈E,Regular f (jet Y f (X e)) ∧
    (jet Y f (X e)).v ≠ 0 ∧ (jet Y f (X e)).u ≠ A e

theorem OnRole.sub (h:OnRole d E X Y) (hs:F⊆E) : OnRole d F X Y := by
  obtain ⟨f,hf,hg,hx⟩:=h
  exact ⟨f,hf,hg,fun e he=>hx e (hs he)⟩

theorem Ready.sub (h:Ready d E X A Y) (hs:F⊆E) : Ready d F X A Y := by
  obtain ⟨f,hf,hg,hx⟩:=h
  exact ⟨f,hf,hg,fun e he=>hx e (hs he)⟩

theorem Ready.widen (h:Ready d E X A Y) (le:d≤k) : Ready k E X A Y := by
  obtain ⟨f,hf,hg,hx⟩:=h
  exact ⟨f,hf,hg.trans le,hx⟩

theorem restrict (h:Record D n E role A Y) (hs:F⊆E) : Record D n F role A Y :=
  ⟨fun i=>(Finset.card_le_card (Finset.image_mono (role i) hs)).trans (h.size i),
   fun i j ne=>(h.pair i j ne).mono hs, fun i=>(h.slope i).mono hs,
   fun i j ne e he=>h.diff i j ne e (hs he),fun i j e he=>h.line i j e (hs he),
   fun i=>(h.thin i).sub (Finset.image_mono (role i) hs),
   fun i hi=>OnRole.sub (h.curve i hi) hs⟩
theorem fiber (h:Record D n E role A Y) (i:Fin 4) (T:Finset ℝ)
    (hs:F⊆E) (hx:∀e∈F,role i e∈T) : F.card≤n*T.card := by
  obtain ⟨j,hj⟩:=exists_ne i
  have h₁ : F.card ≤ ((E.image (role j)) ×ˢ T).card :=
    Finset.card_le_card_of_injOn (fun e=>(role j e,role i e))
      (fun e he=>Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (hs he),hx e he⟩)
      ((h.pair j i hj).mono hs)
  rw [Finset.card_product] at h₁
  exact h₁.trans (Nat.mul_le_mul_right _ (h.size j))

theorem tangent (h:Record D n E role A Y) (i:Fin 4) (u:ℝ→ℝ)
    (hs:F⊆E) (hx:∀e∈F,u (role i e)=A e) : F.card≤n := by
  apply le_trans _ (h.size i)
  apply Finset.card_le_card_of_injOn (role i) (fun e he=>Finset.mem_image_of_mem _ (hs he))
  intro a ha b hb eq
  apply h.slope i (hs ha) (hs hb)
  exact Prod.ext (by change A a=A b;rw [←hx a ha,←hx b hb,eq]) eq

theorem keep {M:ℕ} (large:2*J*M≤n) (den:n^2≤J*E.card)
    (hs:E.card≤F.card+n*M) : n^2≤2*J*F.card := by
  have a:=Nat.mul_le_mul_left n large
  have b:=Nat.mul_le_mul_left J hs
  nlinarith only [a,b,den]
theorem remove_flat (d J:ℕ) : ∃N:ℕ,∀{ι:Type} {n D:ℕ} {E:Finset ι}
    {role:Fin 4→ι→ℝ} {A:ι→ℝ} {Y:ℝ→ℝ}, N≤n → Record D n E role A Y →
    n^2≤J*E.card → ∀i:Fin 4,∀f:Poly, f≠0 → f.totalDegree≤d →
    (∀e∈E,Regular f (jet Y f (role i e))) →
    ∃F⊆E,n^2≤2*J*F.card ∧ Ready d F (role i) A Y := by
  obtain ⟨M,hM⟩:=bad_ordinates d
  refine ⟨2*J*(M+1),?_⟩
  intro ι n D E role A Y large h den i f nz deg reg
  obtain ⟨T,hT,flat⟩:=hM nz deg (h.thin i)
  let good :=fun e=>(jet Y f (role i e)).v ≠ 0 ∧ (jet Y f (role i e)).u ≠ A e
  let G:=E.filter good
  let B:=E.filter (fun e=>(jet Y f (role i e)).v=0)
  let C:=E.filter (fun e=>(jet Y f (role i e)).u=A e)
  have b:B.card≤n*M:=by
    apply le_trans _ (Nat.mul_le_mul_left _ hT)
    apply fiber h i T (Finset.filter_subset _ _)
    intro e he
    obtain ⟨he₁,he₂⟩:=Finset.mem_filter.mp he
    exact flat _ (Finset.mem_image_of_mem _ he₁) (reg e he₁) he₂
  have c:C.card≤n := tangent h i (fun t=>(jet Y f t).u) (Finset.filter_subset _ _)
    (fun _ he=>(Finset.mem_filter.mp he).2)
  have cover:E⊆G∪(B∪C):=by
    intro e he
    simp only [G,B,C,good,Finset.mem_union,Finset.mem_filter,he,true_and]
    tauto
  have loss:E.card≤G.card+n*(M+1):=by
    have q:=(Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    have r:=Finset.card_union_le B C
    rw [Nat.mul_add,Nat.mul_one]
    omega
  refine ⟨G,Finset.filter_subset _ _,keep large den loss,f,nz,deg,?_⟩
  intro e he
  obtain ⟨h₁,h₂⟩:=Finset.mem_filter.mp he
  exact ⟨reg e h₁,h₂⟩

theorem nonvertical (h:Record D n E role A Y)
    (den:n^2≤J*E.card) (large:J*d<n) (i:Fin 4)
    {f:Poly} (nz:f≠0) (deg:f.totalDegree≤d)
    (hit:∀e∈E,ev f (role i e) (Y (role i e))=0) :
    pderiv true f≠0 := by
  intro flat'
  have e : ∃x y:ℝ,ev f x y≠0 := by_contra (fun h=>nz (vanish (by simpa using h)))
  obtain ⟨x,t,ht⟩ := e
  obtain ⟨T,ht',hz⟩:=zeroes (horizontal deg t) ⟨x,ht⟩
  have h₁:E.card≤n*T.card:=fiber h i T (Finset.Subset.refl _) (by
    intro e he
    exact hz _ ((CapGridPoly101.flat flat' _ t _).trans (hit e he)))
  have h₂:=Nat.mul_le_mul_left J (h₁.trans (Nat.mul_le_mul_left n ht'))
  have h₃:=Nat.mul_lt_mul_of_pos_left large (show 0<n by omega)
  nlinarith only [den,h₂,h₃]
theorem regularize (d J:ℕ) : ∃K N:ℕ,0<K ∧ ∀{ι:Type} {n D:ℕ} {E:Finset ι}
    {role:Fin 4→ι→ℝ} {A:ι→ℝ} {Y:ℝ→ℝ}, N≤n → Record D n E role A Y →
    n^2≤J*E.card → ∀i:Fin 4,OnRole d E (role i) Y →
    ∃F⊆E,n^2≤K*F.card ∧ Ready d F (role i) A Y := by
  induction d generalizing J with
  | zero =>
    refine ⟨1,1,by decide,?_⟩
    intro ι n D E role A Y large h den i onrole
    obtain ⟨f,nz,deg,hit⟩:=onrole
    have hv:=nonvertical h den (d:=0) (by rw [Nat.mul_zero];omega) i nz deg hit
    exfalso
    apply hv
    rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero deg),pderiv_C]
  | succ d ih =>
    obtain ⟨K,N,hK,prior⟩:=ih (2*J)
    obtain ⟨L,finish⟩:=remove_flat (d+1) (2*J)
    refine ⟨K+2*(2*J),N+L+J*(d+1)+1,by omega,?_⟩
    intro ι n D E role A Y large h den i onrole
    obtain ⟨f,nz,deg,hit⟩:=onrole
    have hv:=nonvertical h den (d:=d+1) (by omega) i nz deg hit
    let fail:=fun e=>ev (pderiv true f) (role i e) (Y (role i e))=0
    let B:=E.filter fail
    let G:=E.filter (fun e=>¬ fail e)
    have tot:B.card+G.card=E.card:=Finset.card_filter_add_card_filter_not _
    by_cases bad:n^2≤2*J*B.card
    · have hs:B⊆E:=Finset.filter_subset _ _
      have hr:OnRole d B (role i) Y:=
        ⟨pderiv true f,hv,lower deg true,fun _ he=>(Finset.mem_filter.mp he).2⟩
      obtain ⟨F,sub,w,t⟩:=prior (by omega : N≤n) (restrict h hs) bad i hr
      exact ⟨F,sub.trans hs,w.trans (Nat.mul_le_mul_right _ (by omega)),t.widen (by omega)⟩
    have good:n^2≤2*J*G.card:=by rw [←tot] at den;nlinarith only [den,bad]
    have hs:G⊆E:=Finset.filter_subset _ _
    have hr:∀e∈G,Regular f (jet Y f (role i e)):=fun e he=>
      regular (hit e (hs he)) (Finset.mem_filter.mp he).2
    obtain ⟨F,sub,w,t⟩:=finish (by omega : L≤n) (restrict h hs) good i f nz deg hr
    exact ⟨F,sub.trans hs,w.trans (Nat.mul_le_mul_right _ (by omega)),t⟩
end
end CapCurveRegular101
#print axioms CapCurveRegular101.fiber
#print axioms CapCurveRegular101.tangent
#print axioms CapCurveRegular101.remove_flat
#print axioms CapCurveRegular101.nonvertical
#print axioms CapCurveRegular101.regularize
