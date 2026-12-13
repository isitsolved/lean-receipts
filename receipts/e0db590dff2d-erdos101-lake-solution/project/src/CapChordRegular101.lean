import CapChordSmooth101

namespace CapChordRegular101
open CapChordImplicit101 CapChordSmooth101 CapBandPoly101 CapChordData101
open MvPolynomial
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {ι:Type} {n J D d k:ℕ} {E F:Finset ι} {A X:ι→ℂ} {Y:ℂ→ℂ}

def Ready (d:ℕ) (E:Finset ι) (X A:ι→ℂ) (Y:ℂ→ℂ) : Prop :=
  ∃f:Poly, f≠0 ∧ f.totalDegree≤d ∧ ∀e∈E,Regular f (jet Y f (X e)) ∧
    (jet Y f (X e)).v ≠ 0 ∧ (jet Y f (X e)).u ≠ A e

theorem Ready.sub (h:Ready d E X A Y) (hs:F⊆E) : Ready d F X A Y := by
  obtain ⟨f,hf,hg,hx⟩:=h
  exact ⟨f,hf,hg,fun e he=>hx e (hs he)⟩

theorem Ready.widen (h:Ready d E X A Y) (le:d≤k) : Ready k E X A Y := by
  obtain ⟨f,hf,hg,hx⟩:=h
  exact ⟨f,hf,hg.trans le,hx⟩

structure Solo (D n:ℕ) (E:Finset ι) (X A:ι→ℂ) (Y:ℂ→ℂ) : Prop where
  nx:(E.image X).card≤n
  na:(E.image A).card≤n
  xa:Set.InjOn (fun e=>(X e,A e)) E
  thin:Thin D Y (E.image X)

theorem restrict (h:Solo D n E X A Y) (hs:F⊆E) : Solo D n F X A Y :=
  ⟨(Finset.card_le_card (Finset.image_mono X hs)).trans h.nx,
   (Finset.card_le_card (Finset.image_mono A hs)).trans h.na,h.xa.mono hs,
   h.thin.sub (Finset.image_mono X hs)⟩

theorem fiber (h:Solo D n E X A Y) (T:Finset ℂ)
    (hs:F⊆E) (hx:∀e∈F,X e∈T) : F.card≤n*T.card := by
  have h₁ : F.card ≤ (T ×ˢ E.image A).card :=
    Finset.card_le_card_of_injOn _ (fun e he=>Finset.mem_product.mpr
      ⟨hx e he, Finset.mem_image_of_mem _ (hs he)⟩) (h.xa.mono hs)
  rw [Finset.card_product,mul_comm] at h₁
  exact h₁.trans (Nat.mul_le_mul_right _ h.na)

theorem tangent (h:Solo D n E X A Y) (u:ℂ→ℂ)
    (hs:F⊆E) (hx:∀e∈F,u (X e)=A e) : F.card≤n := by
  apply le_trans _ h.nx
  apply Finset.card_le_card_of_injOn X (fun e he=>Finset.mem_image_of_mem _ (hs he))
  intro a ha b hb eq
  apply h.xa (hs ha) (hs hb)
  exact Prod.ext eq (by change A a=A b;rw [←hx a ha,←hx b hb,eq])

theorem keep {M:ℕ} (large:2*J*M≤n) (den:n^2≤J*E.card)
    (hs:E.card≤F.card+n*M) : n^2≤2*J*F.card := by
  have a:=Nat.mul_le_mul_left n large
  have b:=Nat.mul_le_mul_left J hs
  nlinarith only [a,b,den]
theorem remove_flat (D d J:ℕ) : ∃N:ℕ,∀{ι:Type} {n:ℕ} {E:Finset ι}
    {X A:ι→ℂ} {Y:ℂ→ℂ}, N≤n → Solo D n E X A Y →
    n^2≤J*E.card → ∀f:Poly, f≠0 → f.totalDegree≤d →
    (∀e∈E,Regular f (jet Y f (X e))) →
    ∃F⊆E,n^2≤2*J*F.card ∧ Ready d F X A Y := by
  obtain ⟨M,hM⟩:=bad_ordinates D d
  refine ⟨2*J*(M+1),?_⟩
  intro ι n E X A Y large h den f nz deg reg
  obtain ⟨T,hT,flat⟩:=hM nz deg h.thin
  let good :=fun e=>(jet Y f (X e)).v ≠ 0 ∧ (jet Y f (X e)).u ≠ A e
  let G:=E.filter good
  let B:=E.filter (fun e=>(jet Y f (X e)).v=0)
  let C:=E.filter (fun e=>(jet Y f (X e)).u=A e)
  have b:B.card≤n*M:=by
    apply le_trans _ (Nat.mul_le_mul_left _ hT)
    apply fiber h T (Finset.filter_subset _ _)
    intro e he
    obtain ⟨he₁,he₂⟩:=Finset.mem_filter.mp he
    exact flat _ (Finset.mem_image_of_mem _ he₁) (reg e he₁) he₂
  have c:C.card≤n := tangent h (fun t=>(jet Y f t).u) (Finset.filter_subset _ _)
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

theorem nonvertical (h:Solo D n E X A Y)
    (den:n^2≤J*E.card) (large:J*d<n)
    {f:Poly} (nz:f≠0) (deg:f.totalDegree≤d)
    (hit:∀e∈E,ev f (X e) (Y (X e))=0) :
    pderiv true f≠0 := by
  intro flat'
  have e : ∃x y:ℂ,ev f x y≠0 := witness nz
  obtain ⟨x,t,ht⟩ := e
  obtain ⟨T,ht',hz⟩:=(both deg).2 t ⟨x,ht⟩
  have h₁:E.card≤n*T.card:=fiber h T (Finset.Subset.refl _) (by
    intro e he
    exact hz _ ((CapChordSmooth101.flat flat' _ t _).trans (hit e he)))
  have h₂:=Nat.mul_le_mul_left J (h₁.trans (Nat.mul_le_mul_left n ht'))
  have h₃:=Nat.mul_lt_mul_of_pos_left large (show 0<n by omega)
  nlinarith only [den,h₂,h₃]
theorem regularize (D d J:ℕ) : ∃K N:ℕ,0<K ∧ ∀{ι:Type} {n:ℕ} {E:Finset ι}
    {X A:ι→ℂ} {Y:ℂ→ℂ}, N≤n → Solo D n E X A Y →
    n^2≤J*E.card → Curve d E X Y →
    ∃F⊆E,n^2≤K*F.card ∧ Ready d F X A Y := by
  induction d generalizing J with
  | zero =>
    refine ⟨1,1,by decide,?_⟩
    intro ι n E X A Y large h den onrole
    obtain ⟨f,nz,deg,hit⟩:=onrole
    have hv:=nonvertical h den (d:=0) (by rw [Nat.mul_zero];omega) nz deg hit
    exfalso
    apply hv
    rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero deg),pderiv_C]
  | succ d ih =>
    obtain ⟨K,N,hK,prior⟩:=ih (2*J)
    obtain ⟨L,finish⟩:=remove_flat D (d+1) (2*J)
    refine ⟨K+2*(2*J),N+L+J*(d+1)+1,by omega,?_⟩
    intro ι n E X A Y large h den onrole
    obtain ⟨f,nz,deg,hit⟩:=onrole
    have hv:=nonvertical h den (d:=d+1) (by omega) nz deg hit
    let fail:=fun e=>ev (pderiv true f) (X e) (Y (X e))=0
    let B:=E.filter fail
    let G:=E.filter (fun e=>¬ fail e)
    have tot:B.card+G.card=E.card:=Finset.card_filter_add_card_filter_not _
    by_cases bad:n^2≤2*J*B.card
    · have hs:B⊆E:=Finset.filter_subset _ _
      have hr:Curve d B X Y:=
        ⟨pderiv true f,hv,lower deg true,fun _ he=>(Finset.mem_filter.mp he).2⟩
      obtain ⟨F,sub,w,t⟩:=prior (by omega : N≤n) (restrict h hs) bad hr
      exact ⟨F,sub.trans hs,w.trans (Nat.mul_le_mul_right _ (by omega)),t.widen (by omega)⟩
    have good:n^2≤2*J*G.card:=by rw [←tot] at den;nlinarith only [den,bad]
    have hs:G⊆E:=Finset.filter_subset _ _
    have hr:∀e∈G,Regular f (jet Y f (X e)):=fun e he=>
      regular (hit e (hs he)) (Finset.mem_filter.mp he).2
    obtain ⟨F,sub,w,t⟩:=finish (by omega : L≤n) (restrict h hs) good f nz deg hr
    exact ⟨F,sub.trans hs,w.trans (Nat.mul_le_mul_right _ (by omega)),t⟩
end
end CapChordRegular101
#print axioms CapChordRegular101.fiber
#print axioms CapChordRegular101.tangent
#print axioms CapChordRegular101.remove_flat
#print axioms CapChordRegular101.nonvertical
#print axioms CapChordRegular101.regularize
