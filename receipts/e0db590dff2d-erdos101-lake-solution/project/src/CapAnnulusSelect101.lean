import CapAnnulusAxis101
import CapGridTrim101

namespace CapAnnulusSelect101
open CapAnnulusAxis101 CapProbe101
open CapGridCount101 (group in_group size)
noncomputable section
open Classical Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {ι:Type} {n J D d k m p:ℕ} {E F:Finset ι} {X Z P a:ι→ℂ} {Y:ℂ→ℂ}
def count (E:Finset ι) (P:ι→ℂ) (x:ℂ) := (E.filter (fun e=>P e=x)).card

theorem trim (den:n^2≤J*E.card) (size:(E.image P).card≤n) :
    ∃F⊆E,n^2≤2*J*F.card ∧ ∀x∈F.image P,n≤2*J*count E P x := by
  let large:=fun e=>n≤2*J*count E P (P e)
  let F:=E.filter large
  let G:=E.filter (fun e=>¬large e)
  refine ⟨F,Finset.filter_subset _ _,?_,?_⟩
  · have tot:F.card+G.card=E.card:=Finset.card_filter_add_card_filter_not _
    have sz:(G.image P).card≤n:=(Finset.card_le_card
      (Finset.image_mono P (show G⊆E from Finset.filter_subset _ _))).trans size
    have small:2*J*G.card≤n^2:=calc
      _ = ∑x∈G.image P,2*J*count G P x := by
        rw [←Finset.mul_sum]
        congr 1
        exact Finset.card_eq_sum_card_fiberwise (f:=P) (fun _ he=>Finset.mem_image_of_mem _ he)
      _ ≤ ∑_∈G.image P,n := by
        apply Finset.sum_le_sum
        intro x hx
        obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp hx
        have hn:¬n≤2*J*count E P (P e):=(Finset.mem_filter.mp he).2
        apply le_trans _ (le_of_not_ge hn)
        exact Nat.mul_le_mul_left _ (Finset.card_le_card
          (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))
      _ = (G.image P).card*n:=by simp
      _ ≤ n^2:=by rw [sq];exact Nat.mul_le_mul_right _ sz
    rw [←tot] at den
    nlinarith only [den,small]
  intro x hx
  obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp hx
  exact (Finset.mem_filter.mp he).2
theorem lift (W:Finset ℂ) (hW:n≤k*W.card) (h:∀x∈W,n≤J*count E P x) :
    n^2≤k*J*(E.filter (fun i=>P i∈W)).card := by
  let F:=E.filter (fun i=>P i∈W)
  have mass:W.card*n≤J*F.card:=calc
    _ = ∑_∈W,n:=by simp
    _ ≤ ∑x∈W,J*count F P x := by
      apply Finset.sum_le_sum
      intro x hx
      apply le_trans (h x hx)
      apply Nat.mul_le_mul_left
      apply Finset.card_le_card
      intro e he
      obtain ⟨h₁,h₂⟩:=Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h₁,by rw [h₂];exact hx⟩,h₂⟩
    _ = J*F.card:=by
      rw [←Finset.mul_sum]
      congr 1
      exact (Finset.card_eq_sum_card_fiberwise (s:=F) (f:=P) (t:=W)
        (fun _ he=>(Finset.mem_filter.mp he).2)).symm
  rw [sq,Nat.mul_assoc]
  exact (Nat.mul_le_mul_right n hW).trans (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ mass)

theorem fib_inj {q:ℂ} (h:Set.InjOn (fun i => (X i,P i)) E) :
    Set.InjOn X (group E P q) := by
  intro i hi j hj e
  obtain ⟨mi,ei⟩ := in_group.mp hi
  obtain ⟨mj,ej⟩ := in_group.mp hj
  exact h mi mj (Prod.ext e (ei.trans ej.symm))

def selectJ (J p:ℕ) := (2*J*(4*p))*(2*J)

theorem select (adm:Admits d p) (hj:0<J) (hm:0<m) (hn:4*J*m≤n)
    (den:n^2≤J*E.card) (nx:(E.image X).card≤n) (np:(E.image P).card≤n)
    (xp:Set.InjOn (fun i=>(X i,P i)) E) :
    ∃u:Axis d m n,∃G⊆E,n^2≤selectJ J p*G.card ∧ ∀i∈G,X i∈u.S:=by
  obtain ⟨F,hf,denF,heavy⟩:=trim den nx
  have sz:(F.image X).card≤n:=(card_le_card (image_mono X hf)).trans nx
  have szF:F.card≤(F.image X).card*n:=by
    apply le_trans _ (Nat.mul_le_mul_left _ np)
    rw [←card_product]
    exact card_le_card_of_injOn _ (fun i hi=>mem_product.mpr
      ⟨mem_image_of_mem X hi,mem_image_of_mem P (hf hi)⟩) (xp.mono hf)
  have hS:n≤2*J*(F.image X).card:=by
    apply Nat.le_of_mul_le_mul_right _ (lt_of_lt_of_le (by positivity : 0<4*J*m) hn)
    rw [Nat.mul_assoc,←sq]
    exact denF.trans (Nat.mul_le_mul_left _ szF)
  obtain ⟨u,sub,cost⟩:=adm m n hm _ sz
  have low:2*m≤(F.image X).card:=by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2*J)
    exact (le_of_eq (by ring : 2*J*(2*m)=4*J*m)).trans (hn.trans hS)
  have count':(F.image X).card≤4*p*u.S.card:=by
    rw [show 4*p*u.S.card=2*(2*p*u.S.card) by ring]
    omega
  have hw:n≤2*J*(4*p)*u.S.card:=by
    rw [Nat.mul_assoc]
    exact hS.trans (Nat.mul_le_mul_left _ count')
  exact ⟨u,_,filter_subset _ _,lift u.S hw (fun x hx=>heavy _ (sub hx)),fun _ hi=>(mem_filter.mp hi).2⟩
theorem slopes (adm:Admits d p) (hm:0<m) (hn:2*J*m≤n)
    (den:n^2≤J*E.card) (nx:(E.image X).card≤n) (np:(E.image P).card≤n)
    (xp:Set.InjOn (fun i=>(X i,P i)) E) (ap:Set.InjOn (fun i=>(a i,P i)) E) :
    ∃u:ℂ→Axis d m n,∃G⊆E,n^2≤4*J*p*G.card ∧ ∀i∈G,a i∈(u (P i)).S:=by
  have pick (q:ℂ) : ∃u:Axis d m n,u.S⊆(group E P q).image a ∧
      (group E P q).card≤m+2*p*u.S.card:=by
    have cnt:(group E P q).card≤n:=by
      apply le_trans _ nx
      exact card_le_card_of_injOn X (fun _ hi=>mem_image_of_mem X (in_group.mp hi).1) (fib_inj xp)
    obtain ⟨u,s,h⟩:=adm m n hm _ (card_image_le.trans cnt : ((group E P q).image a).card≤n)
    rw [card_image_of_injOn (fib_inj ap)] at h
    exact ⟨u,s,h⟩
  choose u h using pick
  let G:=E.filter (fun i=>a i∈(u (P i)).S)
  have incl:G⊆E:=filter_subset _ _
  refine ⟨u,G,incl,?_,fun _ hi=>(mem_filter.mp hi).2⟩
  have each (q:ℂ) : (group E P q).card≤m+2*p*(group G P q).card:=by
    apply (h q).2.trans
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    apply le_trans _ (card_image_le (s:=group G P q) (f:=a))
    apply card_le_card
    intro x hx
    obtain ⟨i,hi,rfl⟩:=mem_image.mp ((h q).1 hx)
    obtain ⟨e,eq⟩:=in_group.mp hi
    exact mem_image_of_mem a (in_group.mpr ⟨mem_filter.mpr ⟨e,by rw [eq];exact hx⟩,eq⟩)
  have cnt:E.card ≤ n*m+2*p*G.card:=calc
    _ = ∑q∈E.image P,(group E P q).card :=
      card_eq_sum_card_fiberwise (f:=P) (fun _ hi=>mem_image_of_mem P hi)
    _ ≤ ∑q∈E.image P,(m+2*p*(group G P q).card) := sum_le_sum (fun q _=>each q)
    _ = (E.image P).card*m+2*p*G.card:=by
      rw [sum_add_distrib,sum_const,smul_eq_mul,←mul_sum]
      congr 2
      exact (card_eq_sum_card_fiberwise (s:=G) (f:=P) (t:=E.image P)
        (fun _ hi=>mem_image_of_mem P (incl hi))).symm
    _ ≤ _:=Nat.add_le_add_right (Nat.mul_le_mul_right _ np) _
  have a₁:=den.trans (Nat.mul_le_mul_left J cnt)
  have a₂:=Nat.mul_le_mul_right n hn
  nlinarith only [a₁,a₂]
end
end CapAnnulusSelect101
#print axioms CapAnnulusSelect101.select
#print axioms CapAnnulusSelect101.slopes
