import SignedPair104

/-! Exactly one record probability space. Seats can be cyclically rotated;
the proof never treats a uniform endpoint as a uniform edge. -/
namespace Erdos104.Anchor
open A0 A1 Finset Erdos104.Sampling Erdos104Valuation
open Erdos104C4.Link (Seats)
open Erdos104C4.FourEdge (edges)
open scoped Classical
noncomputable section
variable {α E X Y Z:Type} {V:Finset α} {A:Finset E} {s:E→Finset α}
  {H:X→Y→Z→Prop} {l:Seats V A s H} {γ:ℝ}

structure Roster (l:Seats V A s H) where
  x : A→X
  y : A→Y
  z : A→Z
  hit : ∀e,H (x e) (y e) (z e)
  named : ∀e,l.c (x e) (y e) (z e)=e.val
  sep : Separate l

theorem roster (a:Separate l) (c:Complete l) : Nonempty (Roster l) := by
  choose x y z h eq using fun e:A=>c e e.property
  exact ⟨⟨x,y,z,h,eq,a⟩⟩

def flat (A:Finset E) (ha:A.Nonempty) : Law A where
  wt _ := 1/(A.card:ℝ)
  nn _ := by positivity
  total := by
    have p:0<(A.card:ℝ):=by exact_mod_cast card_pos.mpr ha
    rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,←mul_div_assoc,mul_one,
      div_self p.ne']

theorem flat_avg (ha:A.Nonempty) (f:A→ℝ) :
    (flat A ha).avg f = (∑ e:A,f e)/(A.card:ℝ) := by
  rw [Law.avg,sum_div]
  apply sum_congr rfl
  intro e _
  change 1/(A.card:ℝ)*f e=_
  ring

theorem flat_mass (ha:A.Nonempty) (R:A→Prop) :
    (flat A ha).mass R = ((univ.filter R).card:ℝ)/(A.card:ℝ) := by
  rw [←Law.avg_yes,flat_avg]
  unfold Law.yes
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]

namespace Roster
variable (r:Roster l)
def p (e:A) := l.p (r.x e)
def q (e:A) := l.q (r.y e)
def u (e:A) := l.r (r.z e)

theorem live (e:A) : r.p e∈V ∧ r.q e∈V ∧ r.u e∈V :=
  ⟨l.vertP _,l.vertQ _,l.vertR _⟩
theorem apart (e f:A) : r.p e≠r.q f ∧ r.p e≠r.u f ∧ r.q e≠r.u f :=
  ⟨r.sep.pq _ _,r.sep.pr _ _,r.sep.qr _ _⟩

theorem support (e:A) (i:α) :
    i∈s e.val ↔ i=r.p e ∨ i=r.q e ∨ i=r.u e := by
  have d:=l.labels _ _ _ (r.hit e) i
  rw [r.named] at d
  exact d

theorem all_mem (e:A) : r.p e∈s e.val ∧ r.q e∈s e.val ∧ r.u e∈s e.val :=
  ⟨(r.support _ _).mpr (.inl rfl),(r.support _ _).mpr (.inr (.inl rfl)),
   (r.support _ _).mpr (.inr (.inr rfl))⟩

theorem three_sum (e:A) (f:α→ℝ) :
    (∑ i∈s e.val,f i)=f (r.p e)+f (r.q e)+f (r.u e) := by
  have b : s e.val={r.p e,r.q e,r.u e} := by
    ext i
    simp only [r.support,mem_insert,mem_singleton]
  obtain ⟨p,q,h⟩:=r.apart e e
  rw [b,sum_insert (by simp [p,q]),sum_insert (by simp [h]),sum_singleton,add_assoc]

theorem total_eq [Fintype X] [Fintype Y] [Fintype Z] (f:X→Y→Z→ℝ) :
    (∑ e:A, f (r.x e) (r.y e) (r.z e)) =
    ∑x∈univ, ∑j∈edges H x univ univ, f x j.1 j.2 := by
  let g : A→ℝ := fun e=>f (r.x e) (r.y e) (r.z e)
  let b : E→ℝ := fun e=>if he:e∈A then g ⟨e,he⟩ else 0
  have full : Complete l :=
    fun e he=>⟨_,_,_,r.hit ⟨e,he⟩,r.named ⟨e,he⟩⟩
  have same : (∑ e:A,f (r.x e) (r.y e) (r.z e))=∑e∈A,b e := by
    rw [←sum_coe_sort A b]
    apply sum_congr rfl
    intro e _
    change g e = b e.val
    simp only [b,dif_pos e.property]
  rw [same,←r.sep.bill_eq (Up:=univ) (Vq:=univ) (Wr:=univ) full
    (fun _ _ _ _=>⟨mem_univ _,mem_univ _,mem_univ _⟩) b]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro a h
  have z:H x a.1 a.2:=(mem_filter.mp h).2
  let e:A:=⟨l.c x a.1 a.2,l.edge _ _ _ z⟩
  obtain ⟨t,u,v⟩:=r.sep.unique (r.hit e) z (r.named e)
  change b (l.c x a.1 a.2)=_
  rw [show b (l.c x a.1 a.2)=g e from dif_pos (l.edge _ _ _ z)]
  change f (r.x e) (r.y e) (r.z e)=_
  rw [t,u,v]

variable {P:α→ℂ × ℂ} {C:E→ℂ × ℂ} {k h:ℕ}
  (d:Frame V A s P C k h γ)

def useName (f:α⊕E→Frame.Name V) : D3.Axis A (Frame.Name V) where
  p e := f (.inl (r.p e))
  q e := f (.inl (r.q e))
  r e := f (.inl (r.u e))
  c e := f (.inr e.val)

def primary (t:d.Site) := r.useName (d.major t)
def secondary (t:d.Site) := r.useName (d.minorLabel t)

theorem cross (t:d.Site) : D3.Cross (r.primary d t) (r.secondary d t) :=
  ⟨fun e=>(d.incidence_names t e.property (r.live e).1 (r.all_mem e).1).1,
   fun e=>(d.incidence_names t e.property (r.live e).2.1 (r.all_mem e).2.1).1,
   fun e=>(d.incidence_names t e.property (r.live e).2.2 (r.all_mem e).2.2).1⟩

theorem norm [DecidableEq α] (D:Design A s V γ) (t:d.Site) :
    D3.incidence (flat A D.links) (r.secondary d t)=
      freq (functionPlaces d.K) d.m d.p d.c A s t := by
  let g:=nonprimary (functionPlaces d.K) d.m d.p d.c t
  have e : (((use A s).filter g).card:ℝ)=∑ a:A, 3*D3.F (r.secondary d t) a := by
    have f : (((use A s).filter g).card:ℝ) = ∑ i∈use A s,D3.bit (g i) := by
      unfold D3.bit
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [f,use,sum_sigma,←sum_coe_sort]
    apply sum_congr rfl
    intro a _
    rw [r.three_sum a (fun i=>D3.bit (g ⟨a.val,i⟩))]
    obtain ⟨p,q,u⟩:=r.all_mem a
    have x:=(d.incidence_names t a.property (r.live a).1 p).2
    have y:=(d.incidence_names t a.property (r.live a).2.1 q).2
    have z:=(d.incidence_names t a.property (r.live a).2.2 u).2
    simp only [D3.F,secondary,useName,x,y,z]
    unfold g
    ring
  have q : ((use A s).card:ℝ)=3*A.card:=by exact_mod_cast D.use_size
  rw [←D3.average_incidence,flat_avg,freq,q]
  change _=(((use A s).filter g).card:ℝ)/(3*A.card)
  rw [e,←mul_sum,mul_div_mul_left _ _ (by norm_num : (3:ℝ)≠0)]

end Roster
end
end Erdos104.Anchor
#print axioms Erdos104.Anchor.Roster.total_eq
#print axioms Erdos104.Anchor.Roster.cross
#print axioms Erdos104.Anchor.Roster.norm
