import SignedRoster104

/-! Uniform domination of same-label coincidences. The only input here
is actual pair uniqueness plus the minimum *record* degree in each role. -/
namespace Erdos104.Anchor.Roster
open A0 Finset Erdos104.Sampling
open Erdos104C4.Link (Seats)
open scoped Classical
noncomputable section
variable {α E X Y Z:Type} {V:Finset α} {A:Finset E} {s:E→Finset α}
  {H:X→Y→Z→Prop} {l:Seats V A s H} {γ:ℝ}

structure Role (V:Finset α) (s:E→Finset α) (f:A→α) : Prop where
  live : ∀e,f e∈V
  sits : ∀e,f e∈s e.val
  same : ∀e e':A,f e∈s e'.val → f e=f e'

variable (r:Roster l)

theorem roleP : Role V s r.p :=
  ⟨fun e=>(r.live e).1,fun e=>(r.all_mem e).1,
    fun e j h=>((r.support j _).mp h).resolve_right
      (fun a=>a.elim (r.apart e j).1 (r.apart e j).2.1)⟩

theorem roleQ : Role V s r.q :=
  ⟨fun e=>(r.live e).2.1,fun e=>(r.all_mem e).2.1,
    fun e j h=>(((r.support j _).mp h).resolve_left (r.apart j e).1.symm).resolve_right
      (r.apart e j).2.2⟩

theorem roleR : Role V s r.u :=
  ⟨fun e=>(r.live e).2.2,fun e=>(r.all_mem e).2.2,
    fun e j h=>(((r.support j _).mp h).resolve_left (r.apart j e).2.1.symm).resolve_left
      (r.apart j e).2.2.symm⟩

variable {f g:A→α} {β:Type}
def row (f:A→α) (c:α→β) (u:β) := univ.filter fun e=>c (f e)=u
def labels (f:A→α) (c:α→β) (u:β) := (row f c u).image f
def packet (f:A→α) (x:α) := univ.filter fun e=>f e=x

private theorem label_mem {c : α → β} {u : β} {x : α} :
    x ∈ labels f c u ↔ ∃ e ∈ row f c u, f e = x := mem_image
private theorem packet_mem {x : α} {e : A} :
    e ∈ packet f x ↔ e ∈ (univ : Finset A) ∧ f e = x := mem_filter

variable [DecidableEq α] (D:Design A s V γ)
include D

theorem Role.measure (p:Role V s f) (c:α→β) (u:β) :
    (γ*V.card)*(labels f c u).card ≤ ((row f c u).card:ℝ) := by
  have big (x:α) (hx:x∈labels f c u) : γ*V.card ≤ ((packet f x).card:ℝ) := by
    obtain ⟨e,_,rfl⟩:=label_mem.mp hx
    have z:(packet f (f e)).card = (A0.star A s (f e)).card := by
      refine card_bij (fun j _=>j.val) ?_ (fun _ _ _ _=>Subtype.ext) ?_
      · intro j h
        exact mem_filter.mpr ⟨j.property, (packet_mem.mp h).2 ▸ p.sits j⟩
      intro b hb
      obtain ⟨m,n⟩:=mem_filter.mp hb
      exact ⟨⟨b,m⟩,packet_mem.mpr ⟨mem_univ _,(p.same e ⟨b,m⟩ n).symm⟩,rfl⟩
    rw [z]
    exact D.dense _ (p.live e)
  have dis : ((labels f c u:Set α)).PairwiseDisjoint (packet f) := by
    intro x _ y _ ne
    apply disjoint_left.mpr
    intro j a b
    exact ne ((packet_mem.mp a).2.symm.trans (packet_mem.mp b).2)
  have sub : (labels f c u).biUnion (packet f) ⊆ row f c u := by
    intro j hj
    obtain ⟨x,hx,k⟩:=mem_biUnion.mp hj
    obtain ⟨e,m,v⟩:=label_mem.mp hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [(packet_mem.mp k).2,←v]
    exact (mem_filter.mp m).2
  have a:=sum_le_sum big
  rw [sum_const,nsmul_eq_mul,←Nat.cast_sum,←card_biUnion dis,mul_comm] at a
  exact a.trans (Nat.cast_le.mpr (card_le_card sub))

theorem Role.unique (p:Role V s f) (q:Role V s g) (sep:∀e,f e≠g e) :
    Function.Injective (fun e=>(f e,g e)) := by
  intro i j e
  obtain ⟨x,y⟩:=Prod.mk.inj e
  exact Subtype.ext (D.unique _ i.property _ j.property _ _ (sep i) (p.sits i) (q.sits i)
    (x.symm ▸ p.sits j) (y.symm ▸ q.sits j))

omit [DecidableEq α] D in
private theorem price {m n e x y a b γ:ℝ} (pm:0<m) (pg:0<γ)
    (xn:0≤x) (yn:0≤y) (pn:0≤n) (bound:m≤n^2)
    (pair:e≤x*y) (ha:γ*n*x≤a) (hb:γ*n*y≤b) :
    e/m ≤ (1/γ^2)*(a/m)*(b/m) := by
  have h₁ : e*(γ^2*m) ≤ a*b :=
    calc
      _ ≤ x*y*(γ^2*n^2) := mul_le_mul pair
        (mul_le_mul_of_nonneg_left bound (sq_nonneg _)) (by positivity) (by positivity)
      _ = (γ*n*x)*(γ*n*y) := by ring
      _ ≤ a*b := mul_le_mul ha hb (by positivity) ((by positivity : 0≤γ*n*x).trans ha)
  calc
    e/m = e*(γ^2*m)/(γ^2*m^2) := by field_simp
    _ ≤ a*b/(γ^2*m^2) := div_le_div_of_nonneg_right h₁ (by positivity)
    _ = (1/γ^2)*(a/m)*(b/m) := by field_simp

theorem Role.dom (p:Role V s f) (q:Role V s g) (sep:∀e,f e≠g e) (c:α→β) :
    D3.Dom (flat A D.links) (fun e=>c (f e)) (fun e=>c (g e)) (1/γ^2) := by
  intro u
  have un:=p.unique D q sep
  have cap : (A.card:ℝ)≤(V.card:ℝ)^2 := by
    have h : (univ : Finset A).card ≤ (V ×ˢ V).card :=
      card_le_card_of_injOn (fun e=>(f e,g e))
        (fun e _=>mem_product.mpr ⟨p.live e,q.live e⟩) un.injOn
    rw [card_univ,Fintype.card_coe,card_product,←sq] at h
    exact_mod_cast h
  let both (e : A) := c (f e) = u ∧ c (g e) = u
  let B := @Finset.filter A both (fun i => Classical.propDecidable (both i)) univ
  have mem (P : A → Prop) (i : A) : i ∈ univ.filter P → P i := fun hi => (mem_filter.mp hi).2
  have h:B.card≤(labels f c u ×ˢ labels g c u).card := by
    refine card_le_card_of_injOn (fun e=>(f e,g e)) ?_ un.injOn
    intro e he
    obtain ⟨a,b⟩ := mem both e he
    exact mem_product.mpr
      ⟨label_mem.mpr ⟨e, mem_filter.mpr ⟨mem_univ _,a⟩,rfl⟩,
       label_mem.mpr ⟨e, mem_filter.mpr ⟨mem_univ _,b⟩,rfl⟩⟩
  rw [card_product] at h
  unfold D3.freq
  rw [flat_mass,flat_mass,flat_mass]
  exact price (m:=(A.card:ℝ)) (e:=(B.card:ℝ))
    (x:=((labels f c u).card:ℝ)) (y:=((labels g c u).card:ℝ))
    (by exact_mod_cast card_pos.mpr D.links) D.pos
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) D.size.le cap (by exact_mod_cast h)
    (p.measure D c u) (q.measure D c u)

theorem bounds {P:α→ℂ × ℂ} {C:E→ℂ × ℂ} {k h:ℕ}
    (d:Frame V A s P C k h γ) (t:d.Site) :
    D3.Bounds (flat A D.links) (r.primary d t) (r.secondary d t) (1/γ^2) := by
  have all (c:α⊕E→Frame.Name V) :
      D3.Dom (flat A D.links) (r.useName c).q (r.useName c).r (1/γ^2) ∧
      D3.Dom (flat A D.links) (r.useName c).q (r.useName c).p (1/γ^2) ∧
      D3.Dom (flat A D.links) (r.useName c).r (r.useName c).p (1/γ^2) :=
    ⟨r.roleQ.dom D r.roleR (fun e=>(r.apart e e).2.2) (fun i=>c (.inl i)),
     r.roleQ.dom D r.roleP (fun e=>(r.apart e e).1.symm) (fun i=>c (.inl i)),
     r.roleR.dom D r.roleP (fun e=>(r.apart e e).2.1.symm) (fun i=>c (.inl i))⟩
  obtain ⟨a,b,c⟩:=all (d.major t)
  obtain ⟨x,y,z⟩:=all (d.minorLabel t)
  exact ⟨a,b,c,x,y,z⟩

end
end Erdos104.Anchor.Roster
#print axioms Erdos104.Anchor.Roster.bounds
