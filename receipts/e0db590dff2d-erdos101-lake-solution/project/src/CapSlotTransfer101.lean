import CapBoundedGerm101
namespace CapSlotTransfer101
open Filter Classical
noncomputable section

open CapBoundedGerm101 CapVal101 CapProject101
open CapResidueBridge101 (U Θ large)
open CapBoundedCone101 (Units first)
variable {K F A I : Type} [Field K] [Field F] (w : AbsoluteValue K ℝ)
  {n : ℕ} {a b c : A} {i : I}

def Align (X : A → I → K) (a b c : A) (r t : K) :=
  ∀i, X b i=r*X a i + t*X c i

def Cheap (n : ℕ) (X : A → I → K) (a b c : A) :=
  ∃r t, Align X a b c r t ∧ (n:ℝ)<w r⁻¹

def Faint (X : A → I → G K) (a b c : A) :=
  ∃r t, Align X a b c r t ∧ tiny w r

def Deep (v : Place F) (X : A → I → F) (a b c : A) :=
  ∃r t, Align X a b c r t ∧ At v r 1

structure Matches (n:ℕ) (X:A→I→K) (v:Place F) (Y:A→I→F) : Prop where
  entry : ∀a i, At v (Y a i) 0
  pivot : ∀a i, X a i=1 → Y a i=1
  span : ∀a b c, Span X a b c ↔ Span Y a b c
  low : ∀a b c, Cheap w n X a b c → Deep v Y a b c
  units : ∀N,Units (first v) N
  active : ∃ π, π≠0 ∧ At v π 1

def germ (X : ℕ → A → I → K) (a : A) (i : I) : G K := ((fun n => X n a i) : G K)
variable (X : ℕ → A → I → K)

theorem align {r t : ℕ → K} (h : ∀ᶠ n in U, Align (X n) a b c (r n) (t n)) :
    Align (germ X) a b c (r : G K) (t : G K) := by
  intro i
  exact Germ.coe_eq.mpr (show ∀ᶠ n in U, X n b i=r n*X n a i+t n*X n c i from
    h.mono fun _ he => he i)

theorem faint (h : ∀ᶠ n in U,Cheap w n (X n) a b c) : Faint w (germ X) a b c := by
  have hx (n : ℕ) : ∃r t, Cheap w n (X n) a b c →
      Align (X n) a b c r t ∧ (n:ℝ)<w r⁻¹ := by
    by_cases he : Cheap w n (X n) a b c
    · obtain ⟨r,t,hr⟩ := he
      exact ⟨r,t,fun _ => hr⟩
    exact ⟨0,0,fun e => (he e).elim⟩
  choose r t ht using hx
  refine ⟨r,t,align X (h.mono fun n e => (ht n e).1),?_⟩
  intro hb
  rw [← Germ.coe_inv,bd_coe] at hb
  obtain ⟨B,hB⟩ := hb
  obtain ⟨m,hm⟩ := exists_nat_gt B
  obtain ⟨n,h₁,h₂,h₃⟩ := (h.and (hB.and (large m))).exists
  exact not_lt_of_ge ((Nat.cast_le.mpr h₃ : (m:ℝ)≤n).trans ((ht n h₁).2.le.trans h₂)) hm

theorem span_iff [Finite I] :
    Span (germ X) a b c ↔ ∀ᶠ n in U, Span (X n) a b c := by
  constructor
  · rintro ⟨r,t,hr⟩
    revert hr
    refine Germ.inductionOn r ?_
    intro f
    refine Germ.inductionOn t ?_
    intro g he
    have hh (i:I) : ∀ᶠ n in U, X n c i=f n*X n a i+g n*X n b i :=
      Germ.coe_eq.mp (he i)
    filter_upwards [eventually_all.mpr hh] with n hn
    exact ⟨f n,g n,hn⟩
  intro h
  have aux (n:ℕ) : ∃r t:K, Span (X n) a b c → Align (X n) a c b r t := by
    by_cases he : Span (X n) a b c
    · obtain ⟨r,t,hr⟩ := he
      exact ⟨r,t,fun _ => hr⟩
    exact ⟨0,0,fun e => (he e).elim⟩
  choose r t ht using aux
  exact ⟨r,t,align X (h.mono fun n e => ht n e)⟩

theorem stable (P : ℕ → Prop) (Q : Prop) (h : (∀ᶠ n in U, P n) → Q) :
    ∀ᶠ n in U,P n → Q := by
  by_cases hi : ∀ᶠ n in U, P n
  · exact Eventually.of_forall fun _ _ => h hi
  exact (Ultrafilter.eventually_not.mpr hi).mono fun _ hn hp => (hn hp).elim

variable [Finite A] [Finite I]
theorem table (P : A→A→A→G K→G K→Prop) :
    ∃ S:Set (G K), S.Finite ∧
      ∀a b c,(∃ r t,P a b c r t) → ∃r ∈ S,∃ t ∈ S,P a b c r t := by
  have aux (a b c:A) : ∃r t,(∃r t,P a b c r t) → P a b c r t := by
    by_cases h : ∃r t,P a b c r t
    · obtain ⟨r,t,hr⟩ := h
      exact ⟨r,t,fun _ => hr⟩
    exact ⟨0,0,fun e => (h e).elim⟩
  choose r t h using aux
  let f (p:A×A×A) := r p.1 p.2.1 p.2.2
  let g (p:A×A×A) := t p.1 p.2.1 p.2.2
  exact ⟨_, (Set.finite_range f).union (Set.finite_range g),fun a b c e =>
    ⟨r a b c,.inl ⟨(a,b,c),rfl⟩,t a b c,.inr ⟨(a,b,c),rfl⟩,h a b c e⟩⟩

omit [Finite A] [Finite I] in
theorem aligned (f:F→+*G K) {Y:A→I→F} (hy : ∀ a i, f (Y a i) = germ X a i)
    (r t:F) : Align Y a b c r t ↔ Align (germ X) a b c (f r) (f t) := by
  constructor
  · intro e i
    rw [←hy,←hy,←hy,e,map_add,map_mul,map_mul]
  intro e i
  apply f.injective
  rw [map_add,map_mul,map_mul,hy,hy,hy,e]

theorem packets [CharZero K]
    (hb : ∀n a i, w (X n a i)≤1)
    (he : ∀n, ∃a b c, Cheap w n (X n) a b c) :
    ∃ (F : Type) (_ : Field F) (_ : CharZero F) (_ : Countable F)
      (v : Place F) (Y : A→I→F), ∀ᶠ n in U, Matches w n (X n) v Y := by
  have hp : ∀ᶠ n in U, ∀a b c, Cheap w n (X n) a b c → Faint w (germ X) a b c :=
    eventually_all.mpr fun a => eventually_all.mpr fun b => eventually_all.mpr fun c =>
      stable _ _ (faint w X)
  obtain ⟨S,hS,hs⟩ := table (Align (germ X))
  obtain ⟨T,hT,ht⟩ := table fun a b c r t => Align (germ X) a b c r t ∧ tiny w r
  let coord (p:A×I) := germ X p.1 p.2
  have hne : ∃x∈(Set.range coord ∪ S ∪ T),tiny w x := by
    obtain ⟨n,h⟩ := hp.exists
    obtain ⟨a,b,c,hh⟩ := he n
    obtain ⟨r,hr,_,_,_,h₀⟩ := ht a b c (h a b c hh)
    exact ⟨r,.inr hr,h₀⟩
  obtain ⟨F,field,cz,ct,v,f,h⟩ := centered w
    (((Set.finite_range coord).union hS).union hT) hne
  have mem (a:A) (i:I) : germ X a i ∈ (Set.range coord ∪ S ∪ T) :=
    .inl (.inl ⟨(a,i),rfl⟩)
  choose Y hy using fun a i => h.covers _ (mem a i)
  refine ⟨F,field,cz,ct,v,Y,?_⟩
  have piv (a:A) (i:I) : ∀ᶠ n in U, X n a i=1 → Y a i=1 := by
    apply stable
    intro he'
    apply f.injective
    rw [hy,map_one]
    exact Germ.coe_eq.mpr he'
  have st (a b c:A) : ∀ᶠ n in U, Span (X n) a b c ↔ Span Y a b c := by
    have eq : Span (germ X) a b c ↔ Span Y a b c := by
      constructor
      · intro h'
        obtain ⟨r,hr,t,hu,e⟩ := hs a c b h'
        obtain ⟨z,rfl⟩ := h.covers _ (.inl (.inr hr))
        obtain ⟨d,rfl⟩ := h.covers _ (.inl (.inr hu))
        exact ⟨z,d,(aligned X f hy z d).mpr e⟩
      rintro ⟨r,t,e⟩
      exact ⟨f r,f t,(aligned X f hy r t).mp e⟩
    rw [←eq]
    have e := span_iff (a:=a) (b:=b) (c:=c) X
    by_cases h' : Span (germ X) a b c
    · exact (e.mp h').mono fun _ he' => iff_of_true he' h'
    exact (Ultrafilter.eventually_not.mpr (mt e.mpr h')).mono fun _ he' => iff_of_false he' h'
  have piv' : ∀ᶠ n in U, ∀a i,X n a i=1 → Y a i=1 :=
    eventually_all.mpr fun a => eventually_all.mpr (piv a)
  have st' : ∀ᶠ n in U, ∀a b c,Span (X n) a b c ↔ Span Y a b c :=
    eventually_all.mpr fun a => eventually_all.mpr fun b => eventually_all.mpr (st a b)
  filter_upwards [hp,piv',st'] with n hn pn sn
  refine ⟨?_,pn,sn,?_,h.units,h.active⟩
  · intro a i
    apply h.small
    · rw [hy];exact mem a i
    rw [hy]
    exact (bd_coe w).mpr ⟨1,Eventually.of_forall fun n => hb n a i⟩
  intro a b c high
  obtain ⟨r,hr,t,hu,e,hz⟩ := ht a b c (hn a b c high)
  obtain ⟨z,rfl⟩ := h.covers _ (.inr hr)
  obtain ⟨d,rfl⟩ := h.covers _ (.inr hu)
  exact ⟨z,d,(aligned X f hy z d).mpr e,h.vanishes _ (.inr hr) hz⟩

theorem uniform [CharZero K] (A I:Type) [Finite A] [Finite I] :
    ∃n:ℕ,∀X:A→I→K, (∀a i,w (X a i)≤1) → (∃a b c,Cheap w n X a b c) →
    ∃ (F : Type) (_ : Field F) (_ : CharZero F) (_ : Countable F)
      (v : Place F) (Y : A→I→F), Matches w n X v Y := by
  by_contra! fail
  choose X hb he bad using fail
  obtain ⟨F,field,cz,ct,v,Y,hm⟩ := packets w X hb he
  obtain ⟨n,hn⟩ := hm.exists
  exact bad n F field cz ct v Y hn


end
end CapSlotTransfer101
#print axioms CapSlotTransfer101.align
#print axioms CapSlotTransfer101.faint
#print axioms CapSlotTransfer101.span_iff
#print axioms CapSlotTransfer101.table
#print axioms CapSlotTransfer101.packets
#print axioms CapSlotTransfer101.uniform
