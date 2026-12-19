import CapDesignIX101

/- Exchange in the vector space over the height-zero subfield. No
specialization to real numbers or dimension theorem is used here. -/
namespace CapWindowIX101
open Lean.Grind Classical CapAD101 CapVal101
noncomputable section
set_option maxHeartbeats 1800000
variable {F ω ι α : Type} [Field F] {v : ω → Place F} {d : Divisors v}
  {X Y Z : ι → F} {p q : F} {s t : List F} {P : F → Prop}
  {A B C : List (ι → F)} {U : (ι → F) → Prop}

def times (p : F) (X : ι → F) := fun i => p*X i

structure VLinear (d : Divisors v) (U : (ι → F) → Prop) : Prop where
  zero : U (fun _ => 0)
  submul : ∀ {X Y : ι → F} {p : F}, U X → U Y → sizeH d p=0 → U (fun i => X i-p*Y i)

theorem VLinear.sub (hu : VLinear d U) (hx : U X) (hy : U Y) : U (fun i => X i-Y i) := by
  have h := hu.submul hx hy (sizeH_one d)
  rwa [show (fun i => X i-1*Y i)=(fun i => X i-Y i) by funext i; grind] at h

theorem VLinear.scale (hu : VLinear d U) (hx : U X) (hp : sizeH d p=0) : U (times p X) := by
  have h := hu.sub hu.zero (hu.submul hu.zero hx hp)
  rwa [show (fun i => (0:F)-(0-p*X i))=times p X by funext i; unfold times; grind] at h

theorem VLinear.add (hu : VLinear d U) (hx : U X) (hy : U Y) : U (fun i => X i+Y i) := by
  have h := hu.sub hx (hu.sub hu.zero hy)
  rwa [show (fun i => X i-(0-Y i))=(fun i => X i+Y i) by funext i; grind] at h

def VSpan (d : Divisors v) (S : List (ι → F)) (X : ι → F) :=
  ∀ U : (ι → F) → Prop, VLinear d U → (∀ Y ∈ S, U Y) → U X

def VIndep (d : Divisors v) : List (ι → F) → Prop
  | [] => True
  | Y::S => ¬ VSpan d S Y ∧ VIndep d S

theorem VSpan.linear (d : Divisors v) (S : List (ι → F)) : VLinear d (VSpan d S) :=
  ⟨fun _ hu _ => hu.zero,fun hx hy hp _ hu hm => hu.submul (hx _ hu hm) (hy _ hu hm) hp⟩

theorem VSpan.self (d : Divisors v) (hm : X ∈ A) : VSpan d A X :=
  fun _ _ h => h _ hm

theorem VSpan.mono (h : VSpan d A X) (hs : A ⊆ B) : VSpan d B X :=
  fun _ hu hm => h _ hu (fun _ he => hm _ (hs he))

theorem VSpan.trans (h : VSpan d A X) (hs : ∀ Y ∈ A, VSpan d B Y) : VSpan d B X :=
  h _ (VSpan.linear d B) hs

theorem Span.map_times (h : Span d s p) (X : ι → F) :
    VSpan d (s.map (fun c => times c X)) (times p X) := by
  intro U hu hm
  have hp : Linear d (fun c => U (times c X)) := by
    constructor
    · rw [show times (0:F) X=(fun _ => 0) by funext i; unfold times; grind]
      exact hu.zero
    · intro a b c ha hb hc
      rw [show times (a-c*b) X=(fun i => times a X i-c*times b X i) by
        funext i; unfold times; grind]
      exact hu.submul ha hb hc
  exact h _ hp (fun c hmem => hm _ (List.mem_map.mpr ⟨c,hmem,rfl⟩))

theorem VSpan.split (hs : VSpan d (Y::A) X) :
    ∃ c : F, sizeH d c=0 ∧ VSpan d A (fun i => X i-c*Y i) := by
  let Good := fun Z : ι → F => ∃ c : F, sizeH d c=0 ∧ VSpan d A (fun i => Z i-c*Y i)
  have hg : VLinear d Good := by
    constructor
    · exact ⟨0,sizeH_zero d,by
        rw [show (fun i => 0-0*Y i)=(fun _ => 0) by funext i; grind]
        exact (VSpan.linear d A).zero⟩
    · intro Z W c hZ hW hc
      obtain ⟨p,hp,hp'⟩ := hZ
      obtain ⟨q,hq,hq'⟩ := hW
      refine ⟨p-c*q,?_,?_⟩
      · have := sizeH_sub d p (c*q); have := sizeH_mul d c q
        omega
      · rw [show (fun i => Z i-c*W i-(p-c*q)*Y i)=
            (fun i => (Z i-p*Y i)-c*(W i-q*Y i)) by funext i; grind]
        exact (VSpan.linear d A).submul hp' hq' hc
  apply hs Good hg
  intro Z hz
  rcases List.mem_cons.mp hz with rfl|hm
  · refine ⟨1,sizeH_one d,?_⟩
    rw [show (fun i => Z i-1*Z i)=(fun _ => 0) by funext i; grind]
    exact (VSpan.linear d A).zero
  · refine ⟨0,sizeH_zero d,?_⟩
    rw [show (fun i => Z i-0*Y i)=Z by funext i; grind]
    exact VSpan.self d hm

theorem VSpan.exchange (hs : VSpan d (Y::A) X) (hn : ¬ VSpan d A X) :
    VSpan d (X::A) Y := by
  obtain ⟨c,hc,hrest⟩ := hs.split
  have hne : c≠0 := by
    intro h
    apply hn
    rwa [show (fun i => X i-c*Y i)=X by funext i; grind] at hrest
  have hi : sizeH d (1/c)=0 := by
    have hh : sizeH d (1/c) ≤ sizeH d 1 + sizeH d c :=
      sizeH_solve d hne (Field.div_mul_cancel hne)
    rw [sizeH_one,hc] at hh
    omega
  have h := VSpan.linear d (X::A)
  have hf := h.scale (h.sub (VSpan.self d (List.mem_cons_self)) (hrest.mono (List.subset_cons_of_subset _ (List.Subset.refl _)))) hi
  rwa [show times (1/c) (fun i => X i-(X i-c*Y i))=Y by funext i; unfold times; grind] at hf


theorem VSpan.swap_into (h : VSpan d (A++B) X) (hn : ¬ VSpan d B X) :
    ∃ D, D.length+1=A.length ∧ ∀ Y ∈ A++B, VSpan d (D++X::B) Y := by
  induction A with
  | nil => exact False.elim (hn h)
  | cons a A ih =>
    by_cases h' : VSpan d (A++B) X
    · obtain ⟨D,hD,cover⟩ := ih h'
      refine ⟨a::D,by simp [hD],?_⟩
      intro Y hy
      rcases List.mem_cons.mp hy with rfl|hm
      · exact VSpan.self d (by simp)
      · exact (cover Y hm).mono (fun _ hmem => List.mem_cons_of_mem _ hmem)
    · have he := VSpan.exchange (A:=A++B) (Y:=a) h h'
      have sub : X::(A++B) ⊆ A++X::B := by
        intro z hz; simp at hz ⊢; grind
      refine ⟨A,rfl,?_⟩
      intro Y hy
      rcases List.mem_cons.mp hy with rfl|hm
      · exact he.mono sub
      · exact VSpan.self d (sub (List.mem_cons_of_mem _ hm))

theorem VIndep.replace (h : VIndep d A) (sp : ∀ X ∈ A, VSpan d B X) :
    ∃ D, D.length+A.length=B.length ∧ ∀ Y ∈ B, VSpan d (D++A) Y := by
  induction A with
  | nil => exact ⟨B,by simp,fun _ hm => VSpan.self d (by simpa using hm)⟩
  | cons X A ih =>
    obtain ⟨hn,hi⟩ := h
    obtain ⟨D,hD,cover⟩ := ih hi (fun Y hy => sp Y (List.mem_cons_of_mem _ hy))
    have hx := (sp X (by simp)).trans cover
    obtain ⟨U,hU,hu⟩ := hx.swap_into hn
    exact ⟨U,by rw [List.length_cons]; omega,fun y hy => (cover _ hy).trans hu⟩

theorem VIndep.le (h : VIndep d A) (sp : ∀ X ∈ A, VSpan d B X) : A.length ≤ B.length := by
  obtain ⟨_,h',_⟩ := h.replace sp
  omega

theorem Span.trans (h : Span d s p) (hs : ∀ y ∈ s, Span d t y) : Span d t p :=
  h _ (Span.linear d t) hs

theorem independent_sublist (d : Divisors v) (s : List F) :
    ∃ t : List F, t.Sublist s ∧ Independent d t ∧ ∀ y ∈ s, Span d t y := by
  induction s with
  | nil => exact ⟨[],List.Sublist.refl _,by trivial,by simp⟩
  | cons a s ih =>
    obtain ⟨t,ht,hi,hspan⟩ := ih
    by_cases ha : Span d t a
    · refine ⟨t,ht.cons a,hi,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hm
      · exact ha
      · exact hspan _ hm
    · refine ⟨a::t,ht.cons_cons a,⟨ha,hi⟩,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hm
      · exact Span.self d (by simp)
      · exact (hspan _ hm).mono (fun _ hmem => List.mem_cons_of_mem _ hmem)


def scalarRow (x : F) : Unit → F := fun _ => x

theorem scalar_span (h : VSpan d (s.map scalarRow) (scalarRow p)) :
    Span d s p := by
  intro P hp hm
  have hlin : VLinear d (fun X : Unit → F => P (X ())) :=
    ⟨hp.zero,fun hx hy hc => hp.submul hx hy hc⟩
  apply h _ hlin
  intro X hx
  obtain ⟨x,hmem,rfl⟩ := List.mem_map.mp hx
  exact hm x hmem

theorem scalar_indep (h : Independent d s) : VIndep d (s.map scalarRow) := by
  induction s with
  | nil => trivial
  | cons x s ih =>
    obtain ⟨hn,h'⟩ := h
    exact ⟨fun hh => hn (scalar_span hh),ih h'⟩

theorem Independent.le (h : Independent d s) (sp : ∀ x ∈ s, Span d t x) :
    s.length ≤ t.length := by
  have hh : ∀ X ∈ s.map scalarRow, VSpan d (t.map scalarRow) X := by
    intro X hx U hu hm
    obtain ⟨x,hmem,rfl⟩ := List.mem_map.mp hx
    have hl : Linear d (fun p => U (scalarRow p)) :=
      ⟨hu.zero,fun hp hq hc => hu.submul hp hq hc⟩
    exact sp x hmem _ hl (fun a ha => hm _ (List.mem_map.mpr ⟨a,ha,rfl⟩))
  simpa using (scalar_indep h).le hh

structure Basis (d : Divisors v) (P : F → Prop) (s : List F) : Prop where
  mem : ∀ x ∈ s, P x
  independent : Independent d s
  span : ∀ x, P x → Span d s x

theorem make_basis (d : Divisors v)
    (h : ∃ s : List F, (∀ y ∈ s, P y) ∧ ∀ x, P x → Span d s x) :
    ∃ s, Basis d P s := by
  obtain ⟨t,ht,hsp⟩ := h
  obtain ⟨s,hs,hi,hm⟩ := independent_sublist d t
  exact ⟨s,fun x hx => ht x (hs.subset hx),hi,fun x hx => (hsp x hx).trans hm⟩

theorem factors_split (h : VSpan d ((s.map (fun c => times c X))++A) Y) :
    ∃ p : F, Span d s p ∧ VSpan d A (fun i => Y i-p*X i) := by
  let Good := fun Z : ι → F => ∃ p : F, Span d s p ∧ VSpan d A (fun i => Z i-p*X i)
  have hg : VLinear d Good := by
    constructor
    · refine ⟨0,(Span.linear d s).zero,?_⟩
      rw [show (fun i => 0-0*X i)=(fun _ => 0) by funext i; grind]
      exact (VSpan.linear d A).zero
    · intro Z W c hZ hW hc
      obtain ⟨p,hp,hp'⟩ := hZ
      obtain ⟨q,hq,hq'⟩ := hW
      refine ⟨p-c*q,(Span.linear d s).submul hp hq hc,?_⟩
      rw [show (fun i => Z i-c*W i-(p-c*q)*X i)=
            (fun i => (Z i-p*X i)-c*(W i-q*X i)) by funext i; grind]
      exact (VSpan.linear d A).submul hp' hq' hc
  apply h _ hg
  intro Z hz
  rcases List.mem_append.mp hz with hm|hm
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    refine ⟨p,Span.self d hp,?_⟩
    rw [show (fun i => times p X i-p*X i)=(fun _ => 0) by funext i; unfold times; grind]
    exact (VSpan.linear d A).zero
  · refine ⟨0,(Span.linear d s).zero,?_⟩
    rw [show (fun i => Z i-0*X i)=Z by funext i; grind]
    exact VSpan.self d hm

theorem add_independent_block (hp : Linear d P) (hm : ∀ x ∈ s, P x)
    (hi : Independent d s) (base : VIndep d A)
    (fresh : ∀ x, P x → x≠0 → ¬VSpan d A (times x X)) :
    VIndep d (s.map (fun c => times c X) ++ A) := by
  induction s with
  | nil => exact base
  | cons y s ih =>
    obtain ⟨hy,hi'⟩ := hi
    have hm' : ∀ x ∈ s, P x := fun _ hx => hm _ (List.mem_cons_of_mem _ hx)
    refine ⟨?_,ih hm' hi'⟩
    intro hz
    obtain ⟨p,hp',hvp⟩ := factors_split hz
    have hn : y-p≠0 := by
      intro he
      have he' : y=p := by grind
      exact hy (he' ▸ hp')
    apply fresh (y-p) (hp.sub (hm _ (by simp)) (hp' _ hp hm')) hn
    rwa [show (fun i => times y X i-p*X i)=times (y-p) X by
      funext i; unfold times; grind] at hvp

end
end CapWindowIX101
#print axioms CapWindowIX101.VIndep.replace
#print axioms CapWindowIX101.make_basis
#print axioms CapWindowIX101.add_independent_block
