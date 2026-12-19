import CapAffineSplit101

/-!
# From the original projective realization to hereditary affine incidence data

Every surviving 3+1 record is treated in one common chart. The horizontal
coordinate in the genuine characteristic-zero residue field is fixed for all
subfamilies; only the vertically normalized ordinates and directions vary.
-/

namespace CapAffineProject101
open Lean.Grind CapVal101 CapResidue101 CapBall101 CapHalves101 CapProject101
  CapTriple101 CapReduction101 CapAffineSplit101 CapAD101 CapForm101 CapOrient101
noncomputable section
open Classical
set_option maxHeartbeats 1300000
variable {F V I J : Type} [Field F] {v : Place F} {s : List V}
  {X : V → I → F} {h : V → Int} {g : V → V → Nat} {a b z : V}
  {f u : Form v I} {k : Nat} {r : F} {x : V → F}
  {E L : List (Quad V)} {q : Quad V → Four V} {role : V → CapChart101.Role}


def Exact (s : List V) (x : V → F) (v : Place F) (g : V → V → Nat) :=
  ∀ a ∈ s, ∀ b ∈ s, a≠b → Precise v (x a-x b) (g a b : Int)

theorem chart (p : Data s X v h g) (hv : ResidueZero v) (z : V) :
    ∃ (f u : Form v I) (c : F), (∀ a ∈ s, f.eval (X a)≠0) ∧
      Exact s (axis X f u c) v g ∧ axis X f u c z=0 := by
  obtain ⟨f,u,hf,he⟩ := p.scalar_preserves hv
  refine ⟨f,u,-scalar X f u z,hf,?_,by unfold axis; grind⟩
  intro a ha b hb hn
  unfold axis
  rw [show scalar X f u a+ -scalar X f u z-(scalar X f u b+ -scalar X f u z)=
    scalar X f u a-scalar X f u b by grind]
  exact he _ ha _ hb hn

theorem Exact.sep (he : Exact s x v g) : Separates s x := by
  intro a ha b hb hn
  have ht := (he _ ha _ hb hn).nz
  grind

theorem norm_diff (he : Exact s x v g) (hr : Precise v r (k:Int))
    (ha : a∈s) (hb : b∈s) (hne : a≠b) :
    Precise v (divided x r a-divided x r b) ((g a b : Int)-(k:Int)) := by
  have hn := hr.nz
  have h₁ : x a/r*r=x a := Field.div_mul_cancel hn
  have h₂ : x b/r*r=x b := Field.div_mul_cancel hn
  have h₃ : (x a-x b)/r*r=x a-x b := Field.div_mul_cancel hn
  have ht := (he _ ha _ hb hne).div hr
  rw [show (x a-x b)/r=divided x r a-divided x r b by unfold divided;grind] at ht
  exact ht

theorem norm_unit (he : Exact s x v g) (hr : Precise v r (k:Int))
    (ha : a∈s) (hb : b∈s) (hne : a≠b) (hv : g a b=k) :
    Precise v (divided x r a-divided x r b) 0 := by
  have ht := norm_diff he hr ha hb hne
  rw [hv,Int.sub_self] at ht
  exact ht

theorem norm_ball (he : Exact s x v g) (hr : Precise v r (k:Int))
    (hz : z∈s) (hzero : x z=0) (ha : a∈s) :
    At v (divided x r a) 0 ↔ Inside g z k a := by
  have h₁ : divided x r z=0 := by
    have hh : divided x r z*r=x z := Field.div_mul_cancel hr.nz
    have := hr.nz
    grind
  by_cases hne : z=a
  · subst a
    rw [h₁]
    exact ⟨fun _ => .inl rfl,fun _ => At.zero _ _⟩
  have ht := (norm_diff he hr hz ha hne).neg
  rw [h₁,show -(0-divided x r a)=divided x r a by grind] at ht
  constructor
  · intro h'
    have h₃ := h'.resolve_left ht.nz
    rw [ht.value] at h₃
    exact .inr (by omega)
  · intro h'
    have := Or.resolve_left h' hne
    exact ht.atLeast.lower (by omega)

theorem norm_match (he : Exact s x v g) (hr : Precise v r (k:Int))
    (ha : a∈s) (hb : b∈s) (ia : At v (divided x r a) 0)
    (ib : At v (divided x r b) 0)
    (h : red v (divided x r a)=red v (divided x r b)) :
    Match g k a b := by
  by_cases he' : a=b
  · exact .inl he'
  have ht := norm_diff he hr ha hb he'
  have hd := ((red_iff ia ib).mp h).resolve_left ht.nz
  rw [ht.value] at hd
  exact .inr (by omega)

def Finite (L : List J) (q : J → Four V) (a : V) :=
  ∃ i∈L, a=(q i).a ∨ a=(q i).b ∨ a=(q i).c

structure Pattern (s : List V) (L : List J) (q : J → Four V)
    (role : V → CapChart101.Role) (x : V → F) : Prop where
  family : Family s L q
  aligned : ∀ i ∈ L, (q i).Aligned role
  apart : ∀ a b : V, Finite L q a → Finite L q b → x a=x b → role a=role b
  split : ∀ t : List V, t ⊆ s → ∀ l : List J, l ⊆ L → l ≠ [] →
    CapLabels101.Rich l q → (∀ i ∈ l, (q i).InList t) →
      ∃ y : V → F, CapAffineSplit101.Split t l q x y

theorem finite_in (h : Selected s E g z k L q role) (ha : Finite L q a) :
    a∈s ∧ Inside g z k a := by
  obtain ⟨i,hi,h'⟩ := ha
  obtain ⟨a',b',c',_⟩ := h.fam.member i hi
  obtain ⟨ia,ib,ic,_⟩ := h.cluster i hi
  rcases h' with rfl|rfl|rfl
  · exact ⟨a',ia⟩
  · exact ⟨b',ib⟩
  · exact ⟨c',ic⟩

theorem selected_pattern (p : Data s X v h g) (hv : ResidueZero v)
    (hp : ∀ e ∈ E, proper e) (hm : ∀ e ∈ E, e.a∈s ∧ e.b∈s ∧ e.c∈s ∧ e.d∈s)
    (hl : Collinear X E) (hn : NoFlat X E)
    (sel : Selected s E g z k L q role) (hne : L≠[]) :
    ∃ x : V → K v, Pattern s L q role x := by
  obtain ⟨f,u,c,hf,he,hzero⟩ := chart p hv z
  let x := axis X f u c
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ hne
  let r := x (q i).a-x (q i).b
  have hr : Precise v r (k:Int) := by
    have ht := he _ (sel.fam.member i hi).1 _ (sel.fam.member i hi).2.1
      (sel.fam.distinct i hi).1
    rw [(sel.cluster i hi).2.2.2.2.1] at ht
    exact ht
  have hball {a : V} (ha : a∈s) := norm_ball he hr sel.center hzero ha
  refine ⟨reduced v (divided x r),sel.fam,sel.aligned,?_,?_⟩
  · intro a b fa fb hab
    obtain ⟨ha,ia⟩ := finite_in sel fa
    obtain ⟨hb,ib⟩ := finite_in sel fb
    exact sel.coherent a ha b hb (norm_match he hr ha hb
      ((hball ha).mpr ia) ((hball hb).mpr ib) hab)
  · intro t ht l hsub hne' hrich hm'
    have hs : l ⊆ E := fun _ h => sel.sub.subset (hsub h)
    have ha : ∀ j∈l, (q j).Aligned role := fun j h => sel.aligned _ (hsub h)
    have hg : ∀ j∈l, Reorder (convert j) (q j) := fun j h => sel.reorder _ (hsub h)
    obtain ⟨j,M,B,ha',hb'⟩ := choose_axis_coord hf he.sep hn hs hne' hg
      (rich_noCommon ha hrich) ht hm'
    refine reduce_split hr.nz hm' ?_ ha' hb' ?_
    · intro i' hi'
      have he' := hsub hi'
      obtain ⟨a,b,c,d⟩ := sel.fam.member i' he'
      obtain ⟨ia,ib,ic,id,hab,hac,_⟩ := sel.cluster i' he'
      have hd := sel.fam.distinct i' he'
      exact ⟨⟨(hball a).mpr ia,(hball b).mpr ib,(hball c).mpr ic,
        fun h => id ((hball d).mp h),norm_unit he hr a b hd.1 hab⟩,
        norm_unit he hr a c hd.2.1 hac⟩
    · intro i' hi'
      have h₁ := hs hi'
      exact erased (on_line hf he.sep j h₁ (hp i' h₁) (hm i' h₁) hl (hg i' hi')) M B

theorem pattern_tail (p : Data s X v h g) (hv : ResidueZero v)
    (hc : Close s g) (hs : s.Nodup) (hn' : 0 < s.length)
    (he : E.Nodup) (hp : ∀ e ∈ E, proper e)
    (hm : ∀ e ∈ E, e.a ∈ s ∧ e.b ∈ s ∧ e.c ∈ s ∧ e.d ∈ s)
    (hu : ∀ e ∈ E, ∀ f ∈ E, ∀ p ∈ edges e, p ∈ edges f → e=f)
    (hl : Collinear X E) (hn : NoFlat X E)
    (ht : 0 < pop E (tail g)) :
    ∃ (r : List (Quad V)) (q : Quad V → Four V) (role : V → CapChart101.Role)
      (x : V → K v), r.Sublist E ∧ (∀ i∈r, Reorder (convert i) (q i)) ∧
      Pattern s r q role x ∧
      (pop E (tail g))^4 ≤ (256^5*8)*s.length^6*r.length := by
  obtain ⟨z,k,r,q,role,sel,hsz⟩ := select_tail hc hs hn' he hp hm hu
  have hne : r ≠ [] := by
    intro h
    rw [h,List.length_nil,Nat.mul_zero] at hsz
    have hh := Nat.pow_pos (n:=4) ht
    omega
  obtain ⟨x,hx⟩ := selected_pattern p hv hp hm hl hn sel hne
  exact ⟨r,q,role,x,sel.sub,sel.reorder,hx,hsz⟩

def AffineSmall (s : List V) (E : List (Quad V)) (T : Nat) :=
  ∀ {A : Type} [Field A] [IsCharP A 0] (r : List (Quad V))
    (q : Quad V → Four V) (role : V → CapChart101.Role) (x : V → A),
    r.Sublist E → (∀ i ∈ r, Reorder (convert i) (q i)) →
    Pattern s r q role x → T*r.length < s.length^2

def budget (B : Nat) := ((2*B)^4*(256^4*8))*256

theorem pop_le (E : List (Quad V)) (g : V → V → Nat) :
    pop E (fun i => 0 < R g i) ≤ pop E (fun i => 0 < Q g i)+pop E (tail g) := by
  unfold pop
  rw [←mass_add]
  apply mass_mono
  intro i _
  by_cases h : 0 < R g i <;> by_cases h' : 0 < Q g i
  · simp [h,h']
  · have ht : tail g i := ⟨by omega,h⟩
    simp [h,h',ht]
  · simp [h]
  · simp [h]

theorem tail_small {B : Nat} (hB : 0<B)
    (p : Data s X v h g) (hv : ResidueZero v)
    (hc : Close s g) (hs : s.Nodup) (hn' : 0 < s.length)
    (he : E.Nodup) (hp : ∀ e ∈ E, proper e)
    (hm : ∀ e ∈ E, e.a ∈ s ∧ e.b ∈ s ∧ e.c ∈ s ∧ e.d ∈ s)
    (hu : ∀ e ∈ E, ∀ f ∈ E, ∀ p ∈ edges e, p ∈ edges f → e=f)
    (hl : Collinear X E) (hn : NoFlat X E)
    (hA : AffineSmall s E (budget B)) :
    pop E (tail g) ≤ s.length^2/(2*B) := by
  by_cases ht : 0 < pop E (tail g)
  · obtain ⟨r,q,role,x,hr,hr',hx,hsz⟩ := pattern_tail p hv hc hs hn' he hp hm hu hl hn ht
    letI := residue_char hv
    have hh := hA r q role x hr hr' hx
    unfold budget at hh
    rw [Nat.mul_assoc _ 256 r.length] at hh
    apply CapQBound101.transfer (by omega : 0<2*B) _ hh
    rw [show (256^4*8)*s.length^6*(256*r.length)=
      (256^5*8)*s.length^6*r.length by grind]
    exact hsz
  · exact Nat.le_trans (Nat.le_of_not_gt ht) (Nat.zero_le _)

variable {R₀ : Type} [Field R₀] [LE R₀] [LT R₀] [Std.IsLinearOrder R₀]
  [Std.LawfulOrderLT R₀] [OrderedRing R₀]

theorem support_six (hr : CapRank101.PositiveRoots R₀) (ha : CapWide101.Accumulates R₀)
    {B : Nat} (hB : 0<B) :
    ∃ m₀ : Nat, 1 ≤ m₀ ∧
    ∀ {V F I J : Type} [Field F] {s : List V} {E : List (Quad V)}
      {X : V → I → F} {P : List J} {v : J → Place F}
      {h : J → V → Int} {G : J → V → V → Nat} {H : Nat},
    Points s X P v h G H → m₀ ≤ s.length → s.Nodup → E.Nodup →
    (∀ e ∈ E, proper e) →
    (∀ e ∈ E, e.a ∈ s ∧ e.b ∈ s ∧ e.c ∈ s ∧ e.d ∈ s) →
    (∀ e ∈ E, ∀ f ∈ E, ∀ p ∈ edges e, p ∈ edges f → e=f) →
    Collinear X E → NoFlat X E → (∀ w∈P, ResidueZero (v w)) →
    AffineSmall s E (budget B) →
    ∀ w ∈ P, pop E (fun e => 0 < cost .six (G w) e) ≤ s.length^2 / B := by
  obtain ⟨m₀,h₀,ht⟩ := CapProject101.support hr ha (by omega : 0<2*B)
  refine ⟨m₀,h₀,?_⟩
  intro V F I J _ s E X P v h G H p hsz hd he hp hm hu hl hn hv hA w hw
  have h₁ : pop E (fun e => 0 < Q (G w) e) ≤ s.length^2 / (2*B) :=
    ht p hsz hd he hp hm hu hl hn hv w hw
  have h₂ := tail_small hB (data_of_points p w hw) (hv w hw) (p.close w hw) hd
    (by omega) he hp hm hu hl hn hA
  rw [Nat.le_div_iff_mul_le hB]
  rw [Nat.le_div_iff_mul_le (by omega : 0<2*B)] at h₁ h₂
  have h₃ := Nat.mul_le_mul_right B (pop_le E (G w))
  change pop E (fun e => 0<R (G w) e)*B ≤ s.length^2
  grind

end
end CapAffineProject101

#print axioms CapAffineProject101.selected_pattern
#print axioms CapAffineProject101.pattern_tail
#print axioms CapAffineProject101.support_six

