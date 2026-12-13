import CapPairCharts101

namespace CapPairCharts101
open CapAD101 CapVal101 CapResidue101 CapWide101 CapForm101
open CapBoundedCone101 (Units first)
open CapBall101 CapOrient101 CapProject101 CapQBound101 CapHalves101
open CapAffineProject101 CapTriple101 CapReduction101 CapAffineSplit101
noncomputable section
open Classical
set_option autoImplicit false
variable {F V I : Type} [Field F] {v : Place F} {k : ℕ} {s : List V}
    {E L : List (Quad V)} {X : V → I → F} {x : V → F} {z : V}
    {f u : Form v I} {g : V → V → ℕ}
    {q : Quad V → Four V} {role : V → CapChart101.Role}
theorem shift_nonzero {j : ℤ} (s : List V) (hv : Units (first v) s.length) (x : V → F)
    {d : F} (hd : Precise v d j) :
    ∃ r : F, At v r j ∧ ∀ a ∈ s, x a+r≠0 := by
  obtain ⟨n,_,hn⟩ := CapBoundedForm101.bounded_free s (fun a n => x a+cnt F n*d=0)
    (fun _ _ _ _ he hb hu hw => CapBoundedForm101.two_bad hv (.inr hd) he hb (.inl hu) (.inl hw))
  have h := (cnt_at v n).mul hd.atLeast
  rw [Int.zero_add] at h
  exact ⟨_,h,hn⟩

theorem build_axis (hx : Exact s (scalar X f u) v g) (hv : Units (first v) s.length)
    {z : V} (hz : z∈s) {k : Nat}
    (hi : ∃ a ∈ s, z≠a ∧ k≤g z a) :
    ∃ c : F,
      (∀ a ∈ s, axis X f u c a≠0) ∧ Separates s (axis X f u c) ∧
      ∀ a ∈ s, At v (axis X f u c a) (k:Int) ↔ Inside g z k a := by
  obtain ⟨a,ha,he,hk⟩ := hi
  obtain ⟨r,hr,hn⟩ := shift_nonzero s hv (fun b => scalar X f u b-scalar X f u z)
    (hx z hz a ha he)
  have hrt := hr.lower (by omega : (k:Int) ≤ g z a)
  let c := r-scalar X f u z
  have eq (b : V) : axis X f u c b=scalar X f u b-scalar X f u z+r := by
    unfold axis c; grind
  refine ⟨c,fun b hb => by rw [eq]; exact hn b hb,?_,?_⟩
  · intro a ha b hb hn'
    have := (hx a ha b hb hn').nz
    rw [eq,eq]
    grind
  · intro b hb
    rw [eq]
    by_cases he' : z=b
    · subst b
      rw [show scalar X f u z-scalar X f u z+r=r by grind]
      exact ⟨fun _ => .inl rfl,fun _ => hrt⟩
    have hh := hx z hz b hb he'
    constructor
    · intro h'
      have hl := (h'.sub hrt).neg
      rw [show -(scalar X f u b-scalar X f u z+r-r)=scalar X f u z-scalar X f u b
        by grind] at hl
      have he := hl.resolve_left hh.nz
      rw [hh.value] at he
      exact .inr (by omega)
    · intro h'
      have he := Or.resolve_left h' he'
      have hl := (hh.atLeast.lower (by omega : (k:Int)≤g z b)).neg
      rw [show -(scalar X f u z-scalar X f u b)=scalar X f u b-scalar X f u z by grind] at hl
      exact hl.add hrt

theorem project (hf' : ∀ a∈s, f.eval (X a)≠0)
    (hex : Exact s (scalar X f u) v g) (hv : Units (first v) s.length)
    (hp : ∀ e ∈ E, proper e)
    (hm : ∀ e ∈ E, e.a∈s ∧ e.b∈s ∧ e.c∈s ∧ e.d∈s)
    (hl : Collinear X E) (hn : NoFlat X E) : Projectible s E v g := by
  intro z hz k _ L hL he q hf hgood
  have hi : ∃ a ∈ s, z≠a ∧ k≤g z a := by
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ he
    have ha := (hf.member i hi).1
    have hb := (hf.member i hi).2.1
    have ht := (hgood i hi).2
    by_cases h : z=(q i).a
    · have hne : z≠(q i).b := by rw [h];exact (hf.distinct i hi).1
      exact ⟨_,hb,hne,Or.resolve_left ht.2.1 hne⟩
    · exact ⟨_,ha,h,Or.resolve_left ht.1 h⟩
  obtain ⟨c,hz',hs,hx⟩ := build_axis hex hv hz hi
  refine ⟨axis X f u c,hz',hs,?_,?_⟩
  · intro i hi
    obtain ⟨ha,hb,hc,hd⟩ := hf.member i hi
    left
    rw [show Int.ofNat k=(k:Int) by rfl,hx _ ha,hx _ hb,hx _ hc,hx _ hd]
    exact (hgood i hi).2
  · intro t ht r hr he' hno hmem
    obtain ⟨j,M,B,ha,hb⟩ := choose_axis_coord hf' hs hn (fun _ h => hL.subset (hr h)) he'
      (fun i h => (hgood i (hr h)).1) hno ht hmem
    refine ⟨_,ha,hb,?_⟩
    intro i hi
    have h' := hL.subset (hr hi)
    exact erased (on_line hf' hs j h' (hp i h') (hm i h') hl (hgood i (hr hi)).1) M B


theorem chart (hex : Exact s (scalar X f u) v g) (z : V) :
    ∃ c : F, Exact s (axis X f u c) v g ∧ axis X f u c z=0 := by
  refine ⟨-scalar X f u z,?_,by unfold axis;simp⟩
  intro a ha b hb hn
  unfold axis
  rw [add_sub_add_right_eq_sub]
  exact hex _ ha _ hb hn

theorem selected_pattern (hf : ∀ a∈s, f.eval (X a)≠0)
    (hex : Exact s (scalar X f u) v g)
    (hp : ∀ e ∈ E, proper e) (hm : ∀ e ∈ E, e.a∈s ∧ e.b∈s ∧ e.c∈s ∧ e.d∈s)
    (hl : Collinear X E) (hn : NoFlat X E)
    (sel : Selected s E g z k L q role) (hne : L≠[]) :
    ∃ x : V → K v, Pattern s L q role x := by
  obtain ⟨c,he,hzero⟩ := chart hex z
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

theorem pattern_tail (hf : ∀ a∈s, f.eval (X a)≠0)
    (hex : Exact s (scalar X f u) v g)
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
  obtain ⟨x,hx⟩ := selected_pattern hf hex hp hm hl hn sel hne
  exact ⟨r,q,role,x,sel.sub,sel.reorder,hx,hsz⟩


def SmallAt (v : Place F) (s : List V) (E : List (Quad V)) (T : ℕ) :=
  ∀ (r : List (Quad V)) (q : Quad V → Four V) (role : V → CapChart101.Role) (x : V → K v),
    r.Sublist E → (∀ i∈r, Reorder (convert i) (q i)) →
    Pattern s r q role x → T*r.length < s.length^2

theorem tail_small {B : Nat} (hB : 0<B)
    (hf : ∀ a∈s, f.eval (X a)≠0)
    (hex : Exact s (scalar X f u) v g)
    (hc : Close s g) (hs : s.Nodup) (hn' : 0 < s.length)
    (he : E.Nodup) (hp : ∀ e ∈ E, proper e)
    (hm : ∀ e ∈ E, e.a ∈ s ∧ e.b ∈ s ∧ e.c ∈ s ∧ e.d ∈ s)
    (hu : ∀ e ∈ E, ∀ f ∈ E, ∀ p ∈ edges e, p ∈ edges f → e=f)
    (hl : Collinear X E) (hn : NoFlat X E)
    (hA : SmallAt v s E (budget B)) :
    pop E (tail g) ≤ s.length^2/(2*B) := by
  by_cases ht : 0 < pop E (tail g)
  · obtain ⟨r,q,role,x,hr,hr',hx,hsz⟩ := pattern_tail hf hex hc hs hn' he hp hm hu hl hn ht
    have hh := hA r q role x hr hr' hx
    unfold budget at hh
    rw [Nat.mul_assoc _ 256 r.length] at hh
    apply CapQBound101.transfer (by omega : 0<2*B) _ hh
    rw [show (256^4*8)*s.length^6*(256*r.length)=
      (256^5*8)*s.length^6*r.length by grind]
    exact hsz
  · exact Nat.le_trans (Nat.le_of_not_gt ht) (Nat.zero_le _)


open CapGermField101 CapProjectionIX101

def price (n : ℕ) := n+n*n+CapBoundedCone101.bound n

theorem price_mono {m n : ℕ} (h : m≤n) : price m≤price n :=
  Nat.add_le_add (Nat.add_le_add h (Nat.mul_le_mul h h)) (CapBoundedCone101.bound_mono h)

/-- The 2+2 argument requires only the indicated finite list of unit
conditions. There is no infinitude assumption on the residue field. -/
theorem uniform_chart {B : ℕ} (hB : 0<B) :
    ∃ N : ℕ, 1≤N ∧ ∀ {F V I : Type} [Field F] {s : List V} {E : List (Quad V)}
      {X : V → I → F} {v : Place F} {f g : Form v I} {Y : V → XYZ → ℝ},
      N≤s.length → FrameGraph s E Y → Collinear X E → NoFlat X E →
      Units (first v) (price s.length) → SmallAt v s E (budget B) →
      Chart s X v f g → B*pop E (cost v X f g) ≤ s.length^2 := by
  obtain ⟨N,hn,qsmall⟩ := CapBoundedCone101.uniform_Q
    (complete_roots complete_real) (complete_accumulates complete_real) (B:=2*B) (by omega)
  refine ⟨N,hn,?_⟩
  intro F V I inst s E X v f g Y hsize r hl nf hv sm ch
  have h₁ := qsmall hsize r.nv r.nd r.g.properE r.g.vertices r.uq
    (hv.down (by unfold price;omega)) ch.close (project ch.denom ch.exact
      (hv.down (by unfold price;omega)) r.g.properE r.g.vertices hl nf)
  have h₂ := tail_small hB ch.denom ch.exact ch.close r.nv (by omega) r.nd
    r.g.properE r.g.vertices r.uq hl nf sm
  have hh := le_trans (pop_le E (distance v (scalar X f g))) (Nat.add_le_add h₁ h₂)
  apply le_trans (Nat.mul_le_mul_left B hh)
  rw [←two_mul,←Nat.mul_assoc,Nat.mul_comm B]
  exact Nat.mul_div_le _ _

theorem mixed_threshold {J : ℕ} (hj : 0<J) :
    ∃ N : ℕ, 1≤N ∧ ∀ {F V I : Type} [Field F] [CharZero F] [Fintype I]
      {s : List V} {E : List (Quad V)} {X : V → I → F} {v : Place F}
      {z : I → F} {Y : V → XYZ → ℝ},
      N≤s.length → FrameGraph s E Y → CapAnchorForms101.Rows s E X F →
      Collinear X E → NoFlat X E → Units (first v) (price s.length) →
      SmallAt v s E (budget (4*J)) → (∃ π, π≠0 ∧ At v π 1) →
      CapLattice101.primitive v z →
      J*pop E (CapAnchorForms101.Cut (CapLattice101.inside v X z)) < s.length^2 := by
  obtain ⟨N,hn,bound⟩ := uniform_chart (B:=4*J) (by omega)
  refine ⟨N,hn,?_⟩
  intro F V I inst cz fi s E X v z Y hsize r h hl nf hv sm place hz
  obtain ⟨π,hn',hp⟩ := place
  have pos : 0<s.length := by omega
  obtain ⟨f,g,u,fg,gu,cost⟩ := pair_budget r h (hv.down (by unfold price;omega))
    (List.ne_nil_of_length_pos pos) π hn' hp hz
  have h₁ := bound hsize r hl nf hv sm fg
  have h₂ := bound hsize r hl nf hv sm gu
  have hh := Nat.mul_le_mul_left J cost
  rw [Nat.mul_add] at hh
  rw [Nat.mul_assoc] at h₁ h₂
  have := Nat.pow_pos (n:=2) pos
  omega
end
end CapPairCharts101
#print axioms CapPairCharts101.pattern_tail
#print axioms CapPairCharts101.uniform_chart
#print axioms CapPairCharts101.mixed_threshold
