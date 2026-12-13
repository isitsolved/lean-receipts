import CapResidueBridge101

namespace CapPackPatterns101
open CapAD101 CapVal101 CapBall101 CapReduction101 CapResidueBridge101
open CapAffineSplit101 CapAffineProject101
open CapBoundedCone101 (Units first)
noncomputable section
open Classical
set_option autoImplicit false
variable {F V I : Type} [Field F] {v : Place F} {N M : ℕ}
    {s t : List V} {L r : List I} {q : I → Four V} {role : V → CapChart101.Role}
    {x : V → K v}
abbrev Slot (n : ℕ) := Fin (n+1)
abbrev State (N M : ℕ) := (Slot N → Prop) × (Slot M → Prop)
abbrev Labels (N M : ℕ) := Option (State N M) × Slot N

def label (hs : s.length≤N) (a : V) : Slot N :=
  ⟨s.idxOf a,Nat.lt_succ_of_le (List.idxOf_le_length.trans hs)⟩

def mask (hs : s.length≤N) (t : List V) : Slot N → Prop :=
  fun j => ∃ a∈t, label hs a = j

theorem mask_mem (hs : s.length≤N) (ht : t ⊆ s) (a : V) :
    mask hs t (label hs a) ↔ a∈t := by
  constructor
  · rintro ⟨b,hb,he⟩
    exact (List.idxOf_inj (ht hb)).mp (congrArg Fin.val he) ▸ hb
  exact fun ha => ⟨a,ha,rfl⟩

def origin (hs : s.length≤N) (p : Slot N → Prop) := s.filter fun a => decide (p (label hs a))

theorem recover (hs : s.length≤N) (ht : t ⊆ s) (a : V) :
    a∈origin hs (mask hs t) ↔ a∈t := by
  simp only [origin,List.mem_filter,decide_eq_true_eq,mask_mem hs ht]
  exact ⟨And.right,fun h => ⟨ht h,h⟩⟩

def pack (s : List V) (x : V → K v) (i : Slot N) : K v :=
  ((s.map x)[i.val]?).getD 0

theorem unpack (hs : s.length≤N) {a : V} (ha : a∈s) (x : V → K v) :
    pack s x (label hs a) = x a := by
  simp only [pack,label,List.getElem?_map,List.getElem?_idxOf ha]
  rfl

theorem split_transport {B : Type} [Lean.Grind.Field B]
    {x y : V → B} {t t' : List V} {l l' : List I}
    (ht : ∀ a, a∈t ↔ a∈t') (hl : ∀ i, i∈l ↔ i∈l')
    (h : Split t l q x y) : Split t' l' q x y := by
  obtain ⟨⟨i,hi,base⟩,⟨a,ha,vary⟩,inc⟩ := h
  exact ⟨⟨i,(hl i).mp hi,base⟩, ⟨a,(ht a).mp ha,vary⟩,fun i hi => inc i ((hl i).mpr hi)⟩

theorem all_splits (hs : s.length≤N) (hL : L.length≤M) (q : I → Four V) (x : V → K v) :
    ∃ y : State N M → V → K v, ∀ (t : List V), t⊆s → ∀ (l : List I), l⊆L →
      (∃ z : V → K v, Split t l q x z) →
      Split t l q x (y (mask hs t,mask hL l)) := by
  have h (w : State N M) : ∃ y : V → K v,
      (∃ z : V → K v, Split (origin hs w.1) (origin hL w.2) q x z) →
        Split (origin hs w.1) (origin hL w.2) q x y := by
    by_cases e : ∃ z : V → K v, Split (origin hs w.1) (origin hL w.2) q x z
    · exact ⟨e.choose,fun _ => e.choose_spec⟩
    exact ⟨fun _ => 0,fun he => (e he).elim⟩
  choose y hy using h
  refine ⟨y,?_⟩
  rintro t ht l hl ⟨z,hz⟩
  apply split_transport (recover hs ht) (recover hL hl)
  exact hy (mask hs t,mask hL l) ⟨z,split_transport (fun a => (recover hs ht a).symm)
    (fun i => (recover hL hl i).symm) hz⟩
theorem affine_test {B : Type} [Lean.Grind.Field B] {x y : V → B} {p : Four V} :
    Incides x y p ↔
      y p.a + y p.d*x p.b = y p.b + y p.d*x p.a ∧
      y p.a + y p.d*x p.c = y p.c + y p.d*x p.a := by
  constructor
  · rintro ⟨b,h₁,h₂,h₃⟩
    rw [h₁,h₂,h₃]
    constructor <;> grind
  rintro ⟨h₁,h₂⟩
  exact ⟨y p.a-y p.d*x p.a,by grind,by grind,by grind⟩

theorem lift_pattern (hs : s.length≤N) (hL : L.length≤M)
    (table : HasTables v (Labels N M)) (p : Pattern s L q role x) :
    ∃ z : V → ℂ, Pattern s L q role z := by
  obtain ⟨y,hy⟩ := all_splits hs hL q x
  let value : Labels N M → K v := fun a => pack s (a.1.elim x y) a.2
  obtain ⟨w,test⟩ := table value
  let X : V → ℂ := fun a => w (none,label hs a)
  have val (j : Option (State N M)) (a : V) (ha : a∈s) :
      value (j,label hs a) = j.elim x y a := unpack hs ha _
  refine ⟨X,p.family,p.aligned,?_,?_⟩
  · have mem {a} (h : CapAffineProject101.Finite L q a) : a∈s := by
      obtain ⟨i,hi,ha⟩ := h
      obtain ⟨a',b',c',_⟩ := p.family.member i hi
      rcases ha with rfl|rfl|rfl <;> assumption
    intro a b ha hb he
    have h := (test.eq (none,label hs a) (none,label hs b)).mpr he
    rw [val _ _ (mem ha),val _ _ (mem hb)] at h
    exact p.apart _ _ ha hb h
  intro t ht l hl hne rich hm
  let j := (mask hs t,mask hL l)
  let Y : V → ℂ := fun a => w (some j,label hs a)
  have zeros (a) (ha : a∈s) : y j a=0 ↔ Y a=0 := by
    have h := test.zero (some j,label hs a)
    rw [val _ _ ha] at h
    exact h
  obtain ⟨⟨i,hi,za,zb,zc,zd⟩,⟨a,ha,va⟩,inc⟩ := hy t ht l hl (p.split t ht l hl hne rich hm)
  obtain ⟨ma,mb,mc,md⟩ := p.family.member i (hl hi)
  refine ⟨Y,⟨i,hi,(zeros _ ma).mp za,(zeros _ mb).mp zb,(zeros _ mc).mp zc,
    (zeros _ md).mp zd⟩,⟨a,ha,mt (zeros _ (ht ha)).mpr va⟩,?_⟩
  intro e he
  obtain ⟨h₁,h₂⟩ := affine_test.mp (inc e he)
  obtain ⟨pa,pb,pc,pd⟩ := p.family.member e (hl he)
  have law {a b d} (ha : a∈s) (hb : b∈s) (hd : d∈s)
      (h : y j a+y j d*x b = y j b+y j d*x a) :
      Y a+Y d*X b = Y b+Y d*X a := by
    have eq := test.compare (some j,label hs a) (some j,label hs d) (none,label hs b)
      (some j,label hs b) (some j,label hs d) (none,label hs a)
    rw [val _ _ ha,val _ _ hd,val _ _ hb,val _ _ hb,val _ _ ha] at eq
    exact eq.mp h
  exact affine_test.mpr ⟨law pa pb pd h₁,law pa pc pd h₂⟩
open CapProtect101 CapPacking101 CapProjectionIX101 CapGermField101

/-- The original real support and all labelled edges are untouched.
The complex table replaces only the auxiliary horizontal coordinate
and all the split witnesses at once. -/
theorem bounded_affine (aff : PhysicalAffine ℝ V) {J : ℕ} (hj : 0<J) :
    ∃ n₀ : ℕ, 0<n₀ ∧ ∀ (M : ℕ) (F : Type) [Field F] [Countable F],
    ∃ P : ℕ, ∀ {v : Place F} {s : List V} {E : List (Quad V)} {Y : V → XYZ → ℝ},
      n₀≤s.length → s.length≤M → FrameGraph s E Y → ThinLines s Y →
      Units (first v) P → CapPairCharts101.SmallAt v s E J := by
  obtain ⟨cap,clear⟩ := aff
  obtain ⟨n₀,hn,run⟩ := injective_reduction (complete_roots complete_real)
    (complete_accumulates complete_real) cap hj
  refine ⟨n₀,hn,?_⟩
  intro M A field count
  obtain ⟨P,hp⟩ := finite_transfer A (Labels M (M*M))
  refine ⟨P,?_⟩
  intro v s E Y hlo hhi frame thin units r q role x sub ord pat
  have lr := sub.length_le.trans ((count_marks frame).trans (Nat.mul_le_mul hhi hhi))
  obtain ⟨z,pattern⟩ := lift_pattern hhi lr (hp v units) pat
  let π := CapAnchorForms101.cplane (RingHom.id ℂ)
  exact run π frame.nv hlo pattern (ClearWindow.clear (clear s E Y frame thin) π sub ord pattern)
end
end CapPackPatterns101
#print axioms CapPackPatterns101.all_splits
#print axioms CapPackPatterns101.lift_pattern
#print axioms CapPackPatterns101.bounded_affine
