import C4Slim104

namespace Erdos104C4.Local
open Finset Erdos104.OrderDet UnitCircleNetwork
open UnitCircleNetwork.Chords UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open UnitCircleNetwork.T4.QE.Velocity UnitCircleNetwork.T4.QE.Packets
noncomputable section
open scoped Classical

variable {K F X Y Z : Type} [Field K] [Field F] {A : Subring K}
    {P I : Type*} {S : Finset P} {v : P → LocalOrder K} {B D : ℝ}
    {L : Finset I} {w : I → ℝ} {sl : RealSlice F} {H : X → Y → Z → Prop}
    {J : Realization F H} {n : ℕ}
    {s : Steps L w S B} {ev : A →+* F} {R : I → Y → Z → Prop}
    {U : Finset X} {V : Finset Y} {W : Finset Z}
    {axis : Bool} {k m : ℕ}

theorem attach_bill (U : Finset X) (V : Finset Y) (W : Finset Z)
    (E : I → X → Y → Z → Prop) :
    bill L w U V W E =
      bill L w univ univ univ (fun i (x : U) (y : V) (z : W) => E i x y z) := by
  unfold bill
  rw [←attach_eq_univ,←attach_eq_univ (s:=V),←attach_eq_univ (s:=W)]
  rw [←sum_attach U]
  refine sum_congr rfl fun x _ => ?_
  rw [←sum_attach V]
  refine sum_congr rfl fun y _ => ?_
  rw [←sum_attach W]

def cluster (g : Gauge I P K) (axis : Bool) (i : I) (h : ℝ) (u z : Pt K) :=
  (loc g i).filter.high (a g i - h) ((mirror axis u).1 - (mirror axis z).1) ∧
  (loc g i).filter.high (-a g i + h) ((mirror axis u).2 - (mirror axis z).2)

theorem cluster.rev {g : Gauge I P K} {i : I} {h : ℝ} {u z : Pt K}
    (t : cluster g axis i h u z) : cluster g axis i h z u := by
  unfold cluster
  rw [←neg_sub (mirror axis u).1 _,←neg_sub (mirror axis u).2 _]
  exact ⟨(loc g i).filter.neg t.1,(loc g i).filter.neg t.2⟩

def Few (g : Gauge I P K) (axis : Bool) (i : I) (h : ℝ) (d n : ℕ)
    (U : Finset X) (p : X → Pt K) :=
  ∀ z : Pt K, d^2 * (U.filter (fun x => cluster g axis i h z (p x))).card ≤ n

variable {g : Gauge I P K} {i : I} {h : ℝ} {d : ℕ}

theorem Few.attach {p : X → Pt K} (w : Few g axis i h d n U p) :
    Few g axis i h d n univ (fun x : U => p x) := by
  intro z
  rw [←attach_eq_univ,filter_attach (fun x => cluster g axis i h z (p x)),card_map,card_attach]
  exact w z

theorem Few.mono {p : X → Pt K} (w : Few g axis i h d n U p) {V : Finset X}
    (le : V ⊆ U) : Few g axis i h d n V p :=
  fun z => (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ le))).trans (w z)

def lane (g : Gauge I P K) (axis : Bool) (b : I → ℝ) (live : I → Prop)
    (p : X → Tower K) (q : Y → Tower K) (i : I) (x : X) (y : Y) :=
  live i ∧ cluster g axis i (b i) (p x).pos (q y).pos

theorem lanes {p : X → Tower K} {q : Y → Tower K} {b : I → ℝ} {live : I → Prop}
    (p₀ : ∀ i ∈ L, live i → Few g axis i (b i) d n U (fun x => (p x).pos))
    (q₀ : ∀ i ∈ L, live i → Few g axis i (b i) d n V (fun y => (q y).pos)) :
    FewNeighbors L U V (lane g axis b live p q) d n := by
  constructor
  · intro x _ i hi
    by_cases a : live i
    · refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (q₀ i hi a (p x).pos)
      exact fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.2⟩
    have eq : V.filter (lane g axis b live p q i x) = ∅ :=
      filter_eq_empty_iff.mpr fun y _ h => a h.1
    rw [eq,card_empty,Nat.mul_zero]; exact Nat.zero_le _
  intro y _ i hi
  by_cases t : live i
  · refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (p₀ i hi t (q y).pos)
    intro z h
    obtain ⟨hz,_,u⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hz,u.rev⟩
  have eq : U.filter (flip (lane g axis b live p q) i y) = ∅ :=
    filter_eq_empty_iff.mpr fun x _ h => t h.1
  rw [eq,card_empty,Nat.mul_zero]; exact Nat.zero_le _

structure Rare (g : Gauge I P K) (axis : Bool) (d n : ℕ) (f : Fieldwork k H K)
    (U : Finset X) (V : Finset Y) (W : Finset Z) (i : I) : Prop where
  q : Few g axis i (g.h i) d n V (fun y => (f.q y).pos)
  r : Few g axis i (g.h i) d n W (fun z => (f.r z).pos)
  ph : Few g axis i (g.h i/2) d n U (fun x => (f.p x).pos)
  qh : Few g axis i (g.h i/2) d n V (fun y => (f.q y).pos)
  rh : Few g axis i (g.h i/2) d n W (fun z => (f.r z).pos)

def marked (g : Gauge I P K) (axis : Bool) (d n : ℕ) (f : Fieldwork k H K)
    (U : Finset X) (V : Finset Y) (W : Finset Z) (i : I) (x : X) (y : Y) (z : Z) :=
  H x y z ∧ Rare g axis d n f U V W i ∧ cluster g axis i (g.h i) (f.q y).pos (f.r z).pos

theorem allocation (g : Gauge I P K) (axis : Bool) (d n : ℕ) (f : Fieldwork k H K)
    (L : Finset I) (U : Finset X) (V : Finset Y) (W : Finset Z) :
    ∃ G : Gates L U V W d n, ∀ i ∈ L, ∀ x y z,
      marked g axis d n f U V W i x y z → H x y z ∧
      Token g (Tower.display axis ∘ f.p) (Tower.display axis ∘ f.q)
        (Tower.display axis ∘ f.r) G i x y z := by
  let R := Rare g axis d n f U V W
  let half := fun i => g.h i / 2
  refine ⟨⟨lane g axis g.h R f.q f.r,lane g axis half R f.r f.p,
    lane g axis half R f.p f.q,lanes (fun _ _ w => w.q) (fun _ _ w => w.r),
    lanes (fun _ _ w => w.rh) (fun _ _ w => w.ph),lanes (fun _ _ w => w.ph) (fun _ _ w => w.qh)⟩,?_⟩
  rintro i _ x y z ⟨e,a,b⟩
  exact ⟨e,⟨a,b⟩,b,fun _ h k => ⟨⟨a,(cluster.rev (g:=g) (axis:=axis)
    (i:=i) (h:=half i) (u:=(f.q y).pos) (z:=(f.p x).pos) h)⟩,⟨a,k⟩⟩⟩

def Regular (g : Gauge I P K) (i : I) (h : ℝ) :=
  (∀ n : ℤ, a g i - h ≠ n) ∧ ∀ n : ℤ, -a g i + h ≠ n

theorem cluster_strict (e : Regular g i h) (axis : Bool) (x y : Pt K) :
    cluster g axis i h x y ↔
      (loc g i).inside (a g i - h) ((mirror axis x).1-(mirror axis y).1) ∧
      (loc g i).inside (-a g i + h) ((mirror axis x).2-(mirror axis y).2) := by
  have t {r : ℝ} (ne : ∀ m : ℤ, r ≠ m) {z : K} :
      (loc g i).filter.high r z ↔ (loc g i).inside r z :=
    or_congr_right ⟨fun t => lt_of_le_of_ne t (ne _),le_of_lt⟩
  exact and_congr (t e.1) (t e.2)

variable [CharZero F]

theorem sparse_classes (D0 : Grid.Split sl) (big : Large F) {e : ℝ} (he : 0 < e) :
    ∃ k₀ : ℕ, 2 < k₀ ∧ ∀ k : ℕ, k₀ ≤ k → ∀ C : ℝ, 0 < C → ∃ d N : ℕ, 0 < d ∧
      ∀ {X Y Z : Type} {H : X → Y → Z → Prop} {J J' : Realization F H} {n : ℕ},
      N ≤ n → Table J sl n → Table J' sl n → D2.Off J →
      ∀ {K : Type} [Field K] {P I : Type*} {S : Finset P} {v : P → LocalOrder K} {L : Finset I} {w : I → ℝ} {D : ℝ}
        {A A' : Subring K} {ev : A →+* F} {ev' : A' →+* F}
        {s : Steps L w S (factor k C * (2000*D))},
        0 < D → productBound S v → (∀ t ∈ S, Erdos104C3.constants (v t)) →
        ∀ (a : P → ℝ), (∀ p ∈ S, |a p| ≤ s.shift p) →
        (∑ p ∈ S, s.shift p ≤ D) → (∀ i ∈ L, 0 < s.h i) →
        ∀ (f : Fieldwork k H K), Rates f S v D (C*D) → Base ev f J →
        Physical sl ev' f J' v →
        ∀ (U : Finset X) (V : Finset Y) (W : Finset Z) (axis : Bool),
          bill L w U V W (marked (profile s v a) axis d n f U V W) ≤ e*n^2*D := by
  obtain ⟨k₀,hk,next⟩ := slim D0 big he
  refine ⟨k₀,hk,?_⟩
  intro k h₁ C hC
  obtain ⟨d,N,hd,test⟩ := next k h₁ C hC
  refine ⟨d,N,hd,?_⟩
  intro X Y Z H J J' n hn t t' off K _ P I S v L w D A A' ev ev' s pos pr cons a ok shift hp f
    cost ground phys U V W axis
  obtain ⟨G,marks⟩ := allocation (profile s v a) axis d n f L U V W
  exact test hn t t' off pos pr cons a ok shift hp f cost ground phys U V W axis G _ marks

end
end Erdos104C4.Local
