import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

import Mathlib.Data.Prod.Lex
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.WithBot

import FormalConjectures.ErdosProblems.«104»
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Cardinality
import Fixed104
/-! Register the concrete complex field for the Std-only argument. -/
namespace UnitCircleNetwork.T4.QE.Concrete
open Polynomial
open Chords Chords.T3Fiber

noncomputable def slice : RealSlice ℂ where
  star := starRingEnd ℂ
  twice := by intro z; simp
  sub := map_sub _
  mul := map_mul _
  four := Complex.conj_ofNat 4

theorem nonreal : ∃ z, ¬Grid.Real slice z := by
  refine ⟨Complex.I,?_⟩
  change (starRingEnd ℂ) Complex.I ≠ Complex.I
  rw [Complex.conj_I]
  intro h
  apply Complex.I_ne_zero
  linear_combination (-1/2:ℂ) * h

theorem large : Large ℂ := by
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  intro P he
  by_contra! h
  have q : ∀ n : ℕ, Set.Countable {z : ℂ | P n z} := by
    intro n
    obtain ⟨k,v,i⟩ := he n
    exact i.countable
  have eq : (⋃ n, {z : ℂ | P n z}) = Set.univ := by
    ext z; simpa using h z
  have m := Set.countable_iUnion q
  rw [eq] at m
  exact not_countable (Set.countable_univ_iff.mp m)

noncomputable def pack (a : ℂ) : List ℂ → Polynomial ℂ
  | [] => C a
  | b::l => C b + X * pack a l

theorem eval_pack (a : ℂ) (l : List ℂ) (x : ℂ) :
    (pack a l).eval x = ev a l x := by
  induction l with
  | nil => simp [pack,ev]
  | cons b l ih => rw [pack,ev,eval_add,eval_mul,eval_C,eval_X,ih]

theorem degree_pack (a : ℂ) (ha : a≠0) (l : List ℂ) :
    pack a l≠0 ∧ (pack a l).natDegree=l.length := by
  induction l with
  | nil => simp [pack,ha]
  | cons b l ih =>
    have u : (C b).natDegree < (X * pack a l).natDegree := by
      rw [natDegree_C,natDegree_X_mul ih.1]
      omega
    have m : (pack a (b::l)).natDegree=l.length+1 := by
      rw [pack,natDegree_add_eq_right_of_natDegree_lt u,natDegree_X_mul ih.1,ih.2]
    exact ⟨by intro h; rw [h,natDegree_zero] at m; omega,m⟩

theorem closed : Closed ℂ := by
  intro a ha b l
  have d : (pack a (b::l)).degree ≠ 0 := by
    intro h
    have u := natDegree_eq_of_degree_eq_some (p:=pack a (b::l)) (n:=0) (by simpa using h)
    rw [(degree_pack a ha _).2] at u
    simp at u
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root _ d
  exact ⟨z,by rw [←eval_pack]; exact hz⟩

theorem twoBound (web : ∀ d, WebTest slice d) (d : Nat) :
    ∃ C, Output slice d C :=
  fixedForm closed large nonreal web d

end UnitCircleNetwork.T4.QE.Concrete

/- The standard isometry to the complex plane and its two split coordinates. -/
namespace UnitCircleNetwork.T4.QE.Concrete
open EuclideanGeometry

noncomputable def plane (p : EuclideanSpace ℝ (Fin 2)) : Chords.Pt ℂ :=
  let z := Complex.orthonormalBasisOneI.repr.symm p
  (z,starRingEnd ℂ z)

theorem plane_injective : Function.Injective plane := by
  intro p q h
  exact Complex.orthonormalBasisOneI.repr.symm.injective (congrArg Prod.fst h)

theorem plane_real (p : EuclideanSpace ℝ (Fin 2)) : (plane p).2 = slice.star (plane p).1 := rfl

theorem on_iff (p c : EuclideanSpace ℝ (Fin 2)) : Chords.on (plane p) (plane c) ↔ dist p c=1 := by
  let E := Complex.orthonormalBasisOneI.repr.symm
  change (E p-E c)*(starRingEnd ℂ (E p)-starRingEnd ℂ (E c))=1 ↔ _
  rw [←map_sub (starRingEnd ℂ),Complex.mul_conj,Complex.normSq_eq_norm_sq,←dist_eq_norm,
    E.isometry.dist_eq p c]
  rw [←Complex.ofReal_one,Complex.ofReal_inj]
  constructor
  · intro e
    nlinarith [dist_nonneg (x:=p) (y:=c)]
  · intro e
    rw [e,one_pow]

theorem on_sphere (p : EuclideanSpace ℝ (Fin 2)) (s : Sphere (EuclideanSpace ℝ (Fin 2)))
    (r : s.radius=1) :
    Chords.on (plane p) (plane s.center) ↔ p∈s := by
  rw [on_iff,EuclideanGeometry.mem_sphere,r]

end UnitCircleNetwork.T4.QE.Concrete


namespace Erdos104.Extract

open UnitCircleNetwork
open UnitCircleNetwork.Chords UnitCircleNetwork.Spectral


variable {F I X : Type} [Lean.Grind.Field F]

private theorem half (f : I → Fin 2) (l : List I) (h : l.Nodup) :
    ∃ k : List I, k.Nodup ∧ (∀ i, i ∈ k → i ∈ l) ∧ l.length ≤ 2*k.length ∧
      ∀ i j, i ∈ k → j ∈ k → f i = f j := by
  have split : (l.filter fun i => f i == 0).length +
      (l.filter fun i => f i == 1).length = l.length := by
    clear h
    induction l with
    | nil => rfl
    | cons i l ih =>
      have e : f i = 0 ∨ f i = 1 := by omega
      rcases e with e|e <;> simp only [List.filter_cons,e] <;> simp <;> omega
  by_cases e : l.length ≤ 2*(l.filter fun i => f i == 0).length
  · refine ⟨_, h.filter _,fun _ i => (List.mem_filter.mp i).1,e,?_⟩
    intro i j a b
    exact (eq_of_beq (List.mem_filter.mp a).2).trans (eq_of_beq (List.mem_filter.mp b).2).symm
  · refine ⟨l.filter fun i => f i == 1,h.filter _,fun _ i => (List.mem_filter.mp i).1,
        by omega,?_⟩
    intro i j a b
    exact (eq_of_beq (List.mem_filter.mp a).2).trans (eq_of_beq (List.mem_filter.mp b).2).symm

open Classical in
noncomputable def mark (p q c : Pt F) : Fin 2 :=
  if h : centers p q c then (centerCount p q).choose ⟨c,h⟩ else 0

theorem sameMark {p q c d : Pt F} (a : centers p q c) (b : centers p q d)
    (e : mark p q c = mark p q d) : c=d := by
  rw [mark,mark,dif_pos a,dif_pos b] at e
  exact congrArg Subtype.val ((centerCount p q).choose_spec e)

/-- A role-labelled choice of one triple for each of a collection of distinct centers. -/
structure Batch (F I X : Type) [Lean.Grind.Field F] where
  pt : X → Pt F
  ctr : I → Pt F
  cinj : Function.Injective ctr
  x : I → X
  y : I → X
  z : I → X
  valid : ∀ i, Triple (pt (x i)) (pt (y i)) (pt (z i)) (ctr i)

namespace Batch

variable (B : Batch F I X)

noncomputable abbrev code (x y : I → X) (i : I) : Fin 2 :=
  mark (B.pt (x i)) (B.pt (y i)) (B.ctr i)

def unique (x y : I → X) (k : List I) :=
  ∀ i j, i ∈ k → j ∈ k → x i = x j → y i = y j → i = j

theorem resolve (x y : I → X) (k : List I)
    (a : ∀ i, centers (B.pt (x i)) (B.pt (y i)) (B.ctr i))
    (b : ∀ i j, i ∈ k → j ∈ k → B.code x y i = B.code x y j) : unique x y k := by
  intro i j hi hj ex ey
  apply B.cinj
  have h := b i j hi hj
  unfold code at h
  rw [ex,ey] at h
  exact sameMark (by rw [← ex,← ey]; exact a i) (a j) h

theorem select (l : List I) (nd : l.Nodup) :
    ∃ k : List I, k.Nodup ∧ l.length ≤ 8*k.length ∧
      unique B.x B.y k ∧ unique B.x B.z k ∧ unique B.y B.z k := by
  obtain ⟨s,ns,_,us,es⟩ := half (B.code B.x B.y) l nd
  obtain ⟨t,nt,st,ut,et⟩ := half (B.code B.x B.z) s ns
  obtain ⟨k,nk,tk,uk,ek⟩ := half (B.code B.y B.z) t nt
  refine ⟨k,nk,by omega,B.resolve _ _ _ ?_ ?_,B.resolve _ _ _ ?_ ?_,B.resolve _ _ _ ?_ ek⟩
  · intro i
    obtain ⟨a,b,_,p,_⟩ := B.valid i
    exact ⟨p,a,b⟩
  · exact fun i j u v => es i j (st _ (tk _ u)) (st _ (tk _ v))
  · intro i
    obtain ⟨a,_,c,_,_,p⟩ := B.valid i
    exact ⟨p,a,c⟩
  · exact fun i j u v => et i j (tk _ u) (tk _ v)
  · intro i
    obtain ⟨_,b,c,_,p,_⟩ := B.valid i
    exact ⟨p,b,c⟩

def rows (k : List I) (x y z : X) := ∃ i, i ∈ k ∧ B.x i=x ∧ B.y i=y ∧ B.z i=z

theorem latin {k : List I} (xy : unique B.x B.y k) (xz : unique B.x B.z k)
    (yz : unique B.y B.z k) : Latin (B.rows k) where
  x := by
    rintro _ _ _ _ ⟨i,h,rfl,rfl,rfl⟩ ⟨j,g,rfl,b,c⟩
    exact congrArg B.x (yz _ _ h g b.symm c.symm)
  y := by
    rintro _ _ _ _ ⟨i,h,rfl,rfl,rfl⟩ ⟨j,g,a,rfl,c⟩
    exact congrArg B.y (xz _ _ h g a.symm c.symm)
  z := by
    rintro _ _ _ _ ⟨i,h,rfl,rfl,rfl⟩ ⟨j,g,a,b,rfl⟩
    exact congrArg B.z (xy _ _ h g a.symm b.symm)

open Classical in
noncomputable def center (k : List I) (x y z : X) : Pt F :=
  if h : B.rows k x y z then B.ctr h.choose else (0,0)

theorem center_eq {k : List I} {x y z : X} (h : B.rows k x y z) :
    B.center k x y z = B.ctr h.choose := by rw [center,dif_pos h]

noncomputable def model (k : List I) : Realization F (B.rows k) where
  p := B.pt
  q := B.pt
  r := B.pt
  c := B.center k
  tri := by
    intro x y z h
    obtain ⟨_,a,b,c⟩ := h.choose_spec
    rw [B.center_eq h]
    have q := B.valid h.choose
    rw [a,b,c] at q
    exact q
  distinct := by
    intro x y z u v w h g e
    rw [B.center_eq h,B.center_eq g] at e
    obtain ⟨_,a,b,c⟩ := h.choose_spec
    obtain ⟨_,a',b',c'⟩ := g.choose_spec
    rw [B.cinj e] at a b c
    exact ⟨a.symm.trans a',b.symm.trans b',c.symm.trans c'⟩

theorem mem_product {Y Z : Type} {l : List Y} {r : List Z} {x : Y} {y : Z}
    (hx : x ∈ l) (hy : y ∈ r) : (x,y) ∈ cart l r :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

theorem count (k : List I) (nk : k.Nodup) (l : List X) (all : ∀ x, x ∈ l) :
    k.length ≤ recordCount l l l (B.rows k) := by
  classical
  let f := fun i => (B.z i, B.y i,B.x i)
  have inj : Function.Injective f := by
    intro i j e
    have a : B.x i=B.x j := congrArg (fun w => w.2.2) e
    have b : B.y i=B.y j := congrArg (fun w => w.2.1) e
    have c : B.z i=B.z j := congrArg Prod.fst e
    have g := B.valid i
    rw [a,b,c] at g
    exact B.cinj (triple_center g (B.valid j))
  have d : (k.map f).Nodup := Counting.nodupMap nk f (fun _ _ e => inj e)
  rw [← List.length_map (f:=f)]
  apply d.length_le_of_subset
  intro t ht
  obtain ⟨i,h,rfl⟩ := List.mem_map.mp ht
  apply List.mem_filter.mpr
  exact ⟨mem_product (all _) (mem_product (all _) (all _)),decide_eq_true ⟨i,h,rfl,rfl,rfl⟩⟩


/-- No center is counted twice. Every retained row is certified by the
original choice of a physical center, with its selected ordered triple. -/
theorem extract {n : Nat} (hn : 0 < n) (S : RealSlice F)
    (inj : Function.Injective B.pt) (phys : ∀ i, (B.pt i).2 = S.star (B.pt i).1)
    (labels : Labels X n) (l : List X) (all : ∀ x, x ∈ l)
    (u : List I) (nu : u.Nodup) :
    ∃ H : X → X → X → Prop, ∃ J : Realization F H,
      T4.QE.Table J S n ∧ J.p = B.pt ∧ J.q = B.pt ∧ J.r = B.pt ∧
      (∀ x y z, H x y z → ∃ i, J.c x y z = B.ctr i ∧ B.x i=x ∧ B.y i=y ∧ B.z i=z) ∧
      u.length ≤ 8 * recordCount l l l H := by
  obtain ⟨k,nk,size,xy,xz,yz⟩ := B.select u nu
  have sep : ∀ s, Function.Injective (fun i => Strata.coord s (B.pt i)) := by
    intro s
    cases s with
    | false => exact fun _ _ e => S.yInj B.pt inj phys e
    | true => exact fun _ _ e => S.xInj B.pt inj phys e
  refine ⟨B.rows k, B.model k,
     ⟨⟨sep,sep,sep⟩,phys,phys,phys,B.latin xy xz yz,⟨labels⟩,⟨labels⟩,⟨labels⟩,hn⟩,
     rfl,rfl,rfl,?_,Nat.le_trans size (Nat.mul_le_mul_left _ (B.count k nk l all))⟩
  intro x y z h
  exact ⟨h.choose,B.center_eq h,h.choose_spec.2⟩

end Batch

end Erdos104.Extract

open Filter EuclideanGeometry
open scoped EuclideanGeometry
namespace Erdos104.Extract

abbrev target : Prop :=
  (fun n : ℕ => (maxUnitCircleCount n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)^2)

/-- Failure of the precise little-o statement selects one denominator
before all thresholds. Neither finiteness of *all* sets of circles, nor
uniform boundedness of *all* possible counts, is assumed here. -/
theorem dense (bad : ¬target) :
    ∃ D : ℕ, 0 < D ∧ ∀ N : ℕ, ∃ n : ℕ, N < n ∧
      ∃ P : Finset ℝ², P.card = n ∧ n^2 < D * unitCircleCount P := by
  unfold target at bad
  simp only [Asymptotics.isLittleO_iff_nat_mul_le, eventually_atTop,
    Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)] at bad
  push Not at bad
  obtain ⟨D,h⟩ := bad
  have key (N : ℕ) : ∃ n : ℕ, N < n ∧ n^2 < D * maxUnitCircleCount n := by
    obtain ⟨n,hn,e⟩ := h (N+1)
    exact ⟨n,hn,by exact_mod_cast e⟩
  have dp : 0 < D := by
    obtain ⟨n,_,e⟩ := key 0
    exact (Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) e))
  refine ⟨D,dp,?_⟩
  intro N
  obtain ⟨n,hn,e⟩ := key N
  have m : sSup (possibleUnitCircleCounts n) ≠ 0 := by
    intro z
    change n^2 < D * sSup (possibleUnitCircleCounts n) at e
    rw [z,mul_zero] at e
    exact (Nat.not_lt_zero _) e
  have ne : (possibleUnitCircleCounts n).Nonempty := by
    by_contra u
    exact m (by rw [Set.not_nonempty_iff_eq_empty.mp u]; simp)
  have b : BddAbove (possibleUnitCircleCounts n) :=
    Classical.byContradiction fun t => m (Nat.sSup_of_not_bddAbove t)
  obtain ⟨P,cp,hp⟩ := Nat.sSup_mem ne b
  exact ⟨n,hn,P,cp,by rw [hp]; exact e⟩

def circles (P : Finset ℝ²) : Set (Sphere ℝ²) :=
  {s | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set ℝ²) | p ∈ s}.ncard}

theorem finite_active {P : Finset ℝ²} (hp : 0 < unitCircleCount P) :
    (circles P).Finite :=
  Set.finite_of_ncard_ne_zero (ne_of_gt hp)

theorem choose_three {P : Finset ℝ²} (s : circles P) :
    ∃ x y z : P, x.val ∈ s.val ∧ y.val ∈ s.val ∧ z.val ∈ s.val ∧
      x ≠ y ∧ y ≠ z ∧ x ≠ z := by
  obtain ⟨x,y,z,hx,hy,hz,a,b,c⟩ := (Set.two_lt_ncard_iff
    (Set.finite_of_ncard_ne_zero (show {p ∈ (P : Set ℝ²) | p ∈ s.val}.ncard ≠ 0 from
      ne_of_gt (lt_of_lt_of_le (by decide : 0 < 3) s.property.2)))).mp s.property.2
  exact ⟨⟨x,hx.1⟩,⟨y,hy.1⟩,⟨z,hz.1⟩,hx.2,hy.2,hz.2,
    fun e => a (congrArg Subtype.val e), fun e => c (congrArg Subtype.val e),
    fun e => b (congrArg Subtype.val e)⟩

theorem center_inj {P : Finset ℝ²} : Function.Injective (fun s : circles P => s.val.center) := by
  intro s t e
  exact Subtype.ext (Sphere.ext e (s.property.1.trans t.property.1.symm))

end Erdos104.Extract

namespace Erdos104.Extract

open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.Spectral

variable {F : Type} [Lean.Grind.Field F]
  (S : RealSlice F) (φ : ℝ² → Pt F) (inj : Function.Injective φ)
  (real : ∀ x, (φ x).2 = S.star (φ x).1)
  (inc : ∀ (x : ℝ²) (s : Sphere ℝ²), s.radius=1 → (on (φ x) (φ s.center) ↔ x∈s))

/-- The relation labels are the original points in all three roles. A
retained center is physical and its chosen witnesses are the recorded triple. -/
def Actual {P : Finset ℝ²} {H : P → P → P → Prop} (J : Realization F H) :=
  J.p = (fun x => φ x.val) ∧ J.q = (fun y => φ y.val) ∧ J.r = (fun z => φ z.val) ∧
  (∀ x y z, H x y z → ∃ s : circles P, J.c x y z = φ s.val.center ∧
    x.val ∈ s.val ∧ y.val ∈ s.val ∧ z.val ∈ s.val)

include inj real inc

theorem raw {n : ℕ} (hn : 0<n) (P : Finset ℝ²) (cp : P.card=n)
    (hp : 0 < unitCircleCount P) :
    ∃ H : P → P → P → Prop, ∃ J : Realization F H, T4.QE.Table J S n ∧ Actual φ J ∧
      ∃ l : List P, l.Nodup ∧ (∀ x, x∈l) ∧ l.length=n ∧
      unitCircleCount P ≤ 8 * recordCount l l l H := by
  classical
  have pick : ∀ s : circles P, ∃ t : P × P × P, t.1.val ∈ s.val ∧
      t.2.1.val ∈ s.val ∧ t.2.2.val ∈ s.val ∧ t.1≠t.2.1 ∧ t.2.1≠t.2.2 ∧ t.1≠t.2.2 := by
    intro s
    obtain ⟨x,y,z,a⟩ := choose_three s
    exact ⟨(x,y,z),a⟩
  let f := fun s => (pick s).choose
  let p : P → Pt F := fun x => φ x.val
  have pi : Function.Injective p := fun _ _ e => Subtype.ext (inj e)
  let B : Batch F (circles P) P := {
    pt := p
    ctr := fun s => φ s.val.center
    cinj := fun _ _ e => center_inj (inj e)
    x := fun i => (f i).1
    y := fun i => (f i).2.1
    z := fun i => (f i).2.2
    valid := by
      intro s
      obtain ⟨a,b,c,u,v,w⟩ := (pick s).choose_spec
      exact ⟨(inc _ _ s.property.1).mpr a,(inc _ _ s.property.1).mpr b,
        (inc _ _ s.property.1).mpr c,fun e => u (pi e),fun e => v (pi e),fun e => w (pi e)⟩
  }
  have card : Fintype.card P = n := (Fintype.card_coe P).trans cp
  let E := Fintype.equivFinOfCardEq card
  let labels : Labels P n := ⟨E,E.injective⟩
  let l := (Finset.univ : Finset P).toList
  have nl : l.Nodup := Finset.nodup_toList _
  have ml : ∀ x, x ∈ l := by intro x; simp [l]
  have cl : l.length = n := by simp only [l, Finset.length_toList, Finset.card_univ, card]
  let : Fintype (circles P) := (finite_active hp).fintype
  let u := (Finset.univ : Finset (circles P)).toList
  have nu : u.Nodup := Finset.nodup_toList _
  have cu : u.length = unitCircleCount P := by
    change u.length = Nat.card (circles P)
    rw [Nat.card_eq_fintype_card]
    simp [u]
  obtain ⟨H,J,t,a,b,c,d,e⟩ := B.extract hn S pi (fun x => real x.val) labels l ml u nu
  refine ⟨H,J,t,⟨a,b,c,?_⟩,l,nl,ml,cl,cu ▸ e⟩
  intro x y z h
  obtain ⟨i,r,rfl,rfl,rfl⟩ := d x y z h
  obtain ⟨v,w,j,_⟩ := (pick i).choose_spec
  exact ⟨i,r,v,w,j⟩

/-- End-to-end extraction from the negation of the original assertion.
The single positive integer denominator precedes the universal threshold. -/
theorem rawDense (bad : ¬target) :
    ∃ D : ℕ, 0<D ∧ ∀ N : ℕ, ∃ n : ℕ, N<n ∧ ∃ P : Finset ℝ², P.card=n ∧
    ∃ H : P → P → P → Prop, ∃ J : Realization F H, T4.QE.Table J S n ∧ Actual φ J ∧
      ∃ l : List P, l.Nodup ∧ (∀ x, x∈l) ∧ l.length=n ∧
      n^2 < D * recordCount l l l H := by
  obtain ⟨D,dp,h⟩ := dense bad
  refine ⟨D*8,Nat.mul_pos dp (by decide),?_⟩
  intro N
  obtain ⟨n,hn,P,cp,e⟩ := h N
  have hp := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) e)
  obtain ⟨H,J,t,a,l,nd,m,c,b⟩ := raw S φ inj real inc (Nat.zero_lt_of_lt hn) P cp hp
  refine ⟨n,hn,P,cp,H,J,t,a,l,nd,m,c,?_⟩
  rw [Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le e (Nat.mul_le_mul_left _ b)

end Erdos104.Extract

namespace Erdos104.Extract
open UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.Spectral
open UnitCircleNetwork.T4.QE.Concrete

theorem actualDense (bad : ¬((fun n : ℕ => (maxUnitCircleCount n : ℝ))
    =o[atTop] (fun n : ℕ => (n : ℝ)^2))) :
    ∃ D : ℕ, 0<D ∧ ∀ N : ℕ, ∃ n : ℕ, N<n ∧ ∃ P : Finset ℝ², P.card=n ∧
    ∃ H : P → P → P → Prop, ∃ J : Realization ℂ H, T4.QE.Table J slice n ∧ Actual plane J ∧
      ∃ l : List P, l.Nodup ∧ (∀ x, x∈l) ∧ l.length=n ∧
      n^2 < D * recordCount l l l H :=
  rawDense slice plane plane_injective plane_real on_sphere bad

end Erdos104.Extract

open Finset
namespace Erdos104.Sweep

/-- Shift averaging over exactly K consecutive offsets, with no limiting step. -/
def gap (a b : ℕ) := (a-b) + (b-a)
def miss (a b : ℕ) := if a=b then 0 else 1

theorem shiftSum {k : ℕ} (hk : 0 < k) (a : ℕ) :
    ∑ i ∈ range k, (a+i)/k = a := by
  induction a with
  | zero =>
    apply sum_eq_zero
    intro i hi
    rw [zero_add,Nat.div_eq_of_lt (mem_range.mp hi)]
  | succ a ih =>
    have t := (sum_range_succ' (fun i => (a+i)/k) k).symm.trans
      (sum_range_succ (fun i => (a+i)/k) k)
    simp only [add_zero, Nat.add_div_right a hk, ih] at t
    simp_rw [show ∀ i, a.succ + i = a + (i+1) from fun i => by omega]
    omega

theorem shiftBound {k : ℕ} (hk : 0 < k) (a b : ℕ) :
    ∑ i ∈ range k, miss ((a+i)/k) ((b+i)/k) ≤ gap a b := by
  suffices aux : ∀ x y : ℕ, x ≤ y → ∑ i ∈ range k, miss ((x+i)/k) ((y+i)/k) ≤ gap x y by
    rcases le_total a b with h|h
    · exact aux _ _ h
    · rw [show gap a b = gap b a by unfold gap; omega]
      refine le_trans (sum_le_sum ?_) (aux _ _ h)
      intro i _
      unfold miss
      split <;> split <;> omega
  intro x y xy
  have t : (∑ i ∈ range k, miss ((x+i)/k) ((y+i)/k)) + (∑ i ∈ range k, (x+i)/k) ≤
      ∑ i ∈ range k, (y+i)/k := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have a := Nat.div_le_div_right (c:=k) (Nat.add_le_add_right xy i)
    unfold miss
    split <;> omega
  rw [shiftSum hk, shiftSum hk] at t
  unfold gap
  omega

variable {X : Type} [Fintype X] {k m n A D : ℕ}
abbrev Rank (X : Type) := ℕ → X → ℕ

def jumps (m : ℕ) (T : Rank X) (cost : ℕ → ℕ → ℕ) :=
  ∑ t ∈ range (m-1), ∑ x, cost (T t x) (T (t+1) x)

def widths (m : ℕ) (T : Rank X) (p q : ℕ → X) (cost : ℕ → ℕ → ℕ) :=
  ∑ t ∈ range m, cost (T t (p t)) (T t (q t))

def total (m : ℕ) (T : Rank X) (p q r : ℕ → X) (cost : ℕ → ℕ → ℕ) :=
  jumps m T cost + widths m T p q cost + widths m T p r cost

def band (k s : ℕ) (T : Rank X) : Rank X := fun t x => (T t x + s)/k

theorem bestShift (hk : 0 < k) (T : Rank X) (p q r : ℕ → X)
    (bound : total m T p q r gap ≤ A) :
    ∃ s, s < k ∧ k * total m (band k s T) p q r miss ≤ A := by
  have lift : ∀ f g : ℕ → X, ∑ i ∈ range k, widths m (band k i T) f g miss
      ≤ widths m T f g gap := by
    intro f g
    unfold widths
    rw [sum_comm]
    exact sum_le_sum fun _ _ => shiftBound hk _ _
  have j : ∑ i ∈ range k, jumps m (band k i T) miss ≤ jumps m T gap := by
    unfold jumps
    rw [sum_comm]
    apply sum_le_sum
    intro t _
    rw [sum_comm]
    exact sum_le_sum fun _ _ => shiftBound hk _ _
  have h : ∑ i ∈ range k, total m (band k i T) p q r miss ≤ A := by
    unfold total
    rw [sum_add_distrib, sum_add_distrib]
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add j (lift p q)) (lift p r)) bound
  obtain ⟨s,hs,e⟩ := exists_min_image (range k)
    (fun i => total m (band k i T) p q r miss) ⟨0,mem_range.mpr hk⟩
  have b := (sum_le_sum e).trans h
  rw [sum_const,card_range,smul_eq_mul] at b
  exact ⟨s,mem_range.mp hs,b⟩

def arrive (T : Rank X) (j t : ℕ) : Finset X :=
  univ.filter fun x => T t x ≠ j ∧ T (t+1) x = j

def money (T : Rank X) (j t : ℕ) := ∑ i ∈ range t, (arrive T j i).card

theorem money_mono (T : Rank X) (j : ℕ) : Monotone (money T j) :=
  fun _ _ e => sum_le_sum_of_subset (range_mono e)

theorem money_total (T : Rank X) (m b : ℕ) :
    ∑ j ∈ range b, money T j (m-1) ≤ jumps m T miss := by
  unfold money jumps
  rw [sum_comm]
  apply sum_le_sum
  intro t _
  unfold arrive
  simp only [card_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  by_cases h : T t x=T (t+1) x
  · simp [h,miss]
  · have h' : ∀ j, (T t x ≠ j ∧ T (t+1) x = j) ↔ T (t+1) x=j := by
      intro j
      exact ⟨And.right,fun e => ⟨e ▸ h,e⟩⟩
    simp only [h', sum_ite_eq, miss, if_neg h]
    split <;> omega

theorem band_cap (T : Rank X) (inj : ∀ t, t < m → Function.Injective (T t))
    (hk : 0 < k) (s j t : ℕ) (ht : t < m) :
    (univ.filter fun x => band k s T t x = j).card ≤ k := by
  have c : (Ico (j*k) (j*k+k)).card = k := by rw [Nat.card_Ico]; omega
  refine Nat.le_trans (card_le_card_of_injOn (fun x => T t x+s) ?_ ?_) c.le
  · intro x hx
    have e : (T t x+s)/k=j := (mem_filter.mp hx).2
    rw [←e]
    exact mem_Ico.mpr ⟨Nat.div_mul_le_self _ _,Nat.lt_div_mul_add hk⟩
  · intro x _ y _ e
    exact inj t ht (Nat.add_right_cancel e)

open Classical in
noncomputable def seen (T : Rank X) (j a b : ℕ) : Finset X :=
  univ.filter fun x => ∃ t, a ≤ t ∧ t ≤ b ∧ T t x = j

theorem seen_bound (T : Rank X) (j a b : ℕ) (ab : a ≤ b)
    (cap : (univ.filter fun x => T a x=j).card ≤ k) :
    (seen T j a b).card + money T j a ≤ k + money T j b := by
  classical
  induction b, ab using Nat.le_induction with
  | base =>
    have e : seen T j a a ⊆ univ.filter fun x => T a x = j := by
      intro x hx
      obtain ⟨_,t,u,v,r⟩ := mem_filter.mp hx
      have et : t=a := by omega
      exact mem_filter.mpr ⟨mem_univ _,et ▸ r⟩
    exact Nat.add_le_add_right ((card_le_card e).trans cap) _
  | succ b hb ih =>
    have e : seen T j a (b+1) ⊆ seen T j a b ∪ arrive T j b := by
      intro x hx
      obtain ⟨_,t,u,v,r⟩ := mem_filter.mp hx
      apply mem_union.mpr
      by_cases l : t ≤ b
      · exact .inl (mem_filter.mpr ⟨mem_univ _,t,u,l,r⟩)
      have et : t=b+1 := by omega
      by_cases q : T b x=j
      · exact .inl (mem_filter.mpr ⟨mem_univ _,b,hb,le_rfl,q⟩)
      · exact .inr (mem_filter.mpr ⟨mem_univ _,q,et ▸ r⟩)
    have z := (card_le_card e).trans (card_union_le _ _)
    have u : money T j (b+1) = money T j b + (arrive T j b).card := sum_range_succ _ _
    omega

def good (m : ℕ) (T : Rank X) (p q r : ℕ → X) :=
  (range m).filter fun t => T t (p t) = T t (q t) ∧ T t (p t) = T t (r t)

theorem good_loss (m : ℕ) (T : Rank X) (p q r : ℕ → X) :
    m ≤ (good m T p q r).card + total m T p q r miss := by
  suffices h : m ≤ (good m T p q r).card + widths m T p q miss + widths m T p r miss by
    unfold total
    omega
  unfold good widths
  rw [card_filter,← sum_add_distrib,← sum_add_distrib]
  have e : m = ∑ _i ∈ range m, 1 := by simp
  refine e.le.trans (sum_le_sum ?_)
  intro t _
  unfold miss
  split <;> split <;> split <;> omega

abbrev Slot := Sigma (fun _ : ℕ => ℕ)

def slots (T : Rank X) (m b k : ℕ) : Finset Slot :=
  (range b).sigma (fun j => range (money T j (m-1) / k + 1))

def key (T : Rank X) (k : ℕ) (p : ℕ → X) (t : ℕ) : Slot :=
  ⟨T t (p t),money T (T t (p t)) t / k⟩

theorem slots_cost (T : Rank X) (m b k : ℕ) :
    (slots T m b k).card * k ≤ jumps m T miss + b*k := by
  have e : (∑ j ∈ range b, money T j (m-1) / k) * k ≤ jumps m T miss := by
    rw [sum_mul]
    exact le_trans (sum_le_sum fun _ _ => Nat.div_mul_le_self _ _) (money_total T m b)
  unfold slots
  rw [card_sigma]
  simp only [card_range,sum_add_distrib,sum_const,smul_eq_mul,mul_one,add_mul]
  exact Nat.add_le_add_right e _

theorem one_slot (T : Rank X) (hk : 0 < k)
    (cap : ∀ j t, t < m → (univ.filter fun x => T t x=j).card ≤ k)
    (p q r : ℕ → X) (w : Finset ℕ) (nw : w.Nonempty)
    (sub : w ⊆ good m T p q r)
    (c : Slot) (hc : ∀ i ∈ w, key T k p i = c) :
    ∃ U : Finset X, U.card ≤ 2*k ∧
      ∀ t ∈ w, p t∈U ∧ q t∈U ∧ r t∈U := by
  classical
  obtain ⟨j,d⟩ := c
  have ev (i : ℕ) (hi : i∈w) :
      i < m ∧ T i (p i)=j ∧ T i (q i)=j ∧ T i (r i)=j ∧ money T j i / k=d := by
    obtain ⟨a,b,c⟩ := mem_filter.mp (sub hi)
    have e : T i (p i)=j := congrArg Sigma.fst (hc i hi)
    have f : money T (T i (p i)) i / k=d := congrArg (fun t : Slot => t.snd) (hc i hi)
    rw [e] at f
    exact ⟨mem_range.mp a,e,b.symm.trans e,c.symm.trans e,f⟩
  let a := w.min' nw
  let b := w.max' nw
  have ha := ev a (min'_mem _ _)
  have hb := ev b (max'_mem _ _)
  refine ⟨seen T j a b,?_,?_⟩
  · have h := seen_bound T j a b (min'_le _ _ (max'_mem _ _)) (cap j a ha.1)
    have l : d*k ≤ money T j a := (Nat.le_div_iff_mul_le hk).mp ha.2.2.2.2.ge
    have u : money T j b < d*k+k := by
      have x := Nat.lt_div_mul_add (a:=money T j b) hk
      rwa [hb.2.2.2.2] at x
    omega
  · intro t ht
    have mem (x : X) (e : T t x = j) : x ∈ seen T j a b := by
      exact mem_filter.mpr ⟨mem_univ _,t,min'_le _ _ ht,le_max' _ _ ht,e⟩
    obtain ⟨_,u,v,w,_⟩ := ev t ht
    exact ⟨mem _ u,mem _ v,mem _ w⟩

theorem heavy_slot (T : Rank X) (p q r : ℕ → X) (b : ℕ)
    (cap : ∀ t, t < m → T t (p t) < b)
    (ng : 0 < (good m T p q r).card) (k : ℕ) :
    ∃ w : Finset ℕ, w.Nonempty ∧ w ⊆ good m T p q r ∧
      (∃ c : Slot, ∀ i ∈ w, key T k p i=c) ∧
      (good m T p q r).card ≤ (slots T m b k).card * w.card := by
  let g := good m T p q r
  let u := slots T m b k
  let f := key T k p
  have maps : Set.MapsTo f ↑g ↑u := by
    intro t ht
    have lt : t < m := mem_range.mp (mem_filter.mp ht).1
    apply mem_sigma.mpr
    refine ⟨mem_range.mpr (cap t lt),mem_range.mpr ?_⟩
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (money_mono _ _ (show t ≤ m-1 by omega)))
  obtain ⟨i,hi⟩ := card_pos.mp ng
  obtain ⟨c,_,mx⟩ := exists_max_image u (fun j => (g.filter fun a => f a=j).card)
    ⟨f i,maps hi⟩
  let w := g.filter fun a => f a=c
  have sz : g.card ≤ u.card * w.card := by
    rw [card_eq_sum_card_fiberwise maps]
    exact (sum_le_sum mx).trans (by simp [w])
  have pos : 0 < w.card := Nat.pos_of_mul_pos_left (lt_of_lt_of_le ng sz)
  exact ⟨w,card_pos.mp pos,filter_subset _ _,⟨c,fun _ h => (mem_filter.mp h).2⟩,sz⟩

/-- Finite bounded-travel compression. A rank ordering of at most 2n
objects can be swept through m records. If accumulated rank movement
and the widths of the three roles cost at most A n², then at any scale
K between 2AD and n one can retain a positive fraction of K² records
supported on only 2K objects. No global rank perturbation is assumed. -/
theorem compress (T : Rank X) (p q r : ℕ → X)
    (inj : ∀ t, t < m → Function.Injective (T t))
    (cap : ∀ t, t < m → ∀ x, T t x<2*n)
    (cost : total m T p q r gap ≤ A*n^2) (dense : n^2 ≤ D*m)
    (hk : 0 < k) (lo : 2*A*D ≤ k) (hi : k ≤ n) :
    ∃ w : Finset ℕ, w ⊆ range m ∧ k^2 ≤ 2*D*(A+4)*w.card ∧
      ∃ U : Finset X, U.card≤2*k ∧ ∀ t ∈ w, p t∈U ∧ q t∈U ∧ r t∈U := by
  obtain ⟨s,sk,mc⟩ := bestShift hk T p q r cost
  let Y := band k s T
  let g := good m Y p q r
  have mp : 0 < m := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (Nat.pow_pos (hk.trans_le hi)) dense)
  have twog : m ≤ 2*g.card := by
    have e : 2 * total m Y p q r miss ≤ m := by
      apply Nat.le_of_mul_le_mul_left _ hk
      calc
        _ = 2*(k * total m Y p q r miss) := by ac_rfl
        _ ≤ 2*(A*(D*m)) := Nat.mul_le_mul_left 2 (le_trans mc (Nat.mul_le_mul_left A dense))
        _ = 2*A*D*m := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_right _ lo
    have l : m ≤ g.card + total m Y p q r miss := good_loss _ _ _ _ _
    omega
  have pg : 0 < g.card := by omega
  let b := (2*n)/k+2
  have cap' : ∀ t, t < m → Y t (p t) < b := by
    intro t ht
    apply (Nat.div_lt_iff_lt_mul hk).mpr
    have u := Nat.lt_div_mul_add (a:=2*n) hk
    have v := cap _ ht (p t)
    unfold b
    rw [add_mul]
    omega
  obtain ⟨w,nw,sub,⟨c,hc⟩,sz⟩ := heavy_slot Y p q r b cap' pg k
  have bc : b*k ≤ 4*n := by
    unfold b
    rw [add_mul]
    have z := Nat.div_mul_le_self (2*n) k
    omega
  have sc : k^2*(slots Y m b k).card ≤ (A+4)*n^2 := by
    have j : k*jumps m Y miss ≤ A*n^2 := by
      refine le_trans (Nat.mul_le_mul_left _ ?_) mc
      change jumps m Y miss ≤ total m Y p q r miss
      unfold total
      omega
    calc
      _ = k*((slots Y m b k).card*k) := by ring
      _ ≤ k*(jumps m Y miss + b*k) := Nat.mul_le_mul_left _ (slots_cost _ _ _ _)
      _ ≤ A*n^2 + n*(4*n) := by rw [mul_add]; exact Nat.add_le_add j (Nat.mul_le_mul hi bc)
      _ = _ := by ring
  refine ⟨w,fun _ e => (mem_filter.mp (sub e)).1,?_,
    one_slot Y hk (band_cap T inj hk s) p q r w nw sub c hc⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n^2 from Nat.pow_pos (hk.trans_le hi))
  calc
    _ ≤ k^2 * (D * (2 * ((slots Y m b k).card * w.card))) :=
      Nat.mul_le_mul_left _ (dense.trans (Nat.mul_le_mul_left _ (twog.trans (Nat.mul_le_mul_left _ sz))))
    _ = 2*D*w.card*(k^2*(slots Y m b k).card) := by ring
    _ ≤ 2*D*w.card*((A+4)*n^2) := Nat.mul_le_mul_left _ sc
    _ = _ := by ring

end Erdos104.Sweep
namespace Erdos104.Sweep

open Finset

variable {X Y : Type} [Fintype X] [LinearOrder Y] {m : ℕ}

noncomputable def tag (f : X → Y) (x : X) : Y ×ₗ Fin (Fintype.card X) :=
  toLex (f x,Fintype.equivFin X x)

omit [LinearOrder Y] in
theorem tag_inj (f : X → Y) : Function.Injective (tag f) := by
  intro x y e
  have t : (f x,Fintype.equivFin X x) = (f y,Fintype.equivFin X y) :=
    toLex.injective e
  exact (Fintype.equivFin X).injective (congrArg Prod.snd t)

noncomputable def number (f : X → Y) (x : X) :=
  (univ.filter fun y => tag f y < tag f x).card

theorem number_lt (f : X → Y) (x : X) : number f x < Fintype.card X := by
  apply card_lt_univ_of_notMem (x:=x)
  exact fun e => lt_irrefl _ (mem_filter.mp e).2

theorem number_order (f : X → Y) {x y : X} (e : tag f x < tag f y) :
    number f x < number f y := by
  apply card_lt_card
  apply (ssubset_iff_of_subset ?_).mpr
  · exact ⟨x,mem_filter.mpr ⟨mem_univ _,e⟩,fun a => lt_irrefl _ (mem_filter.mp a).2⟩
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hz).2 e⟩

theorem number_inj (f : X → Y) : Function.Injective (number f) := by
  intro x y e
  rcases lt_trichotomy (tag f x) (tag f y) with h|h|h
  · exact False.elim ((number_order f h).ne e)
  · exact tag_inj f h
  · exact False.elim ((number_order f h).ne e.symm)

def delta (a b : Prop) [Decidable a] [Decidable b] := if (a ↔ b) then 0 else 1

theorem count_change (p q : X → Prop) [DecidablePred p] [DecidablePred q] :
    gap (univ.filter p).card (univ.filter q).card ≤ ∑ x, delta (p x) (q x) := by
  have l : (∑ x, if p x then 1 else 0 : ℕ) ≤
      (∑ x, if q x then 1 else 0 : ℕ) + ∑ x, delta (p x) (q x) := by
    rw [←sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    by_cases a : p x <;> by_cases b : q x <;> simp [delta,a,b]
  have r : (∑ x, if q x then 1 else 0 : ℕ) ≤
      (∑ x, if p x then 1 else 0 : ℕ) + ∑ x, delta (p x) (q x) := by
    rw [←sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    by_cases a : p x <;> by_cases b : q x <;> simp [delta,a,b]
  rw [card_filter,card_filter]
  unfold gap
  omega

theorem tied_width {f : X → Y} {x w : X} (e : f x = f w) :
    gap (number f x) (number f w) ≤ (univ.filter fun y => f y=f x).card := by
  refine le_trans (count_change _ _) ?_
  rw [card_filter]
  refine sum_le_sum fun y _ => ?_
  by_cases a : f y=f x
  · rw [if_pos a]
    unfold delta
    split <;> omega
  · have h : (tag f y < tag f x ↔ tag f y < tag f w) := by
      simp [tag,Prod.Lex.toLex_lt_toLex,a,←e]
    rw [delta, if_pos h]
    exact Nat.zero_le _

noncomputable def sequence (f : ℕ → X → Y) : Rank X := fun t => number (f t)

noncomputable def swaps (f : ℕ → X → Y) (m : ℕ) (x y : X) :=
  ∑ t ∈ range (m-1), delta (tag (f t) y < tag (f t) x) (tag (f (t+1)) y < tag (f (t+1)) x)

theorem travel (f : ℕ → X → Y) (geom : ∀ x y, swaps f m x y ≤ 12) :
    jumps m (sequence f) gap ≤ Fintype.card X * (Fintype.card X * 12) := by
  unfold jumps sequence
  rw [sum_comm]
  have k : (∑ _x : X, ∑ _y : X, (12 : ℕ)) = Fintype.card X * (Fintype.card X * 12) := by simp
  rw [←k]
  apply sum_le_sum
  intro x _
  apply le_trans (b:=∑ t ∈ range (m-1), ∑ y : X,
      delta (tag (f t) y < tag (f t) x) (tag (f (t+1)) y < tag (f (t+1)) x))
  · exact sum_le_sum fun _ _ => count_change _ _
  · rw [sum_comm]
    exact sum_le_sum fun y _ => geom x y

theorem tie_sum (f : ℕ → X → Y) (v : ℕ → Y)
    (hits : ∀ x y, x ≠ y →
      ((range m).filter fun t => f t x = v t ∧ f t y = v t).card ≤ 2)
    (pair : ∀ t, t < m → ∃ x y, x ≠ y ∧ f t x=v t ∧ f t y=v t) :
    (∑ t ∈ range m, (univ.filter fun x => f t x=v t).card)
      ≤ Fintype.card X * (Fintype.card X * 2) := by
  classical
  have one (t : ℕ) (ht : t < m) (x : X) :
      (if f t x=v t then 1 else 0 : ℕ) ≤
        ∑ y, if x ≠ y ∧ f t x=v t ∧ f t y=v t then 1 else 0 := by
    split
    next e =>
      obtain ⟨a,b,n,u,w⟩ := pair t ht
      have z : ∃ y, x ≠ y ∧ f t x=v t ∧ f t y=v t := by
        by_cases c : x=a
        · exact ⟨b, c.symm ▸ n,e,w⟩
        · exact ⟨a,c,e,u⟩
      rw [←card_filter]
      obtain ⟨y,h⟩ := z
      exact card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    next => exact Nat.zero_le _
  simp only [card_filter]
  refine le_trans (sum_le_sum fun t h => sum_le_sum fun x _ => one t (mem_range.mp h) x) ?_
  rw [sum_comm]
  have e : (∑ _x : X, ∑ _y : X, (2 : ℕ)) = Fintype.card X * (Fintype.card X * 2) := by simp
  rw [←e]
  apply sum_le_sum
  intro x _
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  by_cases n : x=y
  · simp [n]
  · simp only [n, ne_eq, not_false_eq_true,true_and]
    rw [←card_filter]
    exact hits x y n

theorem ranked (f : ℕ → X → Y) (v : ℕ → Y)
    (hits : ∀ x y, x ≠ y →
      ((range m).filter fun t => f t x = v t ∧ f t y = v t).card ≤ 2)
    (p q r : ℕ → X)
    (valid : ∀ t, t < m → p t ≠ q t ∧ f t (p t)=v t ∧ f t (q t)=v t ∧ f t (r t)=v t)
    (geom : ∀ x y, swaps f m x y ≤ 12) {n : ℕ} (card : Fintype.card X=2*n) :
    total m (sequence f) p q r gap ≤ 64*n^2 := by
  have h := tie_sum f v hits (fun t ht =>
    ⟨p t,q t,(valid t ht).1,(valid t ht).2.1,(valid t ht).2.2.1⟩)
  have width (u : ℕ → X) (act : ∀ t, t < m → f t (u t)=v t) :
      widths m (sequence f) p u gap ≤ Fintype.card X * (Fintype.card X * 2) := by
    refine le_trans (sum_le_sum ?_) h
    intro t ht
    have ex := (valid t (mem_range.mp ht)).2.1
    have ey := act t (mem_range.mp ht)
    rw [←ex]
    exact tied_width (ex.trans ey.symm)
  unfold total
  refine le_trans (Nat.add_le_add
    (Nat.add_le_add (travel f geom) (width q (fun t u => (valid t u).2.2.1)))
    (width r (fun t u => (valid t u).2.2.2))) ?_
  rw [card]
  exact le_of_eq (by ring)

variable {Z : Type} [LinearOrder Z]

/-- A sweep strictly crosses a single abscissa at most twice, even if
the input order contains ties on either side of that abscissa. -/
theorem root_count (z : ℕ → Z) (mono : ∀ a b, a ≤ b → b < m → z a ≤ z b) (c : Z) :
    ((range (m-1)).filter fun i => z i < z (i+1) ∧ z i ≤ c ∧ c ≤ z (i+1)).card ≤ 2 := by
  by_contra! e
  obtain ⟨a,b,d,u,v,w,ab,ad,bd⟩ := two_lt_card_iff.mp e
  let S := (range (m-1)).filter fun i => z i < z (i+1) ∧ z i ≤ c ∧ c ≤ z (i+1)
  have same (i j : ℕ) (hi : i∈S) (hj : j∈S) (lt : i < j) :
      z (i+1) = c ∧ z j=c := by
    obtain ⟨_,_,_,x⟩ := mem_filter.mp hi
    obtain ⟨t,_,y,_⟩ := mem_filter.mp hj
    have l := mono _ _ lt (lt_of_lt_of_le (mem_range.mp t) (Nat.sub_le _ _))
    exact ⟨le_antisymm (l.trans y) x,le_antisymm y (x.trans l)⟩
  have neq (i : ℕ) (hi : i∈S) : z i=c → z (i+1)=c → False := by
    have l := (mem_filter.mp hi).2.1
    exact fun p q => l.ne (p.trans q.symm)
  have no (i j k : ℕ) (hi : i∈S) (hj : j∈S) (hk : k∈S)
      (ij : i < j) (jk : j < k) := neq _ hj (same _ _ hi hj ij).2 (same _ _ hj hk jk).1
  by_cases j : a < b
  · by_cases t : b < d
    · exact no a b d u v w j t
    · by_cases f : a < d
      · exact no a d b u w v f (by omega)
      · exact no d a b w u v (by omega) j
  · by_cases t : a < d
    · exact no b a d v u w (by omega) t
    · by_cases f : b < d
      · exact no b d a v w u f (by omega)
      · exact no d b a w v u (by omega) (by omega)

/-- An order comparison is charged to its finite set of critical abscissas. -/
theorem crossings (z : ℕ → Z) (mono : ∀ a b, a ≤ b → b < m → z a ≤ z b)
    (f : Z → X → Y) (x y : X)
    (B : Finset Z) (num : B.card ≤ 6)
    (change : ∀ a b, a < b → ¬(tag (f a) y < tag (f a) x ↔ tag (f b) y < tag (f b) x) →
      ∃ c ∈ B, a ≤ c ∧ c ≤ b) :
    swaps (fun i => f (z i)) m x y ≤ 12 := by
  classical
  let E := fun c => (range (m-1)).filter fun i =>
    z i < z (i+1) ∧ z i ≤ c ∧ c ≤ z (i+1)
  let P := fun i => ¬(tag (f (z i)) y < tag (f (z i)) x ↔
    tag (f (z (i+1))) y < tag (f (z (i+1))) x)
  have s : ((range (m-1)).filter P) ⊆ B.biUnion E := by
    intro i hi
    obtain ⟨t,e⟩ := mem_filter.mp hi
    have lt : z i < z (i+1) := by
      have a := mem_range.mp t
      refine lt_of_le_of_ne (mono _ _ (Nat.le_succ _) (by omega)) ?_
      intro v
      apply e
      rw [v]
    obtain ⟨c,u,v,w⟩ := change _ _ lt e
    exact mem_biUnion.mpr ⟨c,u,mem_filter.mpr ⟨t,lt,v,w⟩⟩
  have t : (B.biUnion E).card ≤ 12 := by
    have r := (card_biUnion_le (s:=B) (t:=E)).trans
      (sum_le_card_nsmul B (fun c => (E c).card) 2 (fun c _ => root_count z mono c))
    rw [smul_eq_mul] at r
    omega
  refine le_trans ?_ ((card_le_card s).trans t)
  rw [card_filter]
  apply sum_le_sum
  intro i _
  unfold delta
  split <;> omega

end Erdos104.Sweep

namespace Erdos104.Sweep

open Finset

abbrev Point := ℝ × ℝ

def unitAt (p c : Point) := (c.1-p.1)^2 + (c.2-p.2)^2 = 1

def alive (p : Point) (a : ℝ) := p.1-1 ≤ a ∧ a ≤ p.1+1

noncomputable def high (p : Point) (u : Bool) (a : ℝ) :=
  if u then p.2 + Real.sqrt (1-(a-p.1)^2) else p.2 - Real.sqrt (1-(a-p.1)^2)

variable {X : Type} {p : Point} {a b : ℝ}

theorem alive_iff : alive p a ↔ 0 ≤ 1-(a-p.1)^2 := by
  rw [sub_nonneg, sq_le_one_iff_abs_le_one,abs_le]
  unfold alive
  constructor <;> rintro ⟨x,y⟩ <;> constructor <;> linarith

theorem unit_high (u : Bool) (e : alive p a) : unitAt p (a,high p u a) := by
  have t := Real.sq_sqrt (alive_iff.mp e)
  cases u <;> simp only [unitAt,high,Bool.false_eq_true,if_false,if_true] <;> nlinarith

theorem through {c : Point} (e : unitAt p c) :
    alive p c.1 ∧ high p (decide (p.2 ≤ c.2)) c.1 = c.2 := by
  have h : 1-(c.1-p.1)^2 = (c.2-p.2)^2 := by unfold unitAt at e; linarith
  refine ⟨alive_iff.mpr (by rw [h]; exact sq_nonneg _),?_⟩
  rw [high,h,Real.sqrt_sq_eq_abs]
  by_cases u : p.2 ≤ c.2
  · simp [u,abs_of_nonneg (sub_nonneg.mpr u)]
  · simp [u,abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge u))]

theorem antipodes {s t : Bool} (e : alive p a) (h : high p s a = high p t a) (ne : s ≠ t) :
    (a,high p s a) = (p.1-1,p.2) ∨ (a,high p s a) = (p.1+1,p.2) := by
  have z : Real.sqrt (1-(a-p.1)^2) = 0 := by
    cases s <;> cases t <;> simp [high] at h ne <;> linarith
  have q := (Real.sqrt_eq_zero (alive_iff.mp e)).mp z
  have pr : (a-(p.1-1))*(a-(p.1+1)) = 0 := by nlinarith
  have y : high p s a=p.2 := by simp [high,z]
  rcases mul_eq_zero.mp pr with e|e
  · exact .inl (Prod.ext (sub_eq_zero.mp e) y)
  · exact .inr (Prod.ext (sub_eq_zero.mp e) y)

def Pairs (P : X → Point) := ∀ i j, i ≠ j →
    ∃ U : Finset Point, U.card ≤ 2 ∧ ∀ c, unitAt (P i) c → unitAt (P j) c → c ∈ U

abbrev Arc (X : Type) := X × Bool
variable (P : X → Point)

open Classical in
noncomputable def level (a : ℝ) (u : Arc X) : WithBot ℝ :=
  if alive (P u.1) a then ↑(high (P u.1) u.2 a) else ⊥

theorem level_eq {u : Arc X} {c : Point} :
    level P c.1 u = ↑c.2 ↔ alive (P u.1) c.1 ∧ high (P u.1) u.2 c.1=c.2 := by
  by_cases e : alive (P u.1) c.1 <;> simp [level,e]

noncomputable def pick (c : Point) (i : X) : Arc X := (i,decide ((P i).2 ≤ c.2))

theorem picked {i : X} {c : Point} (e : unitAt (P i) c) :
    level P c.1 (pick P c i) = ↑c.2 := (level_eq P).mpr (through e)

theorem joint (pair : Pairs P) (u v : Arc X) (ne : u ≠ v) :
    ∃ U : Finset Point, U.card ≤ 2 ∧
      ∀ c : Point, level P c.1 u=↑c.2 → level P c.1 v=↑c.2 → c∈U := by
  classical
  by_cases l : u.1 = v.1
  · refine ⟨{((P u.1).1-1,(P u.1).2),((P u.1).1+1,(P u.1).2)},card_le_two,?_⟩
    rintro ⟨x,y⟩ a b
    obtain ⟨h,e⟩ := (level_eq P).mp a
    obtain ⟨_,f⟩ := (level_eq P).mp b
    rw [←l] at f
    have d := antipodes h (e.trans f.symm) (fun t => ne (Prod.ext l t))
    change high (P u.1) u.2 x = y at e
    change (x,high (P u.1) u.2 x)=_ ∨ (x,high (P u.1) u.2 x)=_ at d
    rw [e] at d
    simpa only [mem_insert,mem_singleton] using d
  obtain ⟨U,k,g⟩ := pair _ _ l
  refine ⟨U,k,?_⟩
  rintro ⟨x,y⟩ a b
  apply g
  · obtain ⟨h,e⟩ := (level_eq P).mp a
    exact (show unitAt (P u.1) (x,y) by
      change high (P u.1) u.2 x = y at e
      rw [←e]; exact unit_high _ h)
  · obtain ⟨h,e⟩ := (level_eq P).mp b
    exact (show unitAt (P v.1) (x,y) by
      change high (P v.1) v.2 x = y at e
      rw [←e]; exact unit_high _ h)

theorem fixed_alive (ab : a ≤ b) (l : ¬(a ≤ p.1-1 ∧ p.1-1 ≤ b))
    (r : ¬(a ≤ p.1+1 ∧ p.1+1 ≤ b)) : alive p a ↔ alive p b := by
  unfold alive
  constructor
  · rintro ⟨x,y⟩
    exact ⟨le_trans x ab,le_of_not_gt (fun e => r ⟨y,e.le⟩)⟩
  · rintro ⟨x,y⟩
    exact ⟨le_of_not_gt (fun e => l ⟨e.le,x⟩),le_trans ab y⟩

theorem fixed_order (f g : ℝ → ℝ) (cf : Continuous f) (cg : Continuous g)
    (ab : a ≤ b) (ne : ∀ t ∈ Set.Icc a b, f t ≠ g t) :
    f a < g a ↔ f b < g b := by
  have ct := (cf.sub cg).continuousOn (s:=Set.Icc a b)
  constructor
  · intro lt
    by_contra! ge
    have h : (0:ℝ) ∈ Set.Icc ((f-g) a) ((f-g) b) :=
      ⟨sub_nonpos.mpr lt.le,sub_nonneg.mpr ge⟩
    obtain ⟨t,e,y⟩ := intermediate_value_Icc ab ct h
    exact ne t e (sub_eq_zero.mp y)
  · intro lt
    by_contra! ge
    have h : (0:ℝ) ∈ Set.Icc ((f-g) b) ((f-g) a) :=
      ⟨sub_nonpos.mpr lt.le,sub_nonneg.mpr ge⟩
    obtain ⟨t,e,y⟩ := intermediate_value_Icc' ab ct h
    exact ne t e (sub_eq_zero.mp y)

theorem continuous_high (p : Point) (b : Bool) : Continuous (high p b) := by
  unfold high
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop

variable [Fintype X] {m : ℕ}

theorem quiet (u v : Arc X) (ab : a ≤ b)
    (hu : alive (P u.1) a ↔ alive (P u.1) b)
    (hv : alive (P v.1) a ↔ alive (P v.1) b)
    (free : ∀ t ∈ Set.Icc a b, ∀ y : ℝ, level P t u=↑y → level P t v=↑y → False) :
    (tag (level P a) u < tag (level P a) v ↔ tag (level P b) u < tag (level P b) v) := by
  by_cases eu : alive (P u.1) a
  · by_cases ev : alive (P v.1) a
    · have ne : ∀ t ∈ Set.Icc a b, high (P u.1) u.2 t ≠ high (P v.1) v.2 t := by
        intro t h e
        have x : alive (P u.1) t := ⟨eu.1.trans h.1,h.2.trans (hu.mp eu).2⟩
        have y : alive (P v.1) t := ⟨ev.1.trans h.1,h.2.trans (hv.mp ev).2⟩
        exact free t h (high (P u.1) u.2 t) (by simp [level,x]) (by simp [level,y,e])
      have f := fixed_order _ _ (continuous_high _ _) (continuous_high _ _) ab ne
      simpa [tag, Prod.Lex.toLex_lt_toLex,level,eu,ev,hu.mp eu,hv.mp ev,
        ne a ⟨le_rfl,ab⟩,ne b ⟨ab,le_rfl⟩] using f
    · simp [tag,Prod.Lex.toLex_lt_toLex,level,eu,ev,hu.mp eu,mt hv.mpr ev]
  · by_cases ev : alive (P v.1) a
    · simp [tag,Prod.Lex.toLex_lt_toLex,level,eu,ev,mt hu.mpr eu,hv.mp ev]
    · simp [tag,Prod.Lex.toLex_lt_toLex,level,eu,ev,mt hu.mpr eu,mt hv.mpr ev]

theorem real_swaps (pair : Pairs P) (z : ℕ → ℝ) (mono : ∀ a b, a ≤ b → b < m → z a ≤ z b)
    (x y : Arc X) : swaps (fun t => level P (z t)) m x y ≤ 12 := by
  classical
  by_cases same : x=y
  · simp [swaps,delta,same]
  obtain ⟨U,cnt,j⟩ := joint P pair y x (Ne.symm same)
  let ends := fun u : Arc X => ({(P u.1).1-1,(P u.1).1+1} : Finset ℝ)
  let B := (ends y ∪ ends x) ∪ U.image Prod.fst
  have lim : B.card ≤ 6 := by
    have h := (card_union_le (ends y) (ends x)).trans (Nat.add_le_add card_le_two card_le_two)
    have k := (card_union_le _ (U.image Prod.fst)).trans
      (Nat.add_le_add h (card_image_le.trans cnt))
    exact k
  apply crossings z mono (level P) x y B lim
  intro a b lt e
  by_contra h
  have active (u : Arc X) (sr : ends u ⊆ B) : alive (P u.1) a ↔ alive (P u.1) b := by
    exact fixed_alive lt.le (fun t => h ⟨_,sr (by simp [ends]),t⟩)
      (fun t => h ⟨_,sr (by simp [ends]),t⟩)
  apply e
  apply quiet P y x lt.le
    (active y (fun _ t => mem_union_left _ (mem_union_left _ t)))
    (active x (fun _ t => mem_union_left _ (mem_union_right _ t)))
  intro t ab v u w
  exact h ⟨t,mem_union_right _ (mem_image.mpr ⟨(t,v),j (t,v) u w,rfl⟩),ab⟩

/-- Sorted real centers, allowing equal projected abscissas, tangencies,
and all additional incidences not used by the three chosen roles. -/
theorem sorted_real (pair : Pairs P) (c : ℕ → Point)
    (mono : ∀ a b, a ≤ b → b < m → (c a).1 ≤ (c b).1)
    (inj : Set.InjOn c ↑(range m))
    (p q r : ℕ → X)
    (valid : ∀ t, t < m → p t ≠ q t ∧ unitAt (P (p t)) (c t) ∧
      unitAt (P (q t)) (c t) ∧ unitAt (P (r t)) (c t))
    {n k D : ℕ} (card : Fintype.card X=n) (dense : n^2 ≤ D*m)
    (hk : 0 < k) (lo : 128*D ≤ k) (hi : k ≤ n) :
    ∃ w : Finset ℕ, w ⊆ range m ∧ k^2 ≤ 136*D*w.card ∧
      ∃ U : Finset X, U.card≤2*k ∧ ∀ t ∈ w, p t∈U ∧ q t∈U ∧ r t∈U := by
  classical
  let f := fun t => level P (c t).1
  let h := fun t => (↑(c t).2 : WithBot ℝ)
  let u := fun t => pick P (c t) (p t)
  let v := fun t => pick P (c t) (q t)
  let w := fun t => pick P (c t) (r t)
  have ev : ∀ t, t < m → u t ≠ v t ∧ f t (u t)=h t ∧ f t (v t)=h t ∧ f t (w t)=h t := by
    intro t a
    obtain ⟨n,e,g,d⟩ := valid t a
    exact ⟨fun l => n (congrArg Prod.fst l),picked P e,picked P g,picked P d⟩
  have ca : Fintype.card (Arc X) = 2*n := by
    rw [Fintype.card_prod,card,Fintype.card_bool,Nat.mul_comm]
  have cost : total m (sequence f) u v w gap ≤ 64*n^2 := by
    apply ranked f h _ u v w ev (real_swaps P pair (fun t => (c t).1) mono) ca
    intro a b ne
    obtain ⟨U,cc,l⟩ := joint P pair a b ne
    refine le_trans (card_le_card_of_injOn c ?_ (inj.mono (filter_subset _ _))) cc
    intro t z
    exact l (c t) (mem_filter.mp z).2.1 (mem_filter.mp z).2.2
  obtain ⟨W,s,g,U,uc,L⟩ := compress (sequence f) u v w
    (fun t _ => number_inj _) (fun t _ x => (number_lt _ x).trans_eq ca)
    cost dense hk lo hi
  refine ⟨W,s,?_,U.image Prod.fst,card_image_le.trans uc,?_⟩
  · convert g using 1
    ring
  intro t ht
  obtain ⟨x,y,z⟩ := L t ht
  exact ⟨mem_image.mpr ⟨_,x,rfl⟩,mem_image.mpr ⟨_,y,rfl⟩,mem_image.mpr ⟨_,z,rfl⟩⟩

variable {I : Type} [Fintype I]

theorem times (s : Finset I) (c : I → Point) (ns : s.Nonempty) :
    ∃ e : ℕ → I, (∀ i, i < s.card → e i∈s) ∧ Set.InjOn e ↑(range s.card) ∧
      ∀ i j, i ≤ j → j < s.card → (c (e i)).1 ≤ (c (e j)).1 := by
  classical
  have h : Function.Injective (tag (fun i => (c i).1)) := tag_inj _
  let _ : LinearOrder I := LinearOrder.lift' _ h
  let a := s.orderEmbOfFin rfl
  obtain ⟨i₀,_⟩ := ns
  let e := fun i : ℕ => if u : i < s.card then a ⟨i,u⟩ else i₀
  have eq (i : ℕ) (u : i < s.card) : e i = a ⟨i,u⟩ := dif_pos u
  refine ⟨e,?_,?_,?_⟩
  · intro i u
    rw [eq _ u]
    exact orderEmbOfFin_mem _ _ _
  · intro i hi j hj g
    rw [eq _ (mem_range.mp hi),eq _ (mem_range.mp hj)] at g
    exact congrArg Fin.val (a.injective g)
  · intro i j le hj
    have hi := lt_of_le_of_lt le hj
    rw [eq _ hi,eq _ hj]
    have z := a.monotone (show (⟨i,hi⟩ : Fin s.card) ≤ ⟨j,hj⟩ from le)
    change tag (fun i => (c i).1) _ ≤ tag (fun i => (c i).1) _ at z
    rcases Prod.Lex.toLex_le_toLex.mp z with l|l
    · exact le_of_lt l
    · exact le_of_eq l.1

theorem real_cell (pair : Pairs P) (s : Finset I) (c : I → Point)
    (inj : Set.InjOn c ↑s)
    (p q r : I → X)
    (valid : ∀ t ∈ s, p t ≠ q t ∧ unitAt (P (p t)) (c t) ∧
      unitAt (P (q t)) (c t) ∧ unitAt (P (r t)) (c t))
    {n k D : ℕ} (card : Fintype.card X=n) (dense : n^2 ≤ D*s.card)
    (hk : 0 < k) (lo : 128*D ≤ k) (hi : k ≤ n) :
    ∃ w : Finset I, w ⊆ s ∧ k^2 ≤ 136*D*w.card ∧
      ∃ U : Finset X, U.card≤2*k ∧ ∀ t ∈ w, p t∈U ∧ q t∈U ∧ r t∈U := by
  classical
  have ns : 0 < s.card := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (Nat.pow_pos (hk.trans_le hi)) dense)
  obtain ⟨e,mem,ie,mono⟩ := times s c (card_pos.mp ns)
  have j : Set.InjOn (c ∘ e) ↑(range s.card) := by
    intro x hx y hy h
    exact ie hx hy (inj (mem _ (mem_range.mp hx)) (mem _ (mem_range.mp hy)) h)
  obtain ⟨w,sub,b,U,uc,l⟩ := sorted_real P pair (c ∘ e) mono j (p ∘ e) (q ∘ e) (r ∘ e)
    (fun t g => valid _ (mem t g)) card dense hk lo hi
  refine ⟨w.image e,?_,?_,U,uc,?_⟩
  · intro i h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    exact mem _ (mem_range.mp (sub hu))
  · rw [card_image_of_injOn (ie.mono sub)]
    exact b
  · intro i h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    exact l u hu

end Erdos104.Sweep
namespace Erdos104.Sweep

open Finset

variable {X : Type} [Fintype X]

def labelled (c : X → Fin 3) (t : X × X × X) :=
  c t.1 = 0 ∧ c t.2.1 = 1 ∧ c t.2.2 = 2

/-- Keeping ordered roles physically disjoint. The label type is not
changed. The selected subtable has all the original ordered triples. -/
theorem roles (w : Finset (X × X × X)) (distinct : ∀ t ∈ w,
    t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2) :
    ∃ c : X → Fin 3, ∃ v : Finset (X × X × X), v ⊆ w ∧
      w.card ≤ 27*v.card ∧ ∀ t ∈ v, labelled c t := by
  classical
  let F := (univ : Finset (X → Fin 3))
  have fix (t : X × X × X) (ht : t ∈ w) :
      F.card ≤ 27*(F.filter fun c => labelled c t).card := by
    obtain ⟨a,b,d⟩ := distinct t ht
    let g := fun (c : X → Fin 3) (u : X) => if u=t.1 then (0:Fin 3)
      else if u=t.2.1 then 1 else if u=t.2.2 then 2 else c u
    let code := fun c : X → Fin 3 => ((c t.1,c t.2.1,c t.2.2),g c)
    let B := (univ : Finset (Fin 3 × Fin 3 × Fin 3))
    have sz : (B ×ˢ (F.filter fun c => labelled c t)).card =
        27*(F.filter fun c => labelled c t).card := by
      rw [card_product,show B.card=27 by simp [B]]
    rw [←sz]
    apply card_le_card_of_injOn code
    · intro c _
      exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr
        ⟨mem_univ _,by simp [labelled,code,g,Ne.symm a,Ne.symm b,Ne.symm d]⟩⟩
    · intro c _ d _ e
      have h : g c = g d := congrArg Prod.snd e
      have q : (c t.1,c t.2.1,c t.2.2)=(d t.1,d t.2.1,d t.2.2) := congrArg Prod.fst e
      funext u
      by_cases l : u=t.1
      · rw [l]; exact congrArg Prod.fst q
      by_cases r : u=t.2.1
      · rw [r]; exact congrArg (fun z => z.2.1) q
      by_cases j : u=t.2.2
      · rw [j]; exact congrArg (fun z => z.2.2) q
      simpa [g,l,r,j] using congrFun h u
  have nf : F.Nonempty := ⟨fun _ => 0,mem_univ _⟩
  let v := fun c => w.filter (labelled c)
  obtain ⟨c,_,maximal⟩ := exists_max_image F (fun c => (v c).card) nf
  refine ⟨c,v c,filter_subset _ _,?_,fun _ h => (mem_filter.mp h).2⟩
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr nf)
  calc
    _ = ∑ _t ∈ w, F.card := by simp
    _ ≤ ∑ t ∈ w, 27*(F.filter fun c => labelled c t).card := sum_le_sum fix
    _ = 27*(∑ i ∈ F, (v i).card) := by
      rw [←mul_sum]
      simp only [v,card_filter]
      rw [sum_comm]
    _ ≤ 27*(∑ _i ∈ F, (v c).card) := Nat.mul_le_mul_left _ (sum_le_sum maximal)
    _ = _ := by simp; ring

end Erdos104.Sweep

namespace Erdos104.Sweep

open Finset UnitCircleNetwork UnitCircleNetwork.Chords UnitCircleNetwork.Spectral
open UnitCircleNetwork.T4.QE.Concrete

noncomputable def embed (p : Point) : Pt ℂ :=
  let z : ℂ := ⟨p.1,p.2⟩
  (z,starRingEnd ℂ z)

noncomputable def realPos (p : ℝ²) : Point := ((plane p).1.re,(plane p).1.im)

theorem embedded (p : ℝ²) : embed (realPos p) = plane p := rfl

theorem unembed : Function.Injective embed := by
  intro x y h
  have e : (⟨x.1,x.2⟩:ℂ)=⟨y.1,y.2⟩ := congrArg Prod.fst h
  exact Prod.ext (congrArg Complex.re e) (congrArg Complex.im e)

theorem is_unit (p c : Point) : on (embed p) (embed c) ↔ unitAt p c := by
  let x := (⟨p.1,p.2⟩ : ℂ)
  let y := (⟨c.1,c.2⟩ : ℂ)
  change (x-y)*(starRingEnd ℂ x-starRingEnd ℂ y)=1 ↔ _
  rw [← map_sub (starRingEnd ℂ),Complex.mul_conj,←Complex.ofReal_one,
    Complex.ofReal_inj,Complex.normSq_apply]
  change (p.1-c.1)*(p.1-c.1)+(p.2-c.2)*(p.2-c.2)=1 ↔ _
  unfold unitAt
  rw [← _root_.sq, ← _root_.sq, sub_sq_comm p.1 c.1,sub_sq_comm p.2 c.2]

theorem realPairs {P : Finset ℝ²} : Pairs (fun i : P => realPos i.val) := by
  classical
  intro i j n
  let x := plane i.val
  let y := plane j.val
  let L : Set Point := {c | centers x y (embed c)}
  obtain ⟨E,I⟩ := centerCount x y
  let g := fun c : L => E ⟨embed c.val,c.property⟩
  have inj : Function.Injective g := by
    intro c d h
    exact Subtype.ext (unembed (congrArg Subtype.val (I h)))
  let _ : Fintype L := Fintype.ofInjective g inj
  refine ⟨L.toFinset,?_,?_⟩
  · simpa using Fintype.card_le_of_injective g inj
  · intro c e f
    apply Set.mem_toFinset.mpr
    exact ⟨fun h => n (Subtype.ext (plane_injective h)),(is_unit _ _).mpr e,(is_unit _ _).mpr f⟩

variable {X : Type} [Fintype X]
open Classical in
noncomputable def records (H : X → X → X → Prop) : Finset (X × X × X) :=
  univ.filter fun t => H t.1 t.2.1 t.2.2

theorem records_eq (H : X → X → X → Prop) (l : List X) (nd : l.Nodup) (all : ∀ i, i∈l) :
    (records H).card = recordCount l l l H := by
  classical
  let rev := fun t : X × X × X => (t.2.2,t.2.1,t.1)
  let g := (cart l (cart l l)).filter fun t => decide (H t.2.2 t.2.1 t.1)
  have n : g.Nodup := (cart_nd nd (cart_nd nd nd)).filter _
  have j : Function.Injective rev :=
    fun a b h => (show a=b from congrArg rev h)
  have eq : (g.map rev).toFinset = records H := by
    ext t
    rw [List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨w,u,rfl⟩
      exact mem_filter.mpr ⟨mem_univ _,of_decide_eq_true (List.mem_filter.mp u).2⟩
    · intro u
      refine ⟨rev t,List.mem_filter.mpr ⟨?_,decide_eq_true (mem_filter.mp u).2⟩,rfl⟩
      exact Erdos104.Extract.Batch.mem_product (all _) (Erdos104.Extract.Batch.mem_product (all _) (all _))
  rw [←eq,List.toFinset_card_of_nodup (n.map j),List.length_map]
  rfl

variable {P : Finset ℝ²} {H : P → P → P → Prop} {n k D : ℕ}

/-- Extraction can be applied after *arbitrary* deletions: s is only
required to consist of surviving rows of the genuine realization. -/
theorem actual_cell (J : Realization ℂ H) (a : Erdos104.Extract.Actual plane J)
    (s : Finset (P × P × P)) (sub : ∀ t ∈ s, H t.1 t.2.1 t.2.2)
    (card : P.card=n) (dense : n^2 ≤ D*s.card)
    (hk : 0 < k) (lo : 128*D ≤ k) (hi : k ≤ n) :
    ∃ U : Finset P, U.card ≤ 2*k ∧ ∃ w : Finset (P × P × P), w ⊆ s ∧
      k^2 ≤ 136*D*w.card ∧ ∀ t ∈ w, t.1∈U ∧ t.2.1∈U ∧ t.2.2∈U := by
  classical
  let c := fun t : P × P × P => J.c t.1 t.2.1 t.2.2
  let pos := fun t => ((c t).1.re,(c t).1.im)
  have e (t) (h : t∈s) : embed (pos t) = c t := by
    obtain ⟨z,b,_⟩ := a.2.2.2 _ _ _ (sub t h)
    unfold pos c
    rw [b]
    exact embedded _
  have inj : Set.InjOn pos ↑s := by
    intro i u j v f
    have cc := (e i u).symm.trans ((congrArg embed f).trans (e j v))
    obtain ⟨x,y,z⟩ := J.distinct _ _ _ _ _ _ (sub _ u) (sub _ v) cc
    exact Prod.ext x (Prod.ext y z)
  have valid : ∀ t ∈ s, t.1 ≠ t.2.1 ∧ unitAt (realPos t.1.val) (pos t) ∧
      unitAt (realPos t.2.1.val) (pos t) ∧ unitAt (realPos t.2.2.val) (pos t) := by
    intro t ht
    have g := J.tri _ _ _ (sub _ ht)
    rw [a.1,a.2.1,a.2.2.1] at g
    rw [←is_unit,←is_unit,←is_unit,e _ ht]
    exact ⟨fun f => g.2.2.2.1 (congrArg (fun x : P => plane x.val) f),g.1,g.2.1,g.2.2.1⟩
  obtain ⟨w,u,z,U,h,L⟩ := real_cell _ (realPairs (P:=P)) s pos inj
    Prod.fst (fun t => t.2.1) (fun t => t.2.2) valid ((Fintype.card_coe P).trans card)
    dense hk lo hi
  exact ⟨U,h,w,u,z,L⟩

theorem disjoint_cell (J : Realization ℂ H) (a : Erdos104.Extract.Actual plane J)
    (s : Finset (P × P × P)) (sub : ∀ t ∈ s, H t.1 t.2.1 t.2.2)
    (card : P.card=n) (dense : n^2 ≤ D*s.card)
    (hk : 0 < k) (lo : 128*D ≤ k) (hi : k ≤ n) :
    ∃ U : Finset P, U.card ≤ 2*k ∧ ∃ w : Finset (P × P × P), w ⊆ s ∧
      k^2 ≤ 3672*D*w.card ∧ ∃ c : P → Fin 3,
      ∀ t ∈ w, labelled c t ∧ H t.1 t.2.1 t.2.2 ∧ t.1∈U ∧ t.2.1∈U ∧ t.2.2∈U := by
  obtain ⟨U,h,w,u,z,L⟩ := actual_cell J a s sub card dense hk lo hi
  have d : ∀ t ∈ w, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 := by
    intro t ht
    have g := J.tri _ _ _ (sub _ (u ht))
    rw [a.1,a.2.1,a.2.2.1] at g
    exact ⟨fun e => g.2.2.2.1 (congrArg (fun x : P => plane x.val) e),
      fun e => g.2.2.2.2.1 (congrArg (fun x : P => plane x.val) e),
      fun e => g.2.2.2.2.2 (congrArg (fun x : P => plane x.val) e)⟩
  obtain ⟨c,v,b,m,i⟩ := roles w d
  refine ⟨U,h,v,fun _ e => u (b e),?_,c,fun t e => ⟨i _ e,sub _ (u (b e)),L _ (b e)⟩⟩
  exact z.trans ((Nat.mul_le_mul_left (136*D) m).trans (le_of_eq (by ring)))

end Erdos104.Sweep

#print axioms Erdos104.Sweep.real_cell
#print axioms Erdos104.Sweep.actual_cell
#print axioms Erdos104.Sweep.records_eq
#print axioms Erdos104.Sweep.disjoint_cell
