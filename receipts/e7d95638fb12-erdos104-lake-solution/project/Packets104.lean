import Fixed104
/-!
# Finite plane packets and exchange
Only powers of an actual finite coordinate list are counted; all
base changes concern algebraic closures in the same ambient field.
-/
namespace UnitCircleNetwork.Chords.Jets.Marked
open Lean.Grind
variable {F : Type} [Field F] {A B C : Base F}
  {x y z : F} {l r t m u : List F} {p q w c : Pt F}

abbrev span (A : Base F) (l : List F) := closure (hull A l)
abbrev inside (B : Base F) (l : List F) := ∀ z, z ∈ l → B.mem z

theorem span.base : InBase A (span A l) := incTrans hull.left closure.incl
theorem span.arg : inside (span A l) l := fun _ e => closure.incl (hull.right e)
theorem span.inc (a : InBase A (closure B)) (h : inside (closure B) l) :
    InBase (span A l) (closure B) :=
  closure.join (hull.inc a relativeInv h)
theorem span.trans (h : inside (span A r) l) :
    InBase (span A l) (span A r) :=
  span.inc span.base h
theorem span.sub (h : l ⊆ r) : InBase (span A l) (span A r) :=
  span.trans (fun _ e => span.arg _ (h e))

/-- The list reads from the newest to the oldest independent slot. -/
def Fresh (A : Base F) : List F → Prop
  | [] => True
  | x::l => ¬(span A l).mem x ∧ Fresh A l

def Full (A : Base F) (l : List F) :=
  ∀ m, inside (span A m) l → l.length ≤ m.length

theorem Fresh.head (g : Fresh A (x::l)) : ¬(span A l).mem x := g.1
theorem Fresh.tail (g : Fresh A (x::l)) : Fresh A l := g.2
theorem Fresh.first (g : Fresh A (x::l)) : ¬Dep A 0 x :=
  fun h => g.head (closure.mono hull.left h)

theorem Fresh.advance (g : Fresh A (x::l)) : Fresh (hull A [x]) l := by
  induction l with
  | nil => trivial
  | cons y l ih =>
    have a := g.head
    have u : Fresh A (x::l) := ⟨fun e => a (closure.mono hull.tail e),g.tail.tail⟩
    refine ⟨?_,ih u⟩
    intro e
    have m : Dep (hull A l) x y := single_iff.mp (closure.mono join.swap e)
    exact a ((m.exchange g.tail.head).over hull.tail hull.head)

/-- If x is new over A but spanned by m, replace one old slot by x. -/
theorem exchange (free : ¬Dep A 0 x) (h : (span A m).mem x) :
    ∃ r, m.length=r.length+1 ∧ inside (span (hull A [x]) r) m := by
  induction m with
  | nil =>
    have u : InBase (hull A []) (closure A) :=
      hull.inc closure.incl relativeInv (by intro z m; contradiction)
    exact (free (closure.join u h)).elim
  | cons y l ih =>
    by_cases e : (span A l).mem x
    · obtain ⟨r,n,v⟩ := ih e
      refine ⟨y::r,by simp [n],?_⟩
      intro z w
      rcases List.mem_cons.mp w with rfl|w
      · exact closure.incl hull.head
      · exact closure.mono hull.tail (v _ w)
    · have a : Dep (hull A l) y x := in_one h
      refine ⟨l,rfl,?_⟩
      intro z w
      rcases List.mem_cons.mp w with rfl|w
      · exact closure.mono join.swap (single_iff.mpr (a.exchange e))
      · exact span.arg _ w

theorem Fresh.full (g : Fresh A l) : Full A l := by
  induction l generalizing A with
  | nil => exact fun _ _ => Nat.zero_le _
  | cons x l ih =>
    intro m s
    obtain ⟨r,n,t⟩ := exchange g.first (s _ List.mem_cons_self)
    have u : InBase (span A m) (span (hull A [x]) r) :=
      span.inc (incTrans hull.left span.base) t
    have v := ih g.advance r (fun _ h => u (s _ (List.mem_cons_of_mem _ h)))
    rw [n,List.length_cons]
    exact Nat.succ_le_succ v

theorem Full.fresh (g : Full A l) : Fresh A l := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    constructor
    · intro z
      have v := g l (fun _ h => (List.mem_cons.mp h).elim
        (fun e => e.symm ▸ z) (span.arg _))
      simp at v; omega
    · apply ih
      intro m s
      have v := g (x::m) (by
        intro y h
        rcases List.mem_cons.mp h with rfl|h
        · exact closure.incl hull.head
        · exact closure.mono hull.tail (s _ h))
      exact Nat.le_of_succ_le_succ v

theorem Full.replace (g : Full A l) (e : inside (span A r) l)
    (n : r.length ≤ l.length) : Full A r := by
  intro u h
  exact Nat.le_trans n (g u (fun _ w => span.trans h (e _ w)))

theorem Full.sublist (g : Full A (l++r)) : Full A l := by
  intro m s
  have v := g (m++r) (by
    intro z h
    rcases List.mem_append.mp h with a|b
    · exact span.sub (fun {_} u => List.mem_append.mpr (.inl u)) (s z a)
    · exact span.arg z (List.mem_append.mpr (.inr b)))
  simp at v
  omega

theorem Full.permute (g : Full A l) (q : l ⊆ r) (e : r.length=l.length) :
    Full A r := by
  intro u h
  rw [e]
  exact g _ (fun _ v => h _ (q v))

theorem fullFree (g : Full A (l++r++t)) : FreeList (join A r t) l := by
  classical
  intro x h
  let m := l.erase x ++ r ++ t
  let W := generated (fun z => (join A r t).mem z ∨ z ∈ l ∧ z≠x)
  have i : InBase (hull A r) (hull A m) :=
    hull.inc hull.left generated.inv (fun z f => hull.right (by simp [m,f]))
  have j : InBase (join A r t) (hull A m) :=
    hull.inc i generated.inv (fun z f => hull.right (by simp [m,f]))
  have k : InBase W (hull A m) := by
    intro z u
    apply u _ generated.inv
    rintro y (f|⟨v,b⟩)
    · exact j f
    · exact hull.right (by simp [m,(List.mem_erase_of_ne b).mpr v])
  intro bad
  have n := g m (by
    intro z e
    rcases List.mem_append.mp e with v|v
    · rcases List.mem_append.mp v with f|f
      · by_cases eq : z=x
        · subst z; exact closure.mono k bad
        · exact span.arg z (by simp [m,(List.mem_erase_of_ne eq).mpr f])
      · exact span.arg z (by simp [m,f])
    · exact span.arg z (by simp [m,v]))
  have pos := List.length_pos_of_mem h
  simp only [m,List.length_append,List.length_erase_of_mem h] at n
  omega

theorem Full.freeTags (g : Full A (l++r++t)) : FreeTags A l r t :=
  ⟨fullFree g,fullFree (g.permute (by intro a h; simp at h ⊢; grind)
    (by simp only [List.length_append]; omega)),
    fullFree (g.permute (by intro a h; simp at h ⊢; grind)
    (by simp only [List.length_append]; omega))⟩

end UnitCircleNetwork.Chords.Jets.Marked
namespace UnitCircleNetwork.Chords.Jets.Marked
open Lean.Grind
variable {F : Type} [Field F] {A B C : Base F}
  {x y z : F} {l r t m u : List F} {p q w c : Pt F}

def xy (p : Pt F) : List F := [p.1,p.2]

theorem pack (x : Over A p) : inside (closure A) (xy p) := by
  intro z h
  simp [xy] at h
  rcases h with rfl|rfl
  · exact x.1
  · exact x.2

theorem unpack (x : inside (closure A) (xy p)) : Over A p :=
  ⟨x _ List.mem_cons_self,x _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

theorem concat : InBase (join A l r) (hull A (l++r)) :=
  hull.inc (hull.inc hull.left generated.inv
    (fun _ e => hull.right (List.mem_append.mpr (.inl e)))) generated.inv
    (fun _ e => hull.right (List.mem_append.mpr (.inr e)))

theorem split : InBase (hull A (l++r)) (join A l r) :=
  hull.inc (incTrans hull.left hull.left) generated.inv
    (fun _ e => (List.mem_append.mp e).elim
      (fun t => hull.left (hull.right t)) (fun t => hull.right t))

theorem fullPlane (g : Full A (xy p++l)) : PlaneFree (hull A l) p := by
  have a : Fresh A (p.1::p.2::l) := g.fresh
  have b : Fresh A (p.2::p.1::l) :=
    (g.permute (by intro z h; simp [xy] at h ⊢; grind) (by simp [xy])).fresh
  exact ⟨fun h => b.head (h.over hull.tail hull.head),
    fun h => a.head (h.over hull.tail hull.head)⟩

theorem Plane.full (g : PlaneFree (hull A l) p) (e : Full A l) :
    Full A (xy p++l) := by
  apply Fresh.full
  refine ⟨fun t => g.2 (in_one t), ?_,e.fresh⟩
  exact fun t => g.1 (single_iff.mp (closure.mono hull.left t))

theorem pairReplace (g : Full A (xy p++l)) (e : Over (join A (xy q) l) p) :
    Full A (xy q++l) := by
  refine g.replace ?_ (by simp [xy])
  intro z h
  rcases List.mem_append.mp h with v|v
  · exact closure.mono concat (pack e z v)
  · exact span.arg _ (List.mem_append.mpr (.inr v))

theorem Full.push (g : Full A (l++r)) : Full (hull A r) l := by
  intro m h
  have b := g (m++r) (by
    intro z e
    rcases List.mem_append.mp e with u|u
    · exact closure.mono (incTrans join.swap concat) (h z u)
    · exact span.arg _ (List.mem_append.mpr (.inr u)))
  simp only [List.length_append] at b
  omega

theorem Full.left (g : Full A (l++r)) : Full A r :=
  (g.permute (r:=r++l) (by intro z h; simp at h ⊢; grind)
    (by simp only [List.length_append]; omega)).sublist

theorem hull.point : overBase (hull A (xy p)) p :=
  ⟨hull.head,hull.right (List.mem_cons_of_mem _ List.mem_cons_self)⟩

theorem pairSpan (a : Over A q) : InBase (hull A (xy q)) (closure A) :=
  hull.inc closure.incl relativeInv (pack a)

end UnitCircleNetwork.Chords.Jets.Marked
/-!
# A forbidden pair of moving rows, without a component hypothesis
The left tag is the second column q'; the right tag is the entire
second row y=(b,b'); the moving tag is the second end of x=(a,a').
-/
namespace UnitCircleNetwork.Chords.Jets.Marked
open Lean.Grind
variable {F : Type} [Field F] {A B C : Base F}
  {x y z : F} {l r t m u : List F} {p q w c : Pt F}

variable {a a' b b' q' s : Pt F}

theorem Full.flip (g : Full A (l++r)) : Full A (r++l) :=
  g.permute (by intro z h; simp at h ⊢; grind)
    (by simp only [List.length_append]; omega)

theorem Over.transfer (g : Over A p) (i : InBase A (closure B)) :
    Over B p :=
  ⟨closure.join i g.1,closure.join i g.2⟩

theorem Over.fromEnd (g : Over (hull A (xy a)) p) (h : Over (hull A l) a) :
    Over (hull A l) p :=
  Over.transfer g (hull.inc span.base relativeInv (pack h))

theorem overExtend (g : Over (hull A r) p) (h : r ⊆ l) :
    Over (hull A l) p :=
  ⟨span.sub h g.1,span.sub h g.2⟩

theorem pairOver : Over (hull A (xy a)) a :=
  unpack span.arg

theorem Plane.depPair (g : PlaneFree A p) (a : Over (hull A (xy q)) p) :
    PlaneFree A q := by
  have s : Full A [] := Fresh.full trivial
  have t : PlaneFree (hull A []) p :=
    g.weaken (hull.inc closure.incl relativeInv (by intro z v; contradiction))
  have w := Plane.full t s
  rw [List.append_nil] at w
  have v : Full A (xy q++[]) := by
    rw [List.append_nil]
    exact w.replace (pack a) (by simp [xy])
  exact (fullPlane v).weaken span.base

theorem projection (g : Full A (xy a++l)) : Varies (hull A l) a :=
  ⟨fun u => (fullPlane g).2 (single_iff.mp (closure.mono hull.left u)),
   fun u => (fullPlane g).1 (single_iff.mp (closure.mono hull.left u))⟩

/-- A single ambient row pair and column suffice. There is no test
that an arbitrarily chosen real row belongs to some preferred surface. -/
theorem contradiction [IsCharP F 0] (roots : HasRoots F)
    (tri : Triple p q s c)
    (row : Full A (xy a ++ xy b' ++ xy a'))
    (col : PlaneFree (hull A (xy b ++ xy b' ++ xy a')) q')
    (right : Over (hull A (xy b ++ xy b' ++ xy a')) a)
    (pos : Over (hull A (xy a)) p)
    (varies : Varies (hull A (xy a')) p)
    (third : Over (join A (xy q') (xy a')) s)
    (forward : Over (join A (xy s) (xy a')) q')
    (inverse : Over (join A (xy s) (xy q')) a')
    (dual : Over (join A (xy q') (xy b++xy b')) q) : False := by
  have swapped : Full A (xy b++xy b'++xy a') := by
    refine row.replace ?_ (by simp [xy])
    intro z m
    simp only [List.mem_append] at m
    rcases m with (r|r)|r
    · exact pack right z r
    · exact span.arg _ (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr r))))
    · exact span.arg _ (List.mem_append.mpr (.inr r))
  have whole : Full A (xy q'++(xy b++xy b')++xy a') := by
    rw [List.append_assoc]
    exact Plane.full col swapped
  have sub : Full A (xy q'++xy a') := by
    have pass : Full A ((xy q'++xy a')++(xy b++xy b')) :=
      whole.permute (by intro z t; simp only [List.mem_append] at t ⊢; grind)
        (by simp only [List.length_append]; omega)
    exact pass.sublist
  have f := Plane.depPair (fullPlane sub) (forward.lift join.swap)
  have j := Plane.depPair (fullPlane sub.flip) (inverse.lift join.swap)
  have ap := Over.fromEnd pos right
  have T : Triple s p q c :=
    ⟨tri.2.2.1,tri.1,tri.2.1,tri.2.2.2.2.2.symm,tri.2.2.2.1,tri.2.2.2.2.1.symm⟩
  have h := whole.freeTags
  exact TagPoint.impossible
    ⟨h.left,h.right,h.mid,third,ap.lift split,dual,f,varies.1,varies.2,.inl j⟩ roots T

end UnitCircleNetwork.Chords.Jets.Marked
/-!
# No heavy intersections at full-dimensional samples
Coordinates a,b are plane parameter packets. Their associated
physical positions need not be those packets.
-/
namespace UnitCircleNetwork.Chords.Jets.Marked
open Lean.Grind
variable {F : Type} [Field F] {A B C : Base F}
  {x y z : F} {l r t m u : List F} {p q w c : Pt F}

variable {a a' b b' q' s t' : Pt F}

theorem raised (f : Full A l) (h : ¬(span A l).mem z) : Full A (z::l) :=
  Fresh.full ⟨h,f.fresh⟩

theorem noRoom (f : Full A l) (e : inside (span A m) l)
    (h : (span A m).mem z) (length : m.length≤l.length) : (span A l).mem z := by
  apply Classical.byContradiction
  intro n
  have t := raised f n m (by
    intro w u
    rcases List.mem_cons.mp u with rfl | u
    · exact h
    · exact e _ u)
  simp only [List.length_cons] at t; omega

theorem stored (m : xy p ⊆ l) : Over (hull A l) p := overExtend pairOver m

abbrev Link (F : Type) := Pt F → Pt F → Pt F → Prop
variable {V : Link F}

def Reverse (A : Base F) (V : Link F) :=
  ∀ {a q s}, V a q s → ∀ l, Over (hull A l) q → Over (hull A l) s → Over (hull A l) a

def Forward (A : Base F) (V : Link F) :=
  ∀ {a q s}, V a q s → ∀ l, Over (hull A l) a → Over (hull A l) q → Over (hull A l) s

/-- A fifth free axis cannot occur over two free original points. -/
theorem noFifth (f : Forward A V) (pair : Full A (xy q++xy s))
    (v : V a q s) : Over (hull A (xy q++xy s)) a := by
  let m := xy a++xy q
  have pa : Over (hull A m) a := stored (fun {_} h => List.mem_append.mpr (.inl h))
  have pq : Over (hull A m) q := stored (fun {_} h => List.mem_append.mpr (.inr h))
  have ps := f v m pa pq
  apply unpack
  intro z e
  apply noRoom pair (m:=m) _ (pack pa _ e) (by simp [xy,m])
  intro w t
  exact (List.mem_append.mp t).elim (pack pq _) (pack ps _)

theorem noNinth (r : Reverse A V)
    (f : Full A (xy a++xy a'++xy b++xy b'))
    (u : V a q s) (v : V a' q' s) (g : V b q t') (h : V b' q' t') :
    Over (hull A (xy a++xy a'++xy b++xy b')) q' := by
  let m := xy q++xy q'++xy s++xy t'
  have pq : Over (hull A m) q :=
    stored (by intro z j; simp [m,j])
  have pq' : Over (hull A m) q' :=
    stored (by intro z j; simp [m,j])
  have ps : Over (hull A m) s :=
    stored (by intro z j; simp [m,j])
  have pt : Over (hull A m) t' :=
    stored (by intro z j; simp [m,j])
  apply unpack
  intro z e
  apply noRoom f (m:=m) _ (pack pq' _ e) (by simp [xy,m])
  intro w t
  simp only [List.mem_append] at t
  rcases t with ((j|j)|j)|j
  · exact pack (r u m pq ps) w j
  · exact pack (r v m pq' ps) w j
  · exact pack (r g m pq pt) w j
  · exact pack (r h m pq' pt) w j

theorem noThird (g : PlaneFree A p) (h : Over (hull A [x]) p) : False := by
  have t : PlaneFree (hull A []) p :=
    g.weaken (hull.inc closure.incl relativeInv (by intro z v; contradiction))
  have f := Plane.full t (Fresh.full (show Fresh A [] from trivial))
  rw [List.append_nil] at f
  have n := f _ (pack h)
  simp [xy] at n

theorem oneAxis (n : ¬PlaneFree A p) :
    ∃ x, Over (hull A [x]) p := by
  by_cases h : Dep A p.1 p.2
  · exact ⟨p.1,closure.incl hull.head,single_iff.mpr h⟩
  exact ⟨p.2,single_iff.mpr (Classical.byContradiction (fun e => n ⟨h,e⟩)),
    closure.incl hull.head⟩

theorem onCurve (f : Forward A V) (a₀ : Over A a)
    (u : V a q s) (k : ¬PlaneFree A q) : ¬PlaneFree A s := by
  obtain ⟨x,v⟩ := oneAxis k
  exact fun b => noThird b (f u [x] (a₀.lift hull.left) v)

end UnitCircleNetwork.Chords.Jets.Marked

/-!
# Finite parameters detected in constructible families
The ambient algebra is allowed arbitrary constants. In a scalar
projection, the *finite* formula returned by elimination still uses
only a finite common list of coefficient functions on parameters.
-/
namespace UnitCircleNetwork.T4.QE.Packets
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Atoms

variable {F A D X : Type} [Field F] {n k b : Nat}
  {d : A → D} {v : A → List F} {B C : Chords.Base F}
  {P Q : A → Chords.Base F → Prop} {f : A → F} {T : Algebra A F}

abbrev holds (B : Chords.Base F) (i : D) (l : List (D → F)) :=
  ∀ f, f ∈ l → B.mem (f i)

def Bind (P : D → Chords.Base F → Prop) :=
  ∃ l : List (D → F), ∀ i B, holds B i l → P i B

def Uses (d : A → D) (v : A → List F) (P : A → Chords.Base F → Prop) :=
  ∃ l : List (D → F), ∀ i B, holds B (d i) l → inside B (v i) → P i B

theorem Uses.imp (u : Uses d v P) (h : ∀ i B, P i B → Q i B) : Uses d v Q := by
  obtain ⟨l,a⟩ := u
  exact ⟨l,fun i B b t => h i B (a i B b t)⟩

theorem Uses.both (u : Uses d v P) (w : Uses d v Q) :
    Uses d v (fun i B => P i B ∧ Q i B) := by
  obtain ⟨l,g⟩ := u
  obtain ⟨r,h⟩ := w
  exact ⟨l++r,fun i B b t =>
    ⟨g i B (fun _ e => b _ (List.mem_append.mpr (.inl e))) t,
      h i B (fun _ e => b _ (List.mem_append.mpr (.inr e))) t⟩⟩

theorem Bind.join {G H : D → Chords.Base F → Prop} (g : Bind G) (h : Bind H) :
    Bind (fun i B => G i B ∧ H i B) := by
  obtain ⟨l,p⟩ := g
  obtain ⟨r,q⟩ := h
  exact ⟨l++r,fun i B b =>
    ⟨p i B (fun _ e => b _ (List.mem_append.mpr (.inl e))),
      q i B (fun _ e => b _ (List.mem_append.mpr (.inr e)))⟩⟩

theorem Bind.imp {G H : D → Chords.Base F → Prop} (u : Bind G)
    (h : ∀ i B, G i B → H i B) : Bind H := by
  obtain ⟨l,a⟩ := u
  exact ⟨l,fun i B b => h i B (a i B b)⟩

theorem Uses.freeze {G : D → Chords.Base F → Prop} (u : Uses d v P)
    (h : ∀ i C, (∀ a, d a=i → ∀ B, InBase C B → inside B (v a) → P a B) → G i C) :
    Bind G := by
  obtain ⟨l,w⟩ := u
  refine ⟨l,fun i C b => h i C ?_⟩
  rintro a rfl B t g
  exact w a B (fun _ e => t (b _ e)) g

def inventory (d : A → D) (v : A → List F) : Algebra A F where
  mem f := Uses d v (fun i B => B.mem (f i))
  const x := ⟨[fun _ => x],fun _ _ h _ => h _ List.mem_cons_self⟩
  add := fun p q => (p.both q).imp (fun _ B e => B.add e.1 e.2)
  mul := fun p q => (p.both q).imp (fun _ B e => B.mul e.1 e.2)

theorem params (d : A → D) (v : A → List F) (f : D → F) :
    (inventory d v).mem (fun a => f (d a)) :=
  ⟨[f],fun _ _ h _ => h _ List.mem_cons_self⟩

theorem input {p : A → Pt F} (inc : ∀ i, xy (p i) ⊆ v i) :
    Point (inventory d v) p :=
  ⟨⟨[],fun i _ _ t => t _ (inc i List.mem_cons_self)⟩,
    ⟨[],fun i _ _ t => t _ (inc i (List.mem_cons_of_mem _ List.mem_cons_self))⟩⟩

theorem polynomial {g : A → F → F} (h : Bnd (inventory d v) n g) :
    Uses d v (fun i B => ∃ l : List F, inside B l ∧ ∀ t, g i t=horner t l) := by
  induction n generalizing g with
  | zero =>
    rw [Bnd] at h
    exact ⟨[],fun i _ _ _ => ⟨[],by intro z t; contradiction,h i⟩⟩
  | succ n ih =>
    obtain ⟨c,p,h,u,t⟩ := h
    change Uses d v (fun i B => B.mem (c i)) at h
    apply (h.both (ih u)).imp
    rintro i B ⟨a,l,q,j⟩
    refine ⟨c i::l,?_,fun y => by rw [t,j,horner]⟩
    intro z b
    rcases List.mem_cons.mp b with rfl | b
    · exact a
    · exact q _ b

theorem atom {g : A × F → F} (h : (inventory d v).more.mem g) :
    Uses d v (fun i B => ∀ t, ¬Dep B 0 t →
      (g (i,t)=0 ↔ ¬∃ x, g (i,x)≠0)) := by
  obtain ⟨n,h⟩ := h
  apply (polynomial h).imp
  rintro i B ⟨l,q,j⟩ t f
  constructor
  · rintro e ⟨x,m⟩
    exact f ⟨l,fun _ b => .coeff (q _ b),E104Plane.Chart.active_of_eval
      (show horner x l≠0 by rw [←j]; exact m),(j t).symm.trans e⟩
  · exact fun e => Classical.byContradiction fun n => e ⟨_,n⟩

theorem generic (inf : Unbounded F) {U : A × F → Prop}
    (h : Formula (inventory d v).more U) :
    Uses d v (fun i B => ∀ t, ¬Dep B 0 t → (U (i,t) ↔ Cofinite (fun x => U (i,x)))) := by
  induction h with
  | zero h =>
    have r := atom h
    obtain ⟨n,h⟩ := h
    exact r.imp fun i _ w t f => (w t f).trans (cofZero inf (h.step.deg i)).symm
  | nz h =>
    have r := atom h
    obtain ⟨n,h⟩ := h
    apply r.imp
    intro i B w t f
    exact (not_congr (w t f)).trans ((Iff.of_eq (not_not _)).trans (cofNz inf (h.step.deg i)).symm)
  | both _ _ u w =>
    exact (u.both w).imp fun _ _ a t f =>
      (and_congr (a.1 t f) (a.2 t f)).trans cofAnd.symm
  | either p q u w =>
    obtain ⟨_,l⟩ := p.dichotomy
    obtain ⟨_,r⟩ := q.dichotomy
    exact (u.both w).imp fun i _ a t f =>
      (or_congr (a.1 t f) (a.2 t f)).trans (cofOr inf (l i) (r i)).symm

theorem scalar (inf : Unbounded F) {U : A × F → Prop}
    (h : Formula (inventory d v).more U) :
    Uses d v (fun i B => Small (fun x => U (i,x)) → ∀ t, U (i,t) → Dep B 0 t) := by
  obtain ⟨_,k⟩ := h.dichotomy
  exact (generic inf h).imp fun i _ e s t g => Classical.byContradiction
    (fun n => s.avoid ((cofinite_iff inf (k i)).mp ((e t n).mp g)))

end UnitCircleNetwork.T4.QE.Packets
namespace UnitCircleNetwork.T4.QE.Packets
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Atoms

variable {F A D X : Type} [Field F] {n k b : Nat}
  {d : A → D} {v : A → List F} {B C : Chords.Base F}
  {P Q : A → Chords.Base F → Prop} {f : A → F} {T : Algebra A F}

def Fiber (S : Algebra A F) (U : A → Pt F → Prop) :=
  ∀ (X : Type) (T : Algebra X F) (π : X → A), Map S T π →
    ∀ p, Point T p → Formula T (fun a => U (π a) (p a))

variable {U : A → Pt F → Prop}

theorem Fiber.first (closed : T3Fiber.Closed F) (inf : Unbounded F)
    (h : Fiber T U) : Formula T.more (fun a => ∃ y, U a.1 (a.2,y)) :=
  eliminate closed inf (h _ _ (fun t : (A×F)×F => t.1.1) (fun _ b =>
    Algebra.pull (Algebra.pull b)) (fun t => (t.1.2,t.2)) ⟨Algebra.pull T.last,T.more.last⟩)

theorem Fiber.second (closed : T3Fiber.Closed F) (inf : Unbounded F)
    (h : Fiber T U) : Formula T.more (fun a => ∃ x, U a.1 (x,a.2)) :=
  eliminate closed inf (h _ _ (fun t : (A×F)×F => t.1.1) (fun _ b =>
    Algebra.pull (Algebra.pull b)) (fun t => (t.2,t.1.2)) ⟨T.more.last,Algebra.pull T.last⟩)

theorem Fiber.algebraic (closed : T3Fiber.Closed F) (inf : Unbounded F)
    (h : Fiber (inventory d v) U) :
    Uses d v (fun i B => Small (U i) → ∀ t, U i t → Over B t) := by
  apply ((scalar inf (h.first closed inf)).both (scalar inf (h.second closed inf))).imp
  rintro a B ⟨x,y⟩ b t e
  constructor
  · apply x _ _ ⟨t.2,e⟩
    apply (thin.image b Prod.fst).sub
    rintro z ⟨w,h⟩
    exact ⟨(z,w),h,rfl⟩
  · apply y _ _ ⟨t.1,e⟩
    apply (thin.image b Prod.snd).sub
    rintro z ⟨w,h⟩
    exact ⟨(w,z),h,rfl⟩

/-- A family where the parameters are arbitrary tags (including
all varying coefficients), but the three plane packets are formal. -/
def Uniform (V : D → Link F) :=
  ∀ (A : Type) (S : Algebra A F) (d : A → D),
  (∀ z : D → F, S.mem (fun a => z (d a))) →
  ∀ ⦃p q r⦄, Point S p → Point S q → Point S r →
    Formula S (fun a => V (d a) (p a) (q a) (r a))

variable {V : D → Link F}

def FiniteAt (A : Chords.Base F) (V : Link F) :=
  ∀ {a q s}, V a q s → Small (V a q) →
  ∀ l, Over (hull A l) a → Over (hull A l) q → Over (hull A l) s

theorem Uniform.finiteAt (closed : T3Fiber.Closed F) (inf : Unbounded F)
    (h : Uniform V) : Bind (fun i C => FiniteAt C (V i)) := by
  let E := D × Pair F
  let d := fun x : E => x.1
  let l := fun x : E => xy x.2.1++xy x.2.2
  let S := inventory d l
  have a : Point S (fun x => x.2.1) :=
    input (fun _ {_} t => List.mem_append.mpr (.inl t))
  have b : Point S (fun x => x.2.2) :=
    input (fun _ {_} t => List.mem_append.mpr (.inr t))
  let W := fun x : E => V x.1 x.2.1 x.2.2
  have f : Fiber S W := fun X T π e _ z =>
    h X T (fun t => d (π t)) (fun u => e (params d l u)) (a.comp e) (b.comp e) z
  apply (f.algebraic closed inf).freeze
  intro i C m p q t v small k u w
  have ins : inside (span C k) (l (i,p,q)) :=
    fun _ e => (List.mem_append.mp e).elim (pack u _) (pack w _)
  have g := m (i,p,q) rfl _ span.base ins small t v
  exact ⟨Dep.flatten g.1,Dep.flatten g.2⟩

theorem Uniform.cyclic (h : Uniform V) :
    Uniform (fun i q s a => V i a q s) :=
  fun _ _ _ w {_ _ _} a b c => h _ _ _ w c a b

theorem Uniform.swap (h : Uniform V) :
    Uniform (fun i a s q => V i a q s) :=
  fun _ _ _ w {_ _ _} a b c => h _ _ _ w a c b

theorem Uniform.forward (closed : T3Fiber.Closed F) (inf : Unbounded F) (h : Uniform V)
    (m : ∀ i a q, Small (V i a q)) :
    Bind (fun i C => Forward C (V i)) :=
  (h.finiteAt closed inf).imp (fun _ _ w {_ _ _} e => w e (m _ _ _))

theorem Uniform.reverse (closed : T3Fiber.Closed F) (inf : Unbounded F) (h : Uniform V)
    (m : ∀ i q r, Small (fun p => V i p q r)) :
    Bind (fun i C => Reverse C (V i)) :=
  (h.cyclic.forward closed inf m).imp (fun _ _ w {_ _ _} e => w e)

end UnitCircleNetwork.T4.QE.Packets
namespace UnitCircleNetwork.T4.QE.Packets
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Atoms

variable {F A D X : Type} [Field F] {n k b : Nat}
  {d : A → D} {v : A → List F} {B C : Chords.Base F}
  {P Q : A → Chords.Base F → Prop} {f : A → F} {T : Algebra A F}

open Chords.T3Fiber.Curve
variable {l m : List F} {x y : F} {U : A → Pt F → Prop}

/-- Every finite augmentation still leaves a free scalar. -/
def Plenty (B : Chords.Base F) := ∀ l, ∃ x, ¬(span B l).mem x

abbrev byList (l : List F) := Scalars.span l.get

theorem listIn : inside (byList l) l := by
  intro x h
  obtain ⟨i,rfl⟩ := List.get_of_mem h
  exact ⟨.var i,rfl⟩

theorem listMap (h : inside B l) : InBase (byList l) B := by
  rintro z ⟨p,rfl⟩
  induction p with
  | zero => exact B.zero
  | one => exact B.one
  | var i => exact h _ (List.get_mem _ _)
  | add _ _ u w => exact B.add u w
  | sub _ _ u w => exact B.sub u w
  | mul _ _ u w => exact B.mul u w

theorem available (u : Large F) (l : List F) : Plenty (byList l) := by
  intro m
  obtain ⟨z,h⟩ := Scalars.fresh u (Exhaust.fin _) (l++m).get
  let R := closure (byList (l++m))
  have t : inside R (l++m) := fun _ h => closure.incl (listIn _ h)
  have b : InBase (byList l) R := listMap (fun _ e => t _ (List.mem_append.mpr (.inl e)))
  exact ⟨_,fun e => h (span.inc b (fun _ t' => t _ (List.mem_append.mpr (.inr t'))) e)⟩

theorem Bind.enough {G : D → Chords.Base F → Prop} (h : Bind G) (u : Large F) (i : D) :
    ∃ C, Plenty C ∧ G i C := by
  obtain ⟨l,k⟩ := h
  exact ⟨_,available u (l.map (fun f => f i)),k i _ (fun _ h =>
    listIn _ (List.mem_map.mpr ⟨_,h,rfl⟩))⟩

theorem Plenty.extend (p : Plenty B) (l : List F) : Plenty (hull B l) := by
  intro m
  obtain ⟨z,h⟩ := p (l++m)
  exact ⟨_,fun e => h (closure.mono concat e)⟩

theorem Plenty.choose [IsCharP F 0] (p : Plenty B) {R : F → Prop} (h : Cofinite R) :
    ∃ x, R x ∧ ¬Dep B 0 x := by
  obtain ⟨t,e⟩ := p []
  obtain ⟨m,w⟩ := h
  apply Classical.byContradiction
  intro no
  apply Raw.infiniteGround ⟨B.mem,B.zero,B.one,B.add,B.sub,B.mul⟩ m
  apply AtMost.pull (fun a => t+a) (by intro x y h; grind) _ w
  intro a g v
  apply no
  refine ⟨_,v,?_⟩
  intro b
  have z := b.sub (Gen.coeff (x:=0) (k:=B) g).dep
  rw [show t+a-a=t by grind] at z
  exact e (closure.mono hull.left z)

/-- Two successive cofinite scalar fibers, not an assertion about
the dimension of an arbitrary closure. -/
def Broad (R : Pt F → Prop) :=
  Cofinite (fun x => Cofinite (fun y => R (x,y)))

omit [Field F] in
theorem Broad.meet {R S : Pt F → Prop} (a : Broad R) (b : Broad S) :
    Broad (fun z => R z ∧ S z) := by
  unfold Broad
  have h := cofAnd.mpr (And.intro a b)
  exact Atoms.Small.sub h (fun _ e t => e (cofAnd.mpr t))

omit [Field F] in
theorem Broad.get {R : Pt F → Prop} (h : Broad R) (inf : Unbounded F) :
    ∃ p, R p := by
  obtain ⟨n,a⟩ := h
  apply Classical.byContradiction
  intro no
  apply inf _ (a.weaken ?_)
  rintro x _ ⟨m,b⟩
  exact inf _ (b.weaken fun y _ e => no ⟨(x,y),e⟩)

theorem Broad.full [IsCharP F 0] {R : Pt F → Prop} (h : Broad R) (p : Plenty B)
    (m : Full B l) : ∃ z, R z ∧ Full B (xy z++l) := by
  obtain ⟨x,t,f⟩ := (p.extend l).choose h
  have h₁ : Full B (x::l) := raised m f
  obtain ⟨y,r,e⟩ := (p.extend (x::l)).choose t
  have h₂ := raised h₁ e
  exact ⟨(x,y),r,h₂.permute (by intro z h; simp [xy] at h ⊢; grind) (by simp [xy])⟩

theorem notBroad {R : Pt F → Prop} (h : ¬Broad R) : Sparse R := by
  intro n f d e
  apply Classical.byContradiction
  intro no
  obtain ⟨z,w⟩ := e
  apply h
  refine ⟨_,((d.horizontal z.2).roots ⟨z.1,w⟩).weaken ?_⟩
  intro x bad
  apply Classical.byContradiction
  intro nz
  exact bad ⟨_,((d.vertical x).roots ⟨z.2,nz⟩).weaken
    (fun y ne => Classical.byContradiction (fun u => no ⟨(x,y),u,ne⟩))⟩

theorem Fiber.broad (inf : Unbounded F) (h : Fiber T U) :
    Formula T (fun i => Broad (U i)) := by
  have e : Map T T.more.more (fun a => a.1.1) :=
    fun _ g => Algebra.pull (Algebra.pull g)
  exact ((h _ _ _ e (fun x => (x.1.2,x.2)) ⟨Algebra.pull T.last,T.more.last⟩).generic inf).generic inf

theorem Fiber.infinite (closed : T3Fiber.Closed F) (inf : Unbounded F)
    (h : Fiber T U) : Formula T (fun i => T4.unlimited (U i)) := by
  apply infinitePoint closed inf
  exact h _ T.more.more (fun x => x.1.1) (fun _ g => Algebra.pull (Algebra.pull g)) (fun x => (x.1.2,x.2))
    ⟨Algebra.pull T.last,T.more.last⟩

end UnitCircleNetwork.T4.QE.Packets
namespace UnitCircleNetwork.T4.QE.Packets
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Atoms

variable {F A D X : Type} [Field F] {n k b : Nat}
  {d : A → D} {v : A → List F} {B C : Chords.Base F}
  {P Q : A → Chords.Base F → Prop} {f : A → F} {T : Algebra A F}

variable {U : A → Pt F → Prop} {V : D → Link F}

theorem Fiber.cap (closed : T3Fiber.Closed F) (inf : Unbounded F)
    (h : Fiber T U) : ∃ k, ∀ a, Cap (U a) k := by
  apply capPoint closed inf (S:=T)
  exact h _ T.more.more (fun x => x.1.1) (fun _ g => Algebra.pull (Algebra.pull g))
    (fun x => (x.1.2,x.2)) ⟨Algebra.pull T.last,T.more.last⟩

theorem smallByProjection {Y Z : Type} {R : Y × Z → Prop}
    (s : Small (fun x => ∃ y, R (x,y))) (t : Small (fun y => ∃ x, R (x,y))) :
    Small R :=
  smallPair s (fun x => t.sub (fun _ h => ⟨x,h⟩))

theorem noFreeScalar [IsCharP F 0] {R : F → Prop}
    (inf : Unbounded F) (e : EitherSize R k)
    (enough : Plenty B) (h : ∀ x, R x → Dep B 0 x) : Small R := by
  rcases splitSize R with t|t
  · exact t
  obtain ⟨x,r,n⟩ := enough.choose ((cofinite_iff inf e).mpr t)
  exact (n (h x r)).elim

theorem Fiber.bound [IsCharP F 0] (closed : T3Fiber.Closed F) (inf : Unbounded F)
    (h : Fiber T U) (i : A) (enough : Plenty B) (k : ∀ x, U i x → Over B x) :
    Small (U i) := by
  obtain ⟨_,f⟩ := (h.first closed inf).dichotomy
  obtain ⟨_,g⟩ := (h.second closed inf).dichotomy
  apply smallByProjection
  · apply noFreeScalar inf (f i) enough
    rintro a ⟨b,t⟩
    exact (k (a,b) t).1
  · apply noFreeScalar inf (g i) enough
    rintro b ⟨a,t⟩
    exact (k (a,b) t).2

def last (V : D → Link F) (x : D × Pair F) := V x.1 x.2.1 x.2.2

theorem Uniform.last (h : Uniform V) :
    Fiber (allCoeff (D × Pair F) F) (Packets.last V) :=
  fun _ _ π t _ z => h _ _ (fun x => (π x).1) (fun z => @t (fun a => z a.1) trivial)
    (p:=fun x => (π x).2.1) (q:=fun x => (π x).2.2)
    ⟨@t (fun a => a.2.1.1) trivial,@t (fun a => a.2.1.2) trivial⟩
    ⟨@t (fun a => a.2.2.1) trivial,@t (fun a => a.2.2.2) trivial⟩ z

theorem Uniform.cap (closed : T3Fiber.Closed F) (inf : Unbounded F)
    (h : Uniform V) : ∃ k, ∀ i a b, Cap (V i a b) k := by
  obtain ⟨k,z⟩ := h.last.cap closed inf
  exact ⟨k,fun i a b => z (i,a,b)⟩

def firstLarge (V : Link F) (q r : Pt F) := T4.unlimited (fun a => V a q r)
def pruned (V : Link F) (a q r : Pt F) := V a q r ∧ ¬firstLarge V q r

omit [Field F] in
theorem pruned.finite (V : Link F) (q r : Pt F) :
    Small (fun a => pruned V a q r) := by
  rcases splitSize (fun a => V a q r) with b|b
  · exact b.sub (fun _ h => h.1)
  exact ⟨0,⟨fun x => (x.property.2 b).elim,fun x _ _ => (x.property.2 b).elim⟩⟩

theorem Uniform.pruned (closed : T3Fiber.Closed F) (inf : Unbounded F)
    (h : Uniform V) : Uniform (fun i => Packets.pruned (V i)) := by
  intro X S r w p q t a b c
  have e : Fiber S (fun x u => V (r x) u (q x) (t x)) :=
    fun _ _ π g _ f => h _ _ (fun y => r (π y)) (fun z => g (w z)) f (b.comp g) (c.comp g)
  exact (h _ _ _ w a b c).both (e.infinite closed inf).neg

theorem Uniform.fifth [IsCharP F 0] (cl : T3Fiber.Closed F) (u : Large F)
    (h : Uniform V) (f : ∀ i a q, Small (V i a q)) (i : D) :
    ∃ B, Plenty B ∧ ∀ q s, Full B (xy q++xy s) → ¬firstLarge (V i) q s := by
  obtain ⟨B,p,b⟩ := (h.forward cl u.infinite f).enough u i
  exact ⟨B,p,fun q s g => (h.cyclic.last.bound cl u.infinite (i,q,s)
    (p.extend _) (fun _ e => noFifth b g e)).avoid⟩

end UnitCircleNetwork.T4.QE.Packets

#check UnitCircleNetwork.Chords.Jets.Marked.Full.freeTags
#print axioms UnitCircleNetwork.Chords.Jets.Marked.Full.freeTags
#check UnitCircleNetwork.Chords.Jets.Marked.contradiction
#print axioms UnitCircleNetwork.Chords.Jets.Marked.contradiction
#check UnitCircleNetwork.Chords.Jets.Marked.noFifth
#print axioms UnitCircleNetwork.Chords.Jets.Marked.noFifth
#check UnitCircleNetwork.Chords.Jets.Marked.noNinth
#print axioms UnitCircleNetwork.Chords.Jets.Marked.noNinth
#check UnitCircleNetwork.Chords.Jets.Marked.onCurve
#print axioms UnitCircleNetwork.Chords.Jets.Marked.onCurve
#check UnitCircleNetwork.T4.QE.Packets.Fiber.algebraic
#print axioms UnitCircleNetwork.T4.QE.Packets.Fiber.algebraic
#check UnitCircleNetwork.T4.QE.Packets.Fiber.bound
#print axioms UnitCircleNetwork.T4.QE.Packets.Fiber.bound
#check UnitCircleNetwork.T4.QE.Packets.Uniform.forward
#print axioms UnitCircleNetwork.T4.QE.Packets.Uniform.forward
#check UnitCircleNetwork.T4.QE.Packets.Uniform.reverse
#print axioms UnitCircleNetwork.T4.QE.Packets.Uniform.reverse
#check UnitCircleNetwork.T4.QE.Packets.Uniform.cap
#print axioms UnitCircleNetwork.T4.QE.Packets.Uniform.cap
#check UnitCircleNetwork.T4.QE.Packets.Uniform.pruned
#print axioms UnitCircleNetwork.T4.QE.Packets.Uniform.pruned
#check UnitCircleNetwork.T4.QE.Packets.Uniform.fifth
#print axioms UnitCircleNetwork.T4.QE.Packets.Uniform.fifth
