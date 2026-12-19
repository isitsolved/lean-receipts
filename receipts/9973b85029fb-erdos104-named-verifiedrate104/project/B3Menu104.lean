import B3Rigid104

namespace UnitCircleNetwork.B3
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired T4 T4.QE T4.QE.Velocity
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c d : Pt F}
  {X Y Z R A B U V P Q : Pt F} {x y t u : F}

theorem Ground.up (a : Ground k p) (i : InBase k K) : Ground K p := ⟨i a.1,i a.2⟩

abbrev fieldPair (k : Chords.Base F) (p q : Pt F) := frame (frame k p) q

theorem meet [IsCharP F 0] (ec : Chords.on p c) (fp : PlaneFree k p)
    (fre : ¬ Dep (fieldPair k p q) 0 (p.1-c.1))
    (h : (frame k c).mem x) (v : (fieldPair k p q).mem x) :
    Dep k 0 x := by
  have gu : ¬Dep (frame k p) 0 (p.1-c.1) := fun t => fre (closure.mono frame.incl t)
  obtain ⟨s⟩ := sweep fp gu ec rfl
  have neg : ∀ {L : Chords.Base F}, Dep L 0 (c.1-p.1) → Dep L 0 (p.1-c.1) := by
    intro L n
    rw [show p.1-c.1=0-(c.1-p.1) by grind]
    exact ((Gen.coeff L.zero).dep.sub n)
  have np : ¬Dep (frame k c) 0 (c.1-p.1) := fun t => s.loose (neg t)
  obtain ⟨r⟩ := sweep s.free np (Chords.symm ec) rfl
  obtain ⟨E,e,u⟩ := Extension.variation charZero (fieldPair k p q) (c.1-p.1)
    (fun t => fre (neg t))
  let r' : Sweep k c p (c.1-p.1) := {r with D:=E, d:=fun t => e (frame.incl t), du:=u}
  have d : r'.D.d x=0 := e v
  obtain ⟨_,a,b⟩ := r'.weight h h (by rw [d];grind)
  exact r'.rigid h a b

theorem linked [IsCharP F 0] (ec : Chords.on p c) (ed : Chords.on q d)
    (fp : PlaneFree k p) (fq : PlaneFree k q)
    (fre : ¬ Dep (fieldPair k p q) 0 (p.1-c.1))
    (g : Ground (frame k c) d) : Ground (frame k p) q := by
  let K := fieldPair k p q
  have bad : ∀ z, (z=q.1 ∨ z=q.2) → K.mem z → (frame k p).mem z := by
    intro z w m
    apply Classical.byContradiction
    intro n
    obtain ⟨D,h,j,r,s⟩ := Extension.preserving charZero (k:=frame k p) (B:=K)
      frame.incl relativeInv m (fun u => n (frame.closed (frame k p).zero u)) fre
    have a := congrArg D.d ec
    rw [D.mul,r,D.sub,h frame.snd,D.one] at a
    rw [D.sub,h frame.fst] at r
    have cc : Kills (frame k c) D :=
      frame.kills (fun t => h (frame.incl t)) (by grind)
        (by unfold Chords.on at ec;grind) charZero
    have b := congrArg D.d ed
    rw [D.mul,D.sub,D.sub,cc g.1,cc g.2,D.one] at b
    unfold Chords.on at ed
    have nz : D.d q.2≠0 := by rcases w with rfl|rfl <;> grind
    have l : K.mem ((q.1-d.1)*(q.1-d.1)) := by
      have inv := Field.mul_inv_cancel nz
      have t : ((q.1-d.1)*(q.1-d.1))*D.d q.2=0-D.d q.1 := by grind
      have eq : (q.1-d.1)*(q.1-d.1)=(0-D.d q.1)*(D.d q.2)⁻¹ := by grind
      rw [eq]
      exact K.mul (K.sub K.zero (j frame.fst)) ((j frame.snd).inv nz)
    have x : K.mem d.1 := by
      rw [show d.1=q.1-(q.1-d.1) by grind]
      exact K.sub frame.fst (Sweep.inFrameSquare l)
    have y : K.mem d.2 := by
      have nz : q.1-d.1≠0 := by grind
      have := Field.mul_inv_cancel nz
      rw [show d.2=q.2-(q.1-d.1)⁻¹ by grind]
      exact K.sub frame.snd ((K.sub frame.fst x).inv nz)
    have t := meet ec fp fre g.1 x
    have v := meet ec fp fre g.2 y
    have : Dep k q.1 q.2 := by
      have nz : q.1-d.1≠0 := by grind
      have := Field.mul_inv_cancel nz
      rw [show q.2=d.2+(q.1-d.1)⁻¹ by grind]
      have i : InBase k (Jets.relative k q.1) := fun r => (Gen.coeff r).dep
      have a : Dep k q.1 d.1 := Dep.flatten (t.over i (Jets.relative k q.1).zero)
      have b : Dep k q.1 d.2 := Dep.flatten (v.over i (Jets.relative k q.1).zero)
      exact b.add (((Gen.var.dep).sub a).inv nz)
    exact fq.1 this
  exact ⟨bad _ (.inl rfl) frame.fst,bad _ (.inr rfl) frame.snd⟩

end UnitCircleNetwork.B3

namespace UnitCircleNetwork.B3
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired T4 T4.QE T4.QE.Velocity
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c d : Pt F}
  {X Y Z R A B U V P Q : Pt F} {x y t u : F}

def Gate (A B P Q : Pt F) :=
  A.1≠B.1 ∧ A.2≠B.2 ∧ P.2≠Q.2 ∧ Away A B P ∧ Away A B Q

theorem blocked [IsCharP F 0] (cl : T3Fiber.Closed F)
    (a : Ground k A) (b : Ground k B) (u : Ground k U)
    (v : Ground k V) (l : Ground k P) (r : Ground k Q)
    (t : Gate A B P Q) (h : Step A B X Y) (j : Step U V Y Z) (w : Route P Q X R)
    (e : Across Z R c d) (ec : Chords.on p c) (ed : Chords.on q d)
    (fp : PlaneFree k p) (fq : PlaneFree k q)
    (fre : ¬Dep (fieldPair k p q) 0 (p.1-c.1)) : False := by
  have gu : ¬Dep (frame k p) 0 (p.1-c.1) := fun t => fre (closure.mono frame.incl t)
  obtain ⟨s⟩ := sweep fp gu ec rfl
  have fc := s.free
  have hx : Jets.Over (hull k (xy X)) X := Marked.pairOver
  have hy := h.1.over (a.up hull.left) (b.up hull.left) hx
  have hz := j.1.over (u.up hull.left) (v.up hull.left) hy
  have hr := w.over (l.up hull.left) (r.up hull.left) hx
  have cc := hz.center hr e.left
  have dd := hz.center hr e.right
  have xf := Marked.Plane.depPair fc cc
  have ff : Marked.Full k (xy c++[]) := Marked.Plane.full
    (fc.weaken (hull.inc closure.incl relativeInv (by intro z o;contradiction)))
    (Marked.Fresh.full trivial)
  rw [List.append_nil] at ff
  have gd : Ground (frame k c) d :=
    ⟨noRoom ff (pack cc) dd.1 (by simp [xy]),noRoom ff (pack cc) dd.2 (by simp [xy])⟩
  have m := linked ec ed fp fq fre gd
  have z := Sweep.rigidMap cl fp gu ec fq m.1 m.2 gd.1 gd.2 ed
  obtain ⟨ab,ab',pq,op,oq⟩ := t
  exact noStraight cl (xf.weaken incId) (a.up closure.incl) (b.up closure.incl)
    (u.up closure.incl) (v.up closure.incl) (l.up closure.incl) (r.up closure.incl)
    ab ab' pq op oq h j w e z

end UnitCircleNetwork.B3

#print axioms UnitCircleNetwork.B3.blocked

namespace UnitCircleNetwork.B3
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired T4 T4.QE T4.QE.Velocity
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c d : Pt F}
  {X Y Z R A B U V P Q : Pt F} {x y t u : F}

def Turn (A B X Y : Pt F) :=
  Step A B X Y ∧ ∃ c d, Across X Y c d ∧ Chords.on A c ∧ Chords.on B d

def Track (A B U V X Z : Pt F) := ∃ Y, Turn A B X Y ∧ Turn U V Z Y

def cross (A B U V P Q p q X : Pt F) :=
  ∃ Z, Track A B U V X Z ∧ Track P Q p q X Z

theorem Track.path (e : Track A B U V X Z) : Path A B U V X Z := by
  obtain ⟨Y,h,j⟩ := e
  exact ⟨Y,h.1,j.1.2,j.1.1⟩

theorem Track.symm (e : Track A B U V X Z) : Track U V A B Z X := by
  obtain ⟨Y,h,j⟩ := e; exact ⟨Y,j,h⟩

theorem pairJoin : InBase (fieldPair k p q) (span k (xy p++xy q)) :=
  closure.join (hull.inc (closure.mono
    (hull.inc hull.left generated.inv (fun _ m => hull.right (List.mem_append.mpr (.inl m)))))
    relativeInv (fun _ m => span.arg _ (List.mem_append.mpr (.inr m))))

theorem pinned [IsCharP F 0] (cl : T3Fiber.Closed F)
    (a : Ground k A) (b : Ground k B) (u : Ground k U)
    (v : Ground k V) (l : Ground k P) (r : Ground k Q)
    (t : Gate A B P Q) (h : Step A B X Y) (j : Step U V Y Z) (w : Route P Q X R)
    (e : Across Z R c d) (ec : Chords.on p c) (ed : Chords.on q d)
    (fp : PlaneFree k p) (fq : PlaneFree k q)
    (i : InBase (fieldPair k p q) (closure K)) : Jets.Over K c := by
  have m : Dep (fieldPair k p q) 0 (p.1-c.1) :=
    Classical.byContradiction (blocked cl a b u v l r t h j w e ec ed fp fq)
  have t₁ : (closure K).mem (p.1-c.1) := closure.join i m
  have px := i (frame.incl frame.fst)
  have py := i (frame.incl frame.snd)
  unfold Chords.on at ec
  have nz : p.1-c.1≠0 := by grind
  have := Field.mul_inv_cancel nz
  change Ground (closure K) c
  refine ⟨?_,?_⟩
  · rw [show c.1=p.1-(p.1-c.1) by grind];exact (closure K).sub px t₁
  · rw [show c.2=p.2-(p.1-c.1)⁻¹ by grind];exact (closure K).sub py (t₁.inv nz)

theorem crossOver [IsCharP F 0] (cl : T3Fiber.Closed F)
    (a : Ground k A) (b : Ground k B) (u : Ground k U)
    (v : Ground k V) (l : Ground k P) (r : Ground k Q)
    (t : Gate A B P Q) (fp : PlaneFree k p) (fq : PlaneFree k q)
    (e : cross A B U V P Q p q X) : Jets.Over (hull k (xy p++xy q)) X := by
  obtain ⟨Z,h,R,⟨w,_⟩,_,c,d,g,ec,ed⟩ := e
  obtain ⟨Y,h,j⟩ := h.path
  have mc := pinned cl a b u v l r t h j w.1 g ec ed fp fq pairJoin
  have md := pinned cl a b u v l r t h j w.1
    ⟨g.right,g.left,Ne.symm g.apart⟩ ed ec fq fp
    (incTrans pairJoin (span.sub (l:=xy q++xy p) (r:=xy p++xy q) (by simp [List.subset_def,or_comm])))
  exact w.2.over (l.up hull.left) (r.up hull.left)
    (mc.center md ⟨g.apart,Chords.symm g.left.2.2,Chords.symm g.right.2.2⟩)

end UnitCircleNetwork.B3
#print axioms UnitCircleNetwork.B3.crossOver

namespace UnitCircleNetwork.B3
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber
  T4 T4.QE T4.QE.Packets T4.Atoms
variable {F I J : Type} [Field F] {k : Chords.Base F}
  {A B U V P Q p q X Y Z R c d : I → Pt F} {S : Algebra I F}

theorem gateFormula (a : Point S A) (b : Point S B) (l : Point S P) (r : Point S Q) :
    Formula S (fun i => Gate (A i) (B i) (P i) (Q i)) := by
  have aw : ∀ {z : I → Pt F}, Point S z →
      Formula S (fun i => Away (A i) (B i) (z i)) := by
    intro z h
    apply Formula.congr (((eqn h.2 a.2).neg).both (((eqn h.2 b.2).neg).both
      ((eqn (S.mul (S.const 2) h.2) (S.add a.2 b.2)).neg)))
    intro i
    exact ⟨fun t => ⟨t.1,t.2.1,t.2.2⟩,fun t => ⟨t.fst,t.snd,t.mid⟩⟩
  exact (eqn a.1 b.1).neg.both ((eqn a.2 b.2).neg.both
    ((eqn l.2 r.2).neg.both ((aw l).both (aw r))))

theorem routeFormula (cl : T3Fiber.Closed F) (inf : Unbounded F)
    (a : Point S A) (b : Point S B) (x : Point S X) (y : Point S Y) :
    Formula S (fun i => Route (A i) (B i) (X i) (Y i)) := by
  unfold Route
  apply existsPoint cl inf
  intro I' T π e c t
  apply existsPoint cl inf
  intro I'' H σ g d w
  have z := (x.comp e).comp g
  have r := (y.comp e).comp g
  have s := t.comp g
  exact (Blocks.centreFormula z ((a.comp e).comp g) s).both
    ((Blocks.centreFormula z ((b.comp e).comp g) w).both
      ((eqn (H.add z.1 r.1) (H.add s.1 w.1)).both (eqn (H.add z.2 r.2) (H.add s.2 w.2))))

theorem acrossFormula (x : Point S X) (y : Point S Y) (h : Point S c) (j : Point S d) :
    Formula S (fun i => Across (X i) (Y i) (c i) (d i)) := by
  apply Formula.congr ((Blocks.centreFormula x y h).both
    ((Blocks.centreFormula x y j).both (different h j)))
  intro i
  exact ⟨fun t => ⟨t.1,t.2.1,t.2.2⟩,fun t => ⟨t.left,t.right,t.apart⟩⟩

theorem turnFormula (cl : T3Fiber.Closed F) (inf : Unbounded F)
    (a : Point S A) (b : Point S B) (x : Point S X) (y : Point S Y) :
    Formula S (fun i => Turn (A i) (B i) (X i) (Y i)) := by
  unfold Turn
  apply Formula.both ((routeFormula cl inf a b x y).both (routeFormula cl inf a b y x))
  apply existsPoint cl inf
  intro I' T π e c t
  apply existsPoint cl inf
  intro I'' H σ g d w
  exact (acrossFormula ((x.comp e).comp g) ((y.comp e).comp g) (t.comp g) w).both
    ((circle ((a.comp e).comp g) (t.comp g)).both (circle ((b.comp e).comp g) w))

theorem trackFormula (cl : T3Fiber.Closed F) (inf : Unbounded F)
    (a : Point S A) (b : Point S B) (u : Point S U) (v : Point S V)
    (x : Point S X) (z : Point S Z) :
    Formula S (fun i => Track (A i) (B i) (U i) (V i) (X i) (Z i)) := by
  unfold Track
  apply existsPoint cl inf
  intro I' T π e y t
  exact (turnFormula cl inf (a.comp e) (b.comp e) (x.comp e) t).both
    (turnFormula cl inf (u.comp e) (v.comp e) (z.comp e) t)

theorem crossFiber (cl : T3Fiber.Closed F) (inf : Unbounded F)
    (a : Point S A) (b : Point S B) (u : Point S U) (v : Point S V)
    (l : Point S P) (r : Point S Q) (m : Point S p) (n : Point S q) :
    Fiber S (fun i => cross (A i) (B i) (U i) (V i) (P i) (Q i) (p i) (q i)) := by
  intro I' T π e x h
  unfold cross
  apply existsPoint cl inf
  intro I'' H σ g z w
  exact (trackFormula cl inf ((a.comp e).comp g) ((b.comp e).comp g)
    ((u.comp e).comp g) ((v.comp e).comp g) (h.comp g) w).both
    (trackFormula cl inf ((l.comp e).comp g) ((r.comp e).comp g)
      ((m.comp e).comp g) ((n.comp e).comp g) (h.comp g) w)

end UnitCircleNetwork.B3

namespace UnitCircleNetwork.B3
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber
  T4 T4.QE T4.QE.Packets T4.Atoms
variable {F I J : Type} [Field F] {k : Chords.Base F}
  {A B U V P Q p q X Y Z R c d : I → Pt F} {S : Algebra I F}

theorem abundant (big : Large F) (e : Exhaust I) (a : I → F) :
    Plenty (coeffs a) := by
  obtain ⟨l,s⟩ := e
  have i : InBase (coeffs a) (byList (l.map a)) :=
    coeffs.inc (fun j => listIn _ (List.mem_map.mpr ⟨_,s j,rfl⟩))
  intro m
  obtain ⟨z,t⟩ := available big (l.map a) m
  exact ⟨z,fun g => t (closure.mono (hull.grow i) g)⟩

theorem bothPlane {a : I → F} {x : Pt F} (inf : Unbounded F)
    (h : ∀ j, ¬ Vanishes a (Blocks.plane x) j) : PlaneFree (coeffs a) x := by
  constructor
  · intro d
    have f := closure.incl (lineInput a (Blocks.plane x) (i:=true) (j:=false) (by decide))
    obtain ⟨e,w⟩ := written (a:=a) inf (incTrans lineCoeffs closure.incl) f d
    exact h e w
  · intro d
    have f := closure.incl (lineInput a (Blocks.plane x) (i:=false) (j:=true) (by decide))
    obtain ⟨e,w⟩ := written (a:=a) inf (incTrans lineCoeffs closure.incl) f d
    exact h e w

abbrev Six := Fin 6 × Bool
abbrev Eight := Six ⊕ Bool × Bool
abbrev Code := QE.Witness Six Bool

def base (a : Eight → F) := fun j => a (.inl j)
def site (a : Eight → F) (i : Fin 6) := (a (.inl (i,true)),a (.inl (i,false)))
def endPt (a : Eight → F) (i : Bool) := (a (.inr (i,true)),a (.inr (i,false)))
def common (a : Eight → F) : Pt F → Prop :=
  cross (site a 0) (site a 1) (site a 2) (site a 3) (site a 4) (site a 5)
    (endPt a true) (endPt a false)

def clash (a : Eight → F) := Gate (site a 0) (site a 1) (site a 4) (site a 5) ∧
  T4.unlimited (common a)
def eitherCode (e : Code) (a : Eight → F) :=
  Vanishes (base a) (Blocks.plane (endPt a true)) e ∨
  Vanishes (base a) (Blocks.plane (endPt a false)) e

theorem commonTest (cl : T3Fiber.Closed F) (inf : Unbounded F)
    {a : I → Eight → F} (v : ∀ i, S.mem (fun z => a z i)) :
    Fiber S (fun z => common (a z)) := by
  have x : ∀ i, Point S (fun z => site (a z) i) :=
    fun i => ⟨v (.inl (i,true)),v (.inl (i,false))⟩
  have y : ∀ i, Point S (fun z => endPt (a z) i) :=
    fun i => ⟨v (.inr (i,true)),v (.inr (i,false))⟩
  exact crossFiber cl inf (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (y true) (y false)

theorem clashTest (cl : T3Fiber.Closed F) (inf : Unbounded F) : Test (clash (F:=F)) := by
  intro I S a v
  have x : ∀ i, Point S (fun z => site (a z) i) :=
    fun i => ⟨v (.inl (i,true)),v (.inl (i,false))⟩
  exact (gateFormula (x 0) (x 1) (x 4) (x 5)).both ((commonTest cl inf v).infinite cl inf)

theorem codeTest (cl : T3Fiber.Closed F) (inf : Unbounded F) (e : Code) :
    Test (eitherCode (F:=F) e) := by
  intro I S a v
  have x : ∀ i, S.mem (fun z => base (a z) i) := fun i => v (.inl i)
  have y : ∀ i j, S.mem (fun z => Blocks.plane (endPt (a z) i) j) := by
    intro i j;cases j
    · exact v (.inr (i,false))
    · exact v (.inr (i,true))
  exact (witnessFormula cl inf e x (y true)).either (witnessFormula cl inf e x (y false))

theorem boolEx : Exhaust Bool := ⟨[true,false],by intro i;cases i <;> simp⟩
theorem sixEx : Exhaust Six := (Exhaust.fin _).prod boolEx

theorem commonAll (cl : T3Fiber.Closed F) (inf : Unbounded F) :
    Fiber (allCoeff (Eight → F) F) common :=
  commonTest cl inf (a:=id) (fun _ => trivial)

theorem menu [IsCharP F 0] (cl : T3Fiber.Closed F) (big : Large F) :
    ∃ l : List Code, ∀ a : Eight → F, clash a → ∃ j, j ∈ l ∧ eitherCode j a := by
  apply (clashTest cl big.infinite).cover (codeTest cl big.infinite)
    (sixEx.sum (boolEx.prod boolEx)) cl big (countedWitness sixEx boolEx)
  intro a h
  apply Classical.byContradiction
  intro n
  have f := bothPlane (a:=base a) (x:=endPt a true) big.infinite
    (fun j w => n ⟨j,.inl w⟩)
  have g := bothPlane (a:=base a) (x:=endPt a false) big.infinite
    (fun j w => n ⟨j,.inr w⟩)
  have s : ∀ i, Ground (coeffs (base a)) (site a i) := fun i =>
    ⟨coeffs.input (base a) (i,true),coeffs.input (base a) (i,false)⟩
  exact ((commonAll cl big.infinite).bound cl big.infinite a
    ((abundant big sixEx (base a)).extend (xy (endPt a true)++xy (endPt a false)))
    (fun _ e => crossOver cl (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) h.1 f g e)).avoid h.2

end UnitCircleNetwork.B3
#print axioms UnitCircleNetwork.B3.menu

namespace UnitCircleNetwork.B3
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber
  T4 T4.QE T4.QE.Packets T4.Atoms
variable {F I J : Type} [Field F] {k : Chords.Base F}
  {A B U V P Q p q X Y Z R c d : I → Pt F} {S : Algebra I F}

def combo (A B U V P Q : Pt F) (i : Six) : F :=
  Blocks.plane (if i.1=0 then A else if i.1=1 then B else if i.1=2 then U
    else if i.1=3 then V else if i.1=4 then P else Q) i.2

def board (A B U V P Q p q : Pt F) : Eight → F :=
  cat (combo A B U V P Q) (fun i => Blocks.plane (if i.1 then p else q) i.2)

variable {e h : Nat}

theorem menuBound (l : List Code) :
    ∃ d, ∀ {I : Type} {p q : I → Pt F} {e h}, d≤e → Tight p e h → Tight q e h →
      ∀ a : Six → F, AtMost (fun i => ∃ j, j ∈ l ∧
        (Vanishes a (Blocks.plane (p i)) j ∨ Vanishes a (Blocks.plane (q i)) j))
        (2*l.length*h) := by
  induction l with
  | nil =>
    refine ⟨0,?_⟩
    intro I p q e h _ _ _ _
    exact emptyBound (by simp)
  | cons j l ih =>
    obtain ⟨d,b⟩ := ih
    obtain ⟨m,f⟩ := Blocks.planeTest (F:=F) j
    refine ⟨d+m,?_⟩
    intro I p q e h u y z a
    obtain ⟨P,⟨g,w,r,rfl⟩,t⟩ := f e (by omega) a
    have k := ((y g w r).union (z g w r)).union (b (e:=e) (by omega) y z a)
    apply AtMost.increase (k.weaken ?_) (by simp only [List.length_cons];grind)
    rintro i ⟨j',s,v⟩
    rcases List.mem_cons.mp s with rfl|v'
    · exact .inl (v.imp (t _) (t _))
    · exact .inr ⟨_,v',v⟩

theorem price [IsCharP F 0] (cl : T3Fiber.Closed F) (big : Large F) :
    ∃ d m : Nat, ∀ {I : Type} {p q : I → Pt F} {e h}, d≤e → Tight p e h → Tight q e h →
      ∀ A B U V P Q : Pt F,
        AtMost (fun i => Gate A B P Q ∧
          T4.unlimited (cross A B U V P Q (p i) (q i))) (m*h) := by
  obtain ⟨l,t⟩ := menu cl big
  obtain ⟨d,b⟩ := menuBound (F:=F) l
  refine ⟨d,2*l.length,?_⟩
  intro I p q e h j y z A B U V P Q
  exact (b j y z (combo A B U V P Q)).weaken (fun i v => t (board A B U V P Q (p i) (q i)) v)

theorem crossCount (cl : T3Fiber.Closed F) (inf : Unbounded F) :
    ∃ d m : Nat, ∀ A B U V P Q p q : Pt F,
      Cap (cross A B U V P Q p q) m ∧
      (¬Broad (cross A B U V P Q p q) → Within (cross A B U V P Q p q) d) := by
  obtain ⟨d,u⟩ := (commonAll cl inf).within inf
  obtain ⟨m,v⟩ := (commonAll cl inf).cap cl inf
  exact ⟨d,m,fun A B U V P Q p q =>
    ⟨v (board A B U V P Q p q),u (board A B U V P Q p q)⟩⟩

end UnitCircleNetwork.B3
#print axioms UnitCircleNetwork.B3.price
#print axioms UnitCircleNetwork.B3.crossCount
