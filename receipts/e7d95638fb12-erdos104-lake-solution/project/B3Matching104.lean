import B3Menu104

namespace UnitCircleNetwork.B3
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired T4 T4.QE T4.QE.Velocity
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c d : Pt F}
  {X Y Z R A B U V P Q : Pt F} {x y t u : F}

theorem centerFree [IsCharP F 0] (ec : Chords.on p c) (fp : ¬Dep k 0 p.1)
    (gu : ¬Dep (frame k p) 0 (p.1-c.1)) : PlaneFree k c := by
  let K := frame k p
  let u := p.1-c.1
  obtain ⟨D,h,j,r,s⟩ := Extension.preserving charZero (B:=K) frame.incl relativeInv
    frame.fst fp gu
  obtain ⟨E,e,g⟩ := Extension.variation charZero K _ gu
  have a := congrArg D.d ec
  have b := congrArg E.d ec
  rw [D.mul,r,D.sub,D.one] at a
  rw [E.mul,g,E.sub,e frame.snd,E.one] at b
  rw [D.sub,s] at r
  rw [E.sub,e frame.fst] at g
  unfold Chords.on at ec
  apply twoFree h (show Kills k E from fun t => e (frame.incl t))
  intro w
  have nz : D.d p.2≠0 := by grind
  have inv := Field.mul_inv_cancel nz
  have eq : u*u=(0-1)*(D.d p.2)⁻¹ := by unfold u;grind
  apply gu
  apply (Gen.coeff (k:=K) (x:=0) (y:=u) ?_).dep
  apply Sweep.inFrameSquare
  rw [eq]
  exact K.mul (K.sub K.zero K.one) ((j frame.snd).inv nz)

theorem locked [IsCharP F 0] (ec : Chords.on p c) (ed : Chords.on q d)
    (fre : ¬ Dep (fieldPair k p q) 0 (p.1-c.1))
    (mov : ¬ Dep (fieldPair k p q) 0 (q.1-d.1))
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

    exact mov (Gen.coeff (K.sub frame.fst x)).dep
  exact ⟨bad _ (.inl rfl) frame.fst,bad _ (.inr rfl) frame.snd⟩

theorem reverseField : InBase (fieldPair k p q) (fieldPair k q p) :=
  closure.join (pairSimple (closure.join
    (pairSimple (incTrans frame.incl frame.incl) relativeInv frame.fst frame.snd))
    relativeInv (frame.incl frame.fst) (frame.incl frame.snd))

end UnitCircleNetwork.B3

namespace UnitCircleNetwork.B3
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired T4 T4.QE T4.QE.Velocity
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c d : Pt F}
  {X Y Z R A B U V P Q : Pt F} {x y t u : F}

theorem firstFull [IsCharP F 0] {S T : Pt F}
    (a : Ground k A) (b : Ground k B) (u : Ground k U)
    (v : Ground k V) (l : Ground k P) (r : Ground k Q)
    (h : Step A B X Y) (j : Step U V Y Z) (w : Route P Q X R)
    (e : Across Z R c d) (ec : Chords.on p c) (ed : Chords.on q d)
    (fp : ¬Dep k 0 p.1) (fre : ¬Dep (fieldPair k p q) 0 (p.1-c.1))
    (mov : ¬Dep (fieldPair k p q) 0 (q.1-d.1))
    (m : Ground k S) (g : Route p q S T) (t : PlaneFree k T) : PlaneFree k p := by
  have fc := centerFree ec fp (k:=k) (fun x => fre (closure.mono frame.incl x))
  have hx : Jets.Over (hull k (xy X)) X := Marked.pairOver
  have hy := h.1.over (a.up hull.left) (b.up hull.left) hx
  have hz := j.1.over (u.up hull.left) (v.up hull.left) hy
  have hr := w.over (l.up hull.left) (r.up hull.left) hx
  have cc := hz.center hr e.left
  have dd := hz.center hr e.right
  have ff : Marked.Full k (xy c++[]) := Marked.Plane.full
    (fc.weaken (hull.inc closure.incl relativeInv (by intro z o;contradiction)))
    (Marked.Fresh.full trivial)
  rw [List.append_nil] at ff
  have gd : Ground (frame k c) d :=
    ⟨noRoom ff (pack cc) dd.1 (by simp [xy]),noRoom ff (pack cc) dd.2 (by simp [xy])⟩
  have mq := locked ec ed fre mov gd
  have mt := g.over (show Ground (frame k p) p from ⟨frame.fst,frame.snd⟩)
    mq (m.up frame.incl).mem
  exact Marked.Plane.depPair t ⟨mt.1.flatten,mt.2.flatten⟩

theorem matching [IsCharP F 0] {S T : Pt F} (cl : T3Fiber.Closed F)
    (a : Ground k A) (b : Ground k B) (u : Ground k U)
    (v : Ground k V) (l : Ground k P) (r : Ground k Q)
    (gate : Gate A B P Q) (m : Ground k S) (g : Route p q S T)
    (h : Track A B U V X Z) (w : Turn P Q X R)
    (e : Across Z R c d) (ec : Chords.on p c) (ed : Chords.on q d)
    (fp : ¬Dep k 0 p.1) (fq : ¬Dep k 0 q.1)
    (fre : ¬Dep (fieldPair k p q) 0 (p.1-c.1))
    (mov : ¬Dep (fieldPair k p q) 0 (q.1-d.1))
    (t : PlaneFree k T) : False := by
  obtain ⟨Y,h,j⟩ := h.path
  have p' := firstFull a b u v l r h j w.1.1 e ec ed fp fre mov m g t
  have q' := firstFull a b u v l r h j w.1.1
    ⟨e.right,e.left,Ne.symm e.apart⟩ ed ec fq
    (fun x => mov (closure.mono reverseField x)) (fun x => fre (closure.mono reverseField x))
    m g.swap t
  exact blocked cl a b u v l r gate h j w.1.1 e ec ed p' q' fre

end UnitCircleNetwork.B3
#print axioms UnitCircleNetwork.B3.matching

namespace UnitCircleNetwork.B3
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber
  T4 T4.QE T4.QE.Packets T4.Atoms
variable {F I J : Type} [Field F] {k : Chords.Base F}
  {A B U V P Q p q X Y Z R c d : I → Pt F} {S : Algebra I F}

abbrev Seven := Fin 7 × Bool
abbrev Nine := Seven ⊕ Bool × Bool
abbrev Book := Nine ⊕ Fin 6 × Bool
abbrev Reply := QE.Witness Seven Unit × QE.Witness Nine Unit × QE.Witness Seven Bool

def roster (v : Book → F) : Nine → F := fun i => v (.inl i)
def staff (v : Book → F) : Seven → F := fun i => v (.inl (.inl i))
def role (v : Book → F) (i : Fin 7) := (staff v (i,true),staff v (i,false))
def tailPt (v : Book → F) (i : Bool) :=
  (roster v (.inr (i,true)),roster v (.inr (i,false)))
def loose (v : Book → F) (i : Fin 6) := (v (.inr (i,true)),v (.inr (i,false)))

def asks (A B U V P Q W p q X Z R c d T : Pt F) :=
  Gate A B P Q ∧ Route p q W T ∧ Track A B U V X Z ∧ Turn P Q X R ∧
    Across Z R c d ∧ Chords.on p c ∧ Chords.on q d

def job (v : Book → F) := asks
  (role v 0) (role v 1) (role v 2) (role v 3) (role v 4) (role v 5) (role v 6)
  (tailPt v true) (tailPt v false) (loose v 0) (loose v 1) (loose v 2)
  (loose v 3) (loose v 4) (loose v 5)

def names (w : QE.Witness I Unit) (a : I → F) (x : F) := Vanishes a (fun _ => x) w
def answer (w : Reply) (v : Book → F) :=
  names w.1 (staff v) (tailPt v true).1 ∨ names w.1 (staff v) (tailPt v false).1 ∨
  names w.2.1 (roster v) (loose v 3).1 ∨ names w.2.1 (roster v) (loose v 4).1 ∨
  Vanishes (staff v) (Blocks.plane (loose v 5)) w.2.2

theorem jobTest (cl : T3Fiber.Closed F) (inf : Unbounded F) : Test (job (F:=F)) := by
  intro I S a h
  have x : ∀ i, Point S (fun z => role (a z) i) :=
    fun i => ⟨h (.inl (.inl (i,true))),h (.inl (.inl (i,false)))⟩
  have y : ∀ i, Point S (fun z => tailPt (a z) i) :=
    fun i => ⟨h (.inl (.inr (i,true))),h (.inl (.inr (i,false)))⟩
  have z : ∀ i, Point S (fun u => loose (a u) i) :=
    fun i => ⟨h (.inr (i,true)),h (.inr (i,false))⟩
  exact (gateFormula (x 0) (x 1) (x 4) (x 5)).both
    ((routeFormula cl inf (y true) (y false) (x 6) (z 5)).both
    ((trackFormula cl inf (x 0) (x 1) (x 2) (x 3) (z 0) (z 1)).both
    ((turnFormula cl inf (x 4) (x 5) (z 0) (z 2)).both
    ((acrossFormula (z 1) (z 2) (z 3) (z 4)).both
    ((circle (y true) (z 3)).both (circle (y false) (z 4)))))))

theorem nameTest (cl : T3Fiber.Closed F) (inf : Unbounded F)
    {a : I → J → F} {x : I → F} (w : QE.Witness J Unit)
    (u : ∀ i, S.mem (fun z => a z i)) (v : S.mem x) :
    Formula S (fun i => names w (a i) (x i)) :=
  witnessFormula (v:=fun z _ => x z) cl inf w u (fun _ => v)

theorem answerTest (cl : T3Fiber.Closed F) (inf : Unbounded F) (w : Reply) :
    Test (answer (F:=F) w) := by
  intro I S a h
  have m : ∀ i, S.mem (fun z => staff (a z) i) := fun i => h (.inl (.inl i))
  have n : ∀ i, S.mem (fun z => roster (a z) i) := fun i => h (.inl i)
  have g : ∀ i, S.mem (fun z => Blocks.plane (loose (a z) 5) i) := by
    intro i; cases i
    · exact h (.inr (5,false))
    · exact h (.inr (5,true))
  exact (nameTest cl inf w.1 m (h (.inl (.inr (true,true))))).either
    ((nameTest cl inf w.1 m (h (.inl (.inr (false,true))))).either
    ((nameTest cl inf w.2.1 n (h (.inr (3,true)))).either
    ((nameTest cl inf w.2.1 n (h (.inr (4,true)))).either
      (witnessFormula cl inf w.2.2 m g))))

theorem noName {a : I → F} {x : F} (inf : Unbounded F)
    (h : ∀ w, ¬names w a x) : ¬ Dep (coeffs a) 0 x := by
  intro g
  obtain ⟨e,t⟩ := written (a:=a) (v:=fun _ : Unit => x) (j:=()) inf
    (incTrans lineCoeffs closure.incl) (closure _).zero g
  exact h e t

end UnitCircleNetwork.B3

namespace UnitCircleNetwork.B3
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber
  T4 T4.QE T4.QE.Packets T4.Atoms
variable {F I J : Type} [Field F] {k : Chords.Base F}
  {A B U V P Q p q X Y Z R c d : I → Pt F} {S : Algebra I F}

open T4.QE.Velocity

theorem moreNames (v : Book → F) :
    InBase (fieldPair (coeffs (staff v)) (tailPt v true) (tailPt v false))
      (closure (coeffs (roster v))) := by
  have m : InBase (coeffs (staff v)) (coeffs (roster v)) :=
    coeffs.inc (fun i => coeffs.input (roster v) (.inl i))
  have t : ∀ i, Ground (closure (coeffs (roster v))) (tailPt v i) := fun i =>
    ⟨closure.incl (coeffs.input (roster v) (.inr (i,true))),
      closure.incl (coeffs.input (roster v) (.inr (i,false)))⟩
  intro z h
  exact closure.join (pairSimple (closure.join (pairSimple
    (incTrans m closure.incl) relativeInv (t true).1 (t true).2))
    relativeInv (t false).1 (t false).2) h

theorem direction {x y : F} {k K : Chords.Base F}
    (i : InBase k (closure K)) (m : k.mem x) (n : ¬ Dep K 0 y) :
    ¬ Dep k 0 (x-y) := by
  intro t
  have e := (closure K).sub (i m) (closure.join i t)
  rw [show x-(x-y)=y by grind] at e
  exact n e

theorem response [IsCharP F 0] (cl : T3Fiber.Closed F) (inf : Unbounded F)
    (v : Book → F) (h : job v) : ∃ w, answer w v := by
  apply Classical.byContradiction
  intro no
  let blank : QE.Witness Seven Unit := ((),.zero)
  let alt : QE.Witness Nine Unit := ((),.zero)
  let base : QE.Witness Seven Bool := (true,.zero)
  have i : ∀ j, Ground (coeffs (staff v)) (role v j) := fun j =>
    ⟨coeffs.input (staff v) (j,true),coeffs.input (staff v) (j,false)⟩
  obtain ⟨u,g,m,w,t,x,y⟩ := h
  apply matching cl (i 0) (i 1) (i 2) (i 3) (i 4) (i 5) u (i 6) g m w t x y
  · exact noName inf (fun j a => no ⟨(j,alt,base),.inl a⟩)
  · exact noName inf (fun j a => no ⟨(j,alt,base),.inr (.inl a)⟩)
  · apply direction (moreNames v) (frame.incl frame.fst)
    exact noName inf (fun j a => no ⟨(blank,j,base),.inr (.inr (.inl a))⟩)
  · apply direction (moreNames v) frame.fst
    exact noName inf (fun j a => no ⟨(blank,j,base),.inr (.inr (.inr (.inl a)))⟩)
  · exact bothPlane inf (fun j a => no ⟨(blank,alt,j),.inr (.inr (.inr (.inr a)))⟩)

theorem fixedReplies [IsCharP F 0] (cl : T3Fiber.Closed F) (big : Large F) :
    ∃ l : List Reply, ∀ v : Book → F, job v → ∃ w, w∈l ∧ answer w v := by
  have a : Exhaust Seven := (Exhaust.fin 7).prod boolEx
  have b : Exhaust Nine := a.sum (boolEx.prod boolEx)
  have c : Exhaust Book := b.sum sixEx
  have e : Exhaust Unit := ⟨[()],by simp⟩
  exact (jobTest cl big.infinite).cover (answerTest cl big.infinite) c cl big
    ((countedWitness a e).prod ((countedWitness b e).prod (countedWitness a boolEx)))
    (response cl big.infinite)

end UnitCircleNetwork.B3
#print axioms UnitCircleNetwork.B3.fixedReplies

namespace UnitCircleNetwork.B3
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber
  T4 T4.QE T4.QE.Packets T4.Atoms
variable {F I J : Type} [Field F] {k : Chords.Base F}
  {A B U V P Q p q X Y Z R c d : I → Pt F} {S : Algebra I F}

theorem bindCurves {P Q : Pt F → Prop} {m n : Nat}
    (inf : Unbounded F) (a : Within P m) (b : Within Q n) :
    Within (fun x => P x ∨ Q x) (m+n) := by
  obtain ⟨f,g,h,t⟩ := a
  obtain ⟨r,u,v,w⟩ := b
  exact ⟨_,g.mul u,jointNz inf g u h v,fun x y =>
    y.elim (fun j => by rw [t x j];grind) (fun j => by rw [w x j];grind)⟩

theorem scalarPrices (f : Reply → QE.Witness I Unit) (l : List Reply) :
    ∃ m, ∀ a : I → F, AtMost (fun x => ∃ j, j∈l ∧ names (f j) a x) m := by
  induction l with
  | nil => exact ⟨0,fun _ => emptyBound (by simp)⟩
  | cons j l ih =>
    obtain ⟨m,b⟩ := ih
    obtain ⟨n,t⟩ := Blocks.scalarBound (F:=F) (f j)
    refine ⟨n+m,fun a => ((t n (Nat.le_refl _) a).union (b a)).weaken ?_⟩
    rintro x ⟨w,i,h⟩
    rcases List.mem_cons.mp i with rfl|e
    · exact .inl h
    · exact .inr ⟨w,e,h⟩

theorem planePrices (inf : Unbounded F) (l : List Reply) :
    ∃ m, ∀ a : Seven → F,
      Within (fun t => ∃ j, j∈l ∧ Vanishes a (Blocks.plane t) j.2.2) m := by
  induction l with
  | nil => exact ⟨0,fun _ => ⟨_,.const 1,⟨(0,0),by grind⟩,by simp⟩⟩
  | cons j l ih =>
    obtain ⟨m,b⟩ := ih
    obtain ⟨n,t⟩ := Blocks.planeTest (F:=F) j.2.2
    refine ⟨n+m,?_⟩
    intro a
    obtain ⟨P,⟨g,w,r,rfl⟩,u⟩ := t n (Nat.le_refl _) a
    have z : Within (fun x => Vanishes a (Blocks.plane x) j.2.2) n := ⟨_,w,r,u⟩
    obtain ⟨_,p,q,h⟩ := bindCurves inf z (b a)
    refine ⟨_,p,q,?_⟩
    rintro x ⟨j',i,e⟩
    apply h
    rcases List.mem_cons.mp i with rfl|v
    · exact .inl e
    · exact .inr ⟨j',v,e⟩

def batch (A B U V P Q W : Pt F) (i : Seven) : F :=
  Blocks.plane (if i.1=0 then A else if i.1=1 then B else if i.1=2 then U
    else if i.1=3 then V else if i.1=4 then P else if i.1=5 then Q else W) i.2
def next (a : Seven → F) (p q : Pt F) : Nine → F :=
  cat a (fun i => Blocks.plane (if i.1 then p else q) i.2)
def sheet (a : Nine → F) (X Z R c d T : Pt F) : Book → F :=
  cat a (combo X Z R c d T)

def Certificate (F : Type) [Field F] (n m e : Nat) :=
  ∀ A B U V P Q W : Pt F, ∃ (L : F → Prop) (D : Pt F → Prop),
    AtMost L n ∧ Within D e ∧
      ∀ p q : Pt F, ∃ E : F → Prop, AtMost E m ∧ ∀ X Z R c d T : Pt F,
        asks A B U V P Q W p q X Z R c d T →
          L p.1 ∨ L q.1 ∨ E c.1 ∨ E d.1 ∨ D T

theorem certificate [IsCharP F 0] (cl : T3Fiber.Closed F) (big : Large F) :
    ∃ n m e, Certificate F n m e := by
  obtain ⟨l,z⟩ := fixedReplies cl big
  obtain ⟨n,f⟩ := scalarPrices (F:=F) (fun j => j.1) l
  obtain ⟨m,g⟩ := scalarPrices (F:=F) (fun j => j.2.1) l
  obtain ⟨e,u⟩ := planePrices big.infinite l
  refine ⟨n,m,e,?_⟩
  intro A B U V P Q W
  let s := batch A B U V P Q W
  refine ⟨_,_,f s,u s,?_⟩
  intro p q
  let b := next s p q
  refine ⟨_,g b,?_⟩
  intro X Z R c d T h
  obtain ⟨j,i,t⟩ := z (sheet b X Z R c d T) h
  rcases t with t|t|t|t|t
  · exact .inl ⟨j,i,t⟩
  · exact .inr (.inl ⟨j,i,t⟩)
  · exact .inr (.inr (.inl ⟨j,i,t⟩))
  · exact .inr (.inr (.inr (.inl ⟨j,i,t⟩)))
  · exact .inr (.inr (.inr (.inr ⟨j,i,t⟩)))

end UnitCircleNetwork.B3
#print axioms UnitCircleNetwork.B3.certificate
