import B3Join104

namespace UnitCircleNetwork.B3
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber
  T4 T4.QE T4.QE.Packets T4.Atoms Cutting
variable {F X Y Z : Type} [Field F] {S : RealSlice F} {H : X → Y → Z → Prop}
  {R R' : Realization F H} {n e h k m l : Nat}
  {p q : X → Pt F} {u : Y → Pt F}

def thin (p q : X → Pt F) (x : X × X) :=
  (p x.2).2=(p x.1).2 ∨ (p x.2).2=(q x.1).2 ∨ (p x.1).2=(q x.2).2

def twin (p q : X → Pt F) (i j : X) :=
  (p i).2=(p j).2 ∨ (p i).2=(q j).2

def both (p q : X → Pt F) (x y : X × X) :=
  twin p q x.1 y.1 ∧ twin p q x.2 y.2

def dense (p q : X → Pt F) (x y : X × X) :=
  both p q x y ∨ both p q y x ∨ thin p q x ∧ thin p q y

private theorem single {I J : Type} (f : I → J) (inj : Function.Injective f) (a : J) :
    AtMost (fun i => f i = a) 1 :=
  AtMost.byCode (fun _ => 0) (fun _ _ e t _ => inj (e.trans t.symm))

private theorem prodBound {I J : Type} {P : I → Prop} {Q : J → Prop}
    (b : AtMost P n) (c : AtMost Q m) :
    AtMost (fun w : I × J => P w.1 ∧ Q w.2) (n*m) :=
  rows (Q:=fun _ y => Q y) b (fun _ _ => c)

theorem denseSize (a : Table R S n) (b : Table R' S n) :
    AtMost (incidences (dense R.p R'.p)) (17*n^2) := by
  have s (x : X) := single (fun i => (R.p i).2) (a.sep.p false) (R.p x).2
  have t (x : X) := single (fun i => (R'.p i).2) (b.sep.p false) (R.p x).2
  have r (x : X) := single (fun i => (R.p i).2) (a.sep.p false) (R'.p x).2
  have al := Pairing.cap a.xs (fun _ => True)
  have all := Pairing.capRows al (fun _ : X × X => True) (fun _ => al)
  have u : AtMost (thin R.p R'.p) (n*3) := by
    apply Pairing.capRows al
    intro i
    exact ((s i).union ((r i).union (t i))).weaken (fun j h =>
      h.imp id (fun v => v.imp id Eq.symm))
  have v (i : X) : AtMost (twin R.p R'.p i) 2 :=
    ((s i).union (t i)).weaken (fun _ h => h.imp Eq.symm Eq.symm)
  have w : AtMost (incidences (both R.p R'.p)) (n*n*(2*2)) :=
    Pairing.capRows all _ (fun i => prodBound (v i.1) (v i.2))
  have w' : AtMost (fun x : (X×X)×(X×X) => both R.p R'.p x.2 x.1) (n*n*(2*2)) :=
    AtMost.pull Prod.swap (fun _ _ e => by simpa using congrArg Prod.swap e) (fun _ t => t) w
  exact (w.union (w'.union (prodBound u u))).increase (by grind)

theorem recover [IsCharP F 0] (cl : T3Fiber.Closed F) (big : Large F)
    {i j : X × X}
    (a : Proper (p i.1) (q i.1)) (b : Proper (p i.2) (q i.2))
    (c : Proper (p j.1) (q j.1)) (d : Proper (p j.2) (q j.2))
    (t : Broad (cross (p i.1) (q i.1) (p i.2) (q i.2) (p j.1) (q j.1) (p j.2) (q j.2)))
    (u : ¬ thin p q i) : both p q i j := by
  let pts := [p i.1,q i.1,p i.2,q i.2,p j.1,q j.1,p j.2,q j.2]
  let l := pts.flatMap xy
  let B := byList l
  have eg (x : Pt F) (e : x ∈ pts) : Ground B x :=
    ⟨listIn _ (List.mem_flatMap.mpr ⟨x,e,by simp [xy]⟩),
     listIn _ (List.mem_flatMap.mpr ⟨x,e,by simp [xy]⟩)⟩
  have a1 := eg (p i.1) (by simp [pts])
  have a2 := eg (q i.1) (by simp [pts])
  have b1 := eg (p i.2) (by simp [pts])
  have b2 := eg (q i.2) (by simp [pts])
  have c1 := eg (p j.1) (by simp [pts])
  have c2 := eg (q j.1) (by simp [pts])
  have d1 := eg (p j.2) (by simp [pts])
  have d2 := eg (q j.2) (by simp [pts])
  obtain ⟨x,⟨z,e,f⟩,h⟩ := t.full (available big l) (Fresh.full (l:=[]) trivial)
  have pf : PlaneFree B x := (fullPlane h).weaken span.base
  have rg := e.path.free a1 a2 b1 b2 pf
  exact ⟨lineRecovery cl e.path f.path pf a1 a2 b1 b2 c1 c2 d1 d2 a.1 a.2
      (fun eq => u (.inl eq)) (fun eq => u (.inr (.inl eq))) b.2 c.1 c.2,
    lineRecovery cl e.path.flip f.path.flip rg b1 b2 a1 a2 d1 d2 c1 c2 b.1 b.2
      (fun eq => u (.inl eq.symm)) (fun eq => u (.inr (.inr eq))) a.2 d.1 d.2⟩

abbrev Board (F : Type) := Pair F × Pair F

def need (w : Board F × Pair F) :=
  Proper w.1.1.1 w.1.1.2 ∧ Proper w.1.2.1 w.1.2.2 ∧
  Track w.1.1.1 w.1.1.2 w.1.2.1 w.1.2.2 w.2.1 w.2.2

def row (p q : X → Pt F) (x : X×X) : Board F := ((p x.1,q x.1),(p x.2,q x.2))
def col (u : Y → Pt F) (y : Y×Y) : Pair F := (u y.1,u y.2)

theorem controlled [IsCharP F 0] (D : Grid.Split S) (inf : Unbounded F) :
    Control (need (F:=F)) := by
  apply control D
  let C := Cutting.algebra (Board F) (Pair F) F
  have arg (x : Board F → Pt F) : Point C (fun i => x i.1) :=
    ⟨Cutting.left (fun w => (x w).1),Cutting.left (fun w => (x w).2)⟩
  have a := arg fun w => w.1.1
  have b := arg fun w => w.1.2
  have u := arg fun w => w.2.1
  have v := arg fun w => w.2.2
  exact ((eqn a.1 b.1).neg.both (eqn a.2 b.2).neg).both
    (((eqn u.1 v.1).neg.both (eqn u.2 v.2).neg).both
      (trackFormula D.closed inf a b u v
      (X:=fun i => i.2.1) (Z:=fun i => i.2.2)
      ⟨Cutting.right (fun x : Pair F => x.1.1),Cutting.right (fun x : Pair F => x.1.2)⟩
      ⟨Cutting.right (fun x : Pair F => x.2.1),Cutting.right (fun x : Pair F => x.2.2)⟩))

theorem trackBound (A B U V X : Pt F) : AtMost (Track A B U V X) 16 := by
  let D := fun y z => Route U V y z
  exact ((Route.bound A B X).proj (Q:=D) (fun t _ => Route.bound U V t)).weaken
    (by rintro z ⟨y,h,j⟩; exact ⟨_,h.1.1,j.1.2⟩)

def costSet (p q : X → Pt F) (u : Y → Pt F) (i j : X × X) (w : Y × Y) :=
  need (row p q i,col u w) ∧ need (row p q j,col u w)

private theorem costCount (iu : Function.Injective u)
    {i j : X × X}
    (proj : AtMost (fun y => ∃ t, costSet p q u i j (y,t)) h) :
    AtMost (costSet p q u i j) (16*h) := by
  rw [Nat.mul_comm]
  apply (rows (Q:=fun y t => costSet p q u i j (y,t)) proj ?_).weaken
  · exact fun w b => ⟨⟨_,b⟩,b⟩
  intro y _
  exact AtMost.pull _ iu (fun _ h => h.1.2.2) (trackBound (p i.1) (q i.1) (p i.2) (q i.2) (u y))

theorem medium [IsCharP F 0] (cl : T3Fiber.Closed F) (big : Large F)
    (d : Nat) (c : ∀ A B U V P Q p q : Pt F, ¬Broad (cross A B U V P Q p q) →
      Within (cross A B U V P Q p q) d)
    (iu : Function.Injective u) (small : Tight u d h)
    {i j : X × X} (z : ¬dense p q i j) :
    AtMost (costSet p q u i j) (16*h) := by
  apply costCount iu
  let C := cross (p i.1) (q i.1) (p i.2) (q i.2) (p j.1) (q j.1) (p j.2) (q j.2)
  by_cases b : Broad C
  · apply AtMost.of_list
    intro l _ v
    cases l with
    | nil => simp
    | cons y l =>
      obtain ⟨t,⟨a,a',_⟩,d,d',_⟩ := v y (by simp)
      have r : Broad (cross (p j.1) (q j.1) (p j.2) (q j.2)
          (p i.1) (q i.1) (p i.2) (q i.2)) := by
        refine Eq.mp (congrArg Broad ?_) b
        funext x; apply propext
        exact ⟨by rintro ⟨t,f,g⟩; exact ⟨t,g,f⟩,by rintro ⟨t,f,g⟩; exact ⟨t,g,f⟩⟩
      apply False.elim
      apply z
      by_cases u : thin p q i
      · by_cases w : thin p q j
        · exact .inr (.inr ⟨u,w⟩)
        · exact .inr (.inl (recover cl big d d' a a' r w))
      · exact .inl (recover cl big a a' d d' b u)
  obtain ⟨f,a,r,w⟩ := c (p i.1) (q i.1) (p i.2) (q i.2) (p j.1) (q j.1) (p j.2) (q j.2) b
  exact (small f a r).weaken (by
    rintro y ⟨t,s,z⟩
    exact w _ ⟨_,s.2.2,z.2.2⟩)

theorem low [IsCharP F 0] (D : Grid.Split S) (big : Large F) :
    ∃ d : Nat, ∀ A v : Nat, 0<v → ∃ s B : Nat, 0<s ∧
      ∀ {X Y Z : Type} {H : X → Y → Z → Prop} {R R' : Realization F H} {n h : Nat},
        Pairing S n R R' → 0<h → (h^2)^v*n ≤ A^v*n^v →
        Tight R.q d h → (∀ P, Occ.Narrow H R.r d P → AtMost P h) → Cost H n s B := by
  obtain ⟨d,_,cw⟩ := crossCount D.closed big.infinite
  obtain ⟨N,m,e,c⟩ := certificate D.closed big
  refine ⟨d+(2*N+e),?_⟩
  intro A v pv
  let M := 2*m+17
  obtain ⟨s,B,ps,t⟩ := (controlled D big.infinite).actualTransfer M A v pv
  refine ⟨s,B,ps,?_⟩
  intro X Y Z H R R' n h g hp cap tx sparse
  obtain ⟨a⟩ := g.a.xs
  obtain ⟨b⟩ := g.a.ys
  obtain ⟨r⟩ := g.a.zs
  have ge : 17 ≤ M := by unfold M; omega
  have hi : 17 ≤ M*h := Nat.le_trans ge (by simpa using Nat.mul_le_mul_left M hp)
  have sx : Function.Injective R.q := g.a.sep.inj.2.1
  have td : Tight R.q d h := fun f p z => tx f (upPlane p (Nat.le_add_right _ _)) z
  have sh : ∀ P, Occ.Narrow H R.r (2*N+e) P → AtMost P h :=
    fun P z => sparse P fun y => (z y).increase (Nat.le_add_left _ _)
  refine t (row R.p R'.p) (col R.q) (bad H m) (dense R.p R'.p)
    a b r g.a.lat g.a.pos hp cap ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j y w z l o
    exact ⟨g.proper l,g.proper o,_,g.turn l,g.turn o⟩
  · exact (g.badSize big.infinite c hp sh).increase (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by omega)))
  · exact (denseSize g.a g.b).increase (Nat.mul_le_mul_right _ hi)
  · intro i j _ u
    exact (Classical.byContradiction u).increase (by unfold M; omega)
  · intro i j _ z
    exact (medium D.closed big d (fun _ _ _ _ _ _ _ _ => (cw _ _ _ _ _ _ _ _).2)
      sx td z).increase (Nat.mul_le_mul_right _ (by omega))
  · intro i j _ _
    have q : AtMost (fun y => ∃ t, costSet R.p R'.p R.q i j (y,t)) n :=
      Pairing.cap g.a.ys _
    exact (costCount sx q).increase (Nat.mul_le_mul_right _ (by omega))

end UnitCircleNetwork.B3
