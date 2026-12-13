import B3Line104
/- The first step has no constant abscissa and is not on any
prescribed circle in the residue at a rival private line, except
potentially at the midpoint of the original two ordinates. -/
namespace UnitCircleNetwork.B3
open Lean.Grind Chords Chords.Jets E104Extension
variable {F : Type} [Field F] {G H : Pred (F × F)} {k : Base F}
  {p q r z w a b x y s t : F} {X Y Z U V A B C D : Pt F}
  {K : E104Discr.Slice F}

structure Residue (A B : Pt F) (z b : F) (U : Pt F) : Prop where
  left : ∃ x y, Rad (z-A.1) (b-A.2) x ∧ Rad (z-B.1) (b-B.2) y ∧
    2*U.1=A.1+B.1+x+y
  right : ∃ x y, Rad (b-A.2) (z-A.1) x ∧ Rad (b-B.2) (z-B.1) y ∧
    2*U.2=A.2+B.2-x-y

theorem Residue.swap (w : Residue A B z b U) : Residue B A z b U := by
  obtain ⟨x,y,m,n,s⟩ := w.left
  obtain ⟨r,t,q,v,p⟩ := w.right
  exact ⟨⟨y,x,n,m,by grind⟩,⟨t,r,v,q,by grind⟩⟩

theorem Line.residue [IsCharP F 0] (g : Line G k X b) (cl : T3Fiber.Closed F)
    (a : Ground k A) (m : Ground k B)
    (d : b≠A.2) (e : b≠B.2) (h : Route A B X Y) :
    ∃ U, MapPt G Y U ∧ Residue A B X.1 b U := by
  obtain ⟨C,D,h⟩ := h
  obtain ⟨x,i,s⟩ := (radX h.1).reg g.toRed g.max cl
    (g.sub g.left (g.fix a.1)) (g.sub g.right (g.fix a.2)) (by grind)
  obtain ⟨y,j,t⟩ := (radX h.2.1).reg g.toRed g.max cl
    (g.sub g.left (g.fix m.1)) (g.sub g.right (g.fix m.2)) (by grind)
  obtain ⟨r,u,p⟩ := (radY h.1).reg g.toRed g.max cl
    (g.sub g.right (g.fix a.2)) (g.sub g.left (g.fix a.1))
    (by have := outsideX g.free a.1;grind)
  obtain ⟨v,w,q⟩ := (radY h.2.1).reg g.toRed g.max cl
    (g.sub g.right (g.fix m.2)) (g.sub g.left (g.fix m.1))
    (by have := outsideX g.free m.1;grind)
  have l := g.add (g.add (g.add (g.fix a.1) (g.fix m.1)) i) j
  have k := g.sub (g.sub (g.add (g.fix a.2) (g.fix m.2)) u) w
  rw [←h.sumX] at l
  rw [←h.sumY] at k
  exact ⟨(_, _),⟨g.half g.max l,g.half g.max k⟩,⟨⟨_,_,s,t,by simp only;grind⟩,
    ⟨_,_,p,q,by simp only;grind⟩⟩⟩

theorem Residue.probe [IsCharP F 0] (w : Residue A B z b U)
    (cl : T3Fiber.Closed F) (tr : ¬Dep k 0 z) (a : Ground k A) (m : Ground k B)
    (u : Ground k V) (j : k.mem b) (l : A.1≠B.1) (d : b≠A.2) (e : b≠B.2)
    (bad : U.1=V.1 ∨ (U.1-V.1)*(U.2-V.2)=4) :
    Rad (A.1-B.1) (b-B.2) (2*V.1-A.1-B.1) := by
  obtain ⟨G,g,p,f,i⟩ := specialize tr A.1
  obtain ⟨x,y,m₁,m₂,s⟩ := w.left
  have z₀ := g.sub i (f a.1)
  rw [show A.1-A.1=0 by grind] at z₀
  obtain ⟨c,h,n⟩ := m₁.reg g p cl z₀ (f (k.sub j a.2)) (by grind)
  obtain ⟨t,v,q⟩ := m₂.reg g p cl (g.sub i (f m.1)) (f (k.sub j m.2)) (by grind)
  have zc : c=0 := by unfold Rad at n;grind
  subst c
  have r := g.add (g.add (g.add (f a.1) (f m.1)) h) v
  rw [←s] at r
  have a₀ := g.half p r
  have eq : (A.1+B.1+0+t)/2=V.1 := by
    rcases bad with k'|k'
    · rw [k'] at a₀;exact g.unique a₀ (f u.1)
    apply Classical.byContradiction
    intro ne
    obtain ⟨l₁,l₂,j₁,j₂,o⟩ := w.right
    obtain ⟨_,t',_⟩ := j₂.reg g p cl (f (k.sub j m.2)) (g.sub i (f m.1)) (by grind)
    have v' := g.div p g.four (g.sub a₀ (f u.1)) (by grind)
    have ne' : U.1-V.1≠0 := by grind
    rw [show 4/(U.1-V.1)=U.2-V.2 by grind] at v'
    have t₀ := g.sub (g.sub (g.add (f a.2) (f m.2)) t') (g.mul g.two (g.add v' (f u.2)))
    rw [show A.2+B.2-l₂-2*(U.2-V.2+V.2)=l₁ by grind] at t₀
    exact j₁.nonreg g (f (k.sub j a.2)) z₀ (by grind) ⟨_,t₀⟩
  rwa [show 2*V.1-A.1-B.1=t by grind]

theorem Residue.avoid [IsCharP F 0] (w : Residue A B z b U)
    (cl : T3Fiber.Closed F) (tr : ¬Dep k 0 z) (a : Ground k A) (m : Ground k B)
    (u : Ground k V) (j : k.mem b) (l : A.1≠B.1) (d : b≠A.2) (e : b≠B.2)
    (mid : 2*b≠A.2+B.2) :
    U.1≠V.1 ∧ (U.1-V.1)*(U.2-V.2)≠4 := by
  have r : ¬ (U.1=V.1 ∨ (U.1-V.1)*(U.2-V.2)=4) := by
    intro q
    have x := w.probe cl tr a m u j l d e q
    have y := w.swap.probe cl tr m a u j l.symm e d q
    unfold Rad at x y
    have f : 4*(A.1-B.1)*(2*b-A.2-B.2)=0 := by grind
    grind
  exact ⟨fun h => r (.inl h),fun h => r (.inr h)⟩

end UnitCircleNetwork.B3
namespace UnitCircleNetwork.B3
open Lean.Grind Chords Chords.Jets E104Extension
variable {F : Type} [Field F] {G H : Pred (F × F)} {k : Base F}
  {p q r z w a b x y s t : F} {X Y Z U V A B C D : Pt F}
  {K : E104Discr.Slice F}

def Inside (K : E104Discr.Slice F) (X : Pt F) := K.mem X.1 ∧ K.mem X.2

theorem Inside.center [IsCharP F 0] (u : Inside K X) (a : Inside K A)
    (c : centers X A C) (v : K.mem (rx X A C)) : Inside K C := by
  have p := K.div (K.add (K.add v u.1) a.1) K.two
  rw [show (rx X A C+X.1+A.1)/2=C.1 by unfold rx;grind] at p
  have z := c.2.1
  unfold on at z
  have i : X.1-C.1≠0 := by grind
  have t := K.sub u.2 (K.div K.one (K.sub u.1 p))
  rw [show X.2-1/(X.1-C.1)=C.2 by grind] at t
  exact ⟨p,t⟩

theorem Inside.output [IsCharP F 0] (u : Inside K X) (a : Inside K A) (b : Inside K B)
    (e : Beam A B X Y C D) (j : K.mem (rx X A C)) (l : K.mem (rx X B D)) :
    Inside K Y := by
  have i := u.center a e.1 j
  have f := u.center b e.2.1 l
  have w := e.2.2
  rw [Inside,show Y.1=C.1+D.1-X.1 by grind,show Y.2=C.2+D.2-X.2 by grind]
  exact ⟨K.sub (K.add i.1 f.1) u.1,K.sub (K.add i.2 f.2) u.2⟩

theorem Inside.raise {L : E104Discr.Slice F} (u : Inside K X)
    (h : ∀ {x}, K.mem x → L.mem x) : Inside L X := ⟨h u.1,h u.2⟩

theorem Inside.image (u : Inside K X) (h : ∀ {x}, K.mem x → H (x,x)) :
    MapPt H X X := ⟨h u.1,h u.2⟩

theorem Stage.ground (s : Stage G k X b K) (a : Ground k A) :
    Inside K A := ⟨s.inc a.1,s.inc a.2⟩

theorem Stage.inside (s : Stage G k X b K) : Inside K X := ⟨s.left,s.right⟩

theorem Stage.advance [IsCharP F 0] (s : Stage G k X b K)
    (g : Line G k X b) (a : Ground k A) (v : Inside K Y)
    (q : centers Y A C) (t : IsUnit G (rx Y A C)) :
    ∃ L : E104Discr.Slice F, Stage G k X b L ∧
      (∀ {x}, K.mem x → L.mem x) ∧ L.mem (rx Y A C) := by
  have r := (radX q).slice (K.sub v.1 (s.inc a.1)) (K.sub v.2 (s.inc a.2))
    (by have := diffY q.2.1 q.2.2 q.1;grind)
  exact ⟨_,⟨g.toChart.extend s.smooth r t, fun v => K.base (s.inc v),
      K.base s.left,K.base s.right⟩,fun v => K.base v,K.root _⟩

theorem Line.second [IsCharP F 0] (g : Line G k X b) (cl : T3Fiber.Closed F)
    (a : Ground k A) (m : Ground k B) (u : Ground k U)
    (l : A.1≠B.1) (t : A.2≠B.2) (d : b≠A.2) (e : b≠B.2) (mid : 2*b≠A.2+B.2)
    (f : Route A B X Y) (h : centers Y U C) : IsUnit G (rx Y U C) := by
  obtain ⟨W,p,q⟩ := g.residue cl a m d e f
  obtain ⟨y,i,j⟩ := g.vertical cl a m l t f
  have ny : W.2≠U.2 := by
    have := g.unique p.2 i
    intro ne;exact j (by rw [←this,ne];exact u.2)
  have tr : ¬Dep k 0 X.1 :=
    fun s => g.free.2 (single_iff.mp (s.over hull.left ((hull k [X.2]).zero)))
  obtain ⟨nx,n⟩ := q.avoid cl tr a m u g.label l d e mid
  obtain ⟨r,v,z⟩ := (radX h).reg g.toRed g.max cl (g.sub p.1 (g.fix u.1))
    (g.sub p.2 (g.fix u.2)) (by grind)
  exact ⟨r,v,by unfold Rad at z;grind⟩

theorem Stage.both [IsCharP F 0] (s : Stage G k X b K)
    (g : Line G k X b) (a : Ground k A) (m : Ground k B)
    (v : Inside K Y) (f : Beam A B Y Z C D)
    (t : IsUnit G (rx Y A C)) (u : IsUnit G (rx Y B D)) :
    ∃ L : E104Discr.Slice F, Stage G k X b L ∧
      (∀ {x}, K.mem x → L.mem x) ∧ Inside L Z := by
  obtain ⟨J,r,i,q⟩ := s.advance g a v f.1 t
  obtain ⟨L,w,j,h⟩ := r.advance g m (v.raise i) f.2.1 u
  exact ⟨L,w,fun z => j (i z),((v.raise i).raise j).output (w.ground a)
    (w.ground m) f (j q) h⟩

end UnitCircleNetwork.B3
namespace UnitCircleNetwork.B3
open Lean.Grind Chords Chords.Jets E104Extension
variable {F : Type} [Field F] {G H : Pred (F × F)} {k : Base F}
  {p q r z w a b x y s t : F} {X Y Z U V A B C D : Pt F}
  {K : E104Discr.Slice F}
variable {P Q R S T X₁ X₂ : Pt F}

structure Away (A B P : Pt F) : Prop where
  fst : P.2≠A.2
  snd : P.2≠B.2
  mid : 2*P.2≠A.2+B.2

theorem secondFlip [IsCharP F 0] (cl : T3Fiber.Closed F)
    (x : PlaneFree k X) (a : Ground k A) (b : Ground k B) (u : Ground k U)
    (v : Ground k V) (p : Ground k P) (q : Ground k Q)
    (ab : A.1≠B.1) (ab' : A.2≠B.2) (pq : P.2≠Q.2) (o : Away A B P)
    (h : Route A B X Y) (j : Route U V Y Z) (r : centers X P C) (s : centers X Q D) :
    ∃ H, Transfer.Iso H ∧ Transfer.Max H ∧ Transfer.Fix H k ∧ MapPt H Z Z ∧
      H (rx X P C,0-rx X P C) ∧ H (rx X Q D,rx X Q D) := by
  obtain ⟨G,K,g,t⟩ := stage x p.2
  obtain ⟨C₁,D₁,f⟩ := h
  obtain ⟨L,i,_,iy⟩ := t.both g a b t.inside f (g.unit cl a o.fst f.1)
    (g.unit cl b o.snd f.2.1)
  obtain ⟨C₂,D₂,l⟩ := j
  obtain ⟨M,j,_,iz⟩ := i.both g u v iy l
    (g.second cl a b u ab ab' o.fst o.snd o.mid ⟨_,_,f⟩ l.1)
    (g.second cl a b v ab ab' o.fst o.snd o.mid ⟨_,_,f⟩ l.2.1)
  obtain ⟨N,w,m,e⟩ := j.next g cl q pq s
  obtain ⟨H,z,r,c,d⟩ := w.sign g p r
  exact ⟨H,z,r,fun y => c (w.inc y),(iz.raise m).image c,d,c e⟩

def ImageAt (k : Base F) (Z : Pt F) (x y : F) :=
  ∃ H, Transfer.Iso H ∧ Transfer.Max H ∧ Transfer.Fix H k ∧ MapPt H Z Z ∧ H (x,y)

theorem ImageAt.self (k : Base F) (Z : Pt F) (x : F) : ImageAt k Z x x := by
  let A : Base F := ⟨fun _ => True,trivial,trivial,fun _ _ => trivial,
    fun _ _ => trivial,fun _ _ => trivial⟩
  obtain ⟨H,i,j,m⟩ := (diagonal.iso A).complete
  have f : ∀ v, H (v,v) := fun _ => j ⟨trivial,rfl⟩
  exact ⟨H,i,m,fun _ => f _,⟨f _,f _⟩,f _⟩

theorem flipOutput [IsCharP F 0] (cl : T3Fiber.Closed F)
    (x : PlaneFree k X) (a : Ground k A) (b : Ground k B) (u : Ground k U)
    (v : Ground k V) (p : Ground k P) (q : Ground k Q)
    (ab : A.1≠B.1) (ab' : A.2≠B.2) (pq : P.2≠Q.2) (o : Away A B P)
    (h : Route A B X Y) (j : Route U V Y Z) (r : Beam P Q X R C D) :
    ImageAt k Z R.1 (R.1-rx X P C) ∧ rx X P C≠0 ∧ rx X P C≠rx X Q D := by
  obtain ⟨H,i,m,f,w,n,e⟩ := secondFlip cl x a b u v p q ab ab' pq o h j r.1 r.2.1
  have nz : rx X P C≠0 := by
    obtain ⟨G,g,_⟩ := line x p.2
    obtain ⟨_,l,s⟩ := g.pole p r.1
    have := g.nz l s
    grind
  have ne : rx X P C≠rx X Q D := by
    intro t
    rw [←t] at e
    have := i.unique n e
    grind
  refine ⟨⟨H,i,m,f,w,?_⟩,nz,ne⟩
  have t := i.add (i.add (i.add (f p.1) (f q.1)) n) e
  rw [←r.sumX] at t
  obtain ⟨c,⟨d,cd⟩,z⟩ := i.inv (T4.QE.hasRoots cl) m (x:=2) ⟨_,MapPt.two i⟩ (by grind)
  have eq : 2*d=1 := i.unique (i.mul (MapPt.two i) cd) (by rw [z];exact i.one)
  have v' := i.mul t cd
  rwa [show 2*R.1*c=R.1 by grind,
    show (P.1+Q.1+(0-rx X P C)+rx X Q D)*d=R.1-rx X P C by have := r.sumX;grind] at v'

end UnitCircleNetwork.B3
namespace UnitCircleNetwork.B3
open Lean.Grind Chords Chords.Jets E104Extension
variable {F : Type} [Field F] {G H : Pred (F × F)} {k : Base F}
  {p q r z w a b x y s t : F} {X Y Z U V A B C D : Pt F}
  {K : E104Discr.Slice F}
variable {P Q R S T X₁ X₂ : Pt F}

theorem manyImages [IsCharP F 0] (cl : T3Fiber.Closed F)
    (x : PlaneFree k X) (a : Ground k A) (b : Ground k B) (u : Ground k U)
    (v : Ground k V) (p : Ground k P) (q : Ground k Q)
    (ab : A.1≠B.1) (ab' : A.2≠B.2) (pq : P.2≠Q.2)
    (o : Away A B P) (w : Away A B Q)
    (h : Route A B X Y) (j : Route U V Y Z) (r : Route P Q X R) :
    ¬AtMost (ImageAt k Z R.1) 2 := by
  obtain ⟨C,D,r⟩ := r
  obtain ⟨i,n,e⟩ := flipOutput cl x a b u v p q ab ab' pq o h j r
  obtain ⟨i',n',_⟩ := flipOutput cl x a b u v q p ab ab' pq.symm w h j r.swap
  intro m
  have t := m.list [R.1,R.1-rx X P C,R.1-rx X Q D]
    (by simp;grind) (by
      intro z f
      simp only [List.mem_cons,List.not_mem_nil,or_false] at f
      rcases f with rfl | rfl | rfl
      · exact ImageAt.self _ _ _
      · exact i
      · exact i')
  simp at t

/- A split isometry is given by inverse scaling of the two coordinates
and possibly a swap. Keeping the two scalars avoids inversion under
isomorphisms. -/
structure Motion2 (k : Base F) where
  a : F
  b : F
  h : F
  j : F
  ma : k.mem a
  mb : k.mem b
  mh : k.mem h
  mj : k.mem j
  inv : h*j=1
  flip : Bool

namespace Motion2

def act (T : Motion2 k) (C : Pt F) : Pt F :=
  if T.flip then (T.a+T.h*C.2,T.b+T.j*C.1) else
    (T.a+T.h*C.1,T.b+T.j*C.2)

def pre (T : Motion2 k) (Z : Pt F) : Pt F :=
  if T.flip then (T.h*(Z.2-T.b),T.j*(Z.1-T.a)) else
    (T.j*(Z.1-T.a),T.h*(Z.2-T.b))

theorem mapped (T : Motion2 k) (u : MapPt G X Y) (i : Transfer.Iso G)
    (f : Transfer.Fix G k) : MapPt G (T.act X) (T.act Y) := by
  cases z : T.flip <;> simp only [act,z,MapPt,Bool.false_eq_true,if_false,if_true]
  · exact ⟨i.add (f T.ma) (i.mul (f T.mh) u.1),i.add (f T.mb) (i.mul (f T.mj) u.2)⟩
  · exact ⟨i.add (f T.ma) (i.mul (f T.mh) u.2),i.add (f T.mb) (i.mul (f T.mj) u.1)⟩

theorem pull (T : Motion2 k) (e : on Z (T.act C)) : on (T.pre Z) C := by
  have := T.inv
  cases z : T.flip <;> simp only [on,pre,act,z,Bool.false_eq_true,if_false,if_true] at * <;> grind

theorem away [IsCharP F 0] (T : Motion2 k) (z : PlaneFree k Z) (ne : C≠T.act C) :
    Z≠T.pre Z := by
  intro e
  cases m : T.flip <;> simp only [act,pre,m,Bool.false_eq_true,if_false,if_true] at e ne
  · obtain ⟨D,h,u,v⟩ := T4.QE.centerDir (K:=E104Plane.Paired.ringOf k) z.1
    have t : Z.2=T.h*(Z.2-T.b) := congrArg Prod.snd e
    have w := congrArg D.d t
    rw [D.mul,D.sub,h T.mh,h T.mb,v] at w
    have := T.inv
    have f : Z.1=T.j*(Z.1-T.a) := congrArg Prod.fst e
    exact ne (Prod.ext (by simp only;grind) (by simp only;grind))
  · apply z.2
    have q : Z.1=T.h*(Z.2-T.b) := congrArg Prod.fst e
    rw [q]
    exact (Gen.mul (.coeff T.mh) (Gen.var.sub (.coeff T.mb))).dep

end Motion2
end UnitCircleNetwork.B3
namespace UnitCircleNetwork.B3
open Lean.Grind Chords Chords.Jets E104Extension
variable {F : Type} [Field F] {G H : Pred (F × F)} {k : Base F}
  {p q r z w a b x y s t : F} {X Y Z U V A B C D : Pt F}
  {K : E104Discr.Slice F}
variable {P Q R S T X₁ X₂ : Pt F}

structure Across (Z R C D : Pt F) : Prop where
  left : centers Z R C
  right : centers Z R D
  apart : C≠D

def Straight (k : Base F) (C D : Pt F) := ∃ T : Motion2 k, D=T.act C

theorem Across.bound [IsCharP F 0] (cl : T3Fiber.Closed F)
    (z : PlaneFree k Z) (e : Across Z R C D) (r : Straight k C D) :
    AtMost (ImageAt k Z R.1) 2 := by
  obtain ⟨T,rfl⟩ := r
  let f := fun U : Pt F => U.1+(T.act U).1-Z.1
  have p : R.1=f C := by
    have t := reflectX e.left.2.1 e.left.2.2 e.right.2.1 e.right.2.2 e.left.1 e.apart
    unfold f;grind
  have bound := (centerCount Z (T.pre Z)).proj
    (fun V _ => show AtMost (fun x => f V=x) 1 from
      AtMost.byCode (fun _ => 0) (by intro x y hx hy _; exact hx.symm.trans hy))
  apply bound.weaken
  rintro x ⟨G,i,m,j,l,h⟩
  have q : centers Z (T.pre Z) C :=
    ⟨T.away z e.apart,e.left.2.1,T.pull e.right.2.1⟩
  have fixed : MapPt G (T.pre Z) (T.pre Z) := by
    unfold Motion2.pre;split <;> simp only [MapPt]
    · exact ⟨i.mul (j T.mh) (i.sub l.2 (j T.mb)),i.mul (j T.mj) (i.sub l.1 (j T.ma))⟩
    · exact ⟨i.mul (j T.mj) (i.sub l.1 (j T.ma)),i.mul (j T.mh) (i.sub l.2 (j T.mb))⟩
  obtain ⟨U,b,v⟩ := l.center i m cl fixed q
  have t := i.sub (i.add b.1 (T.mapped b i j).1) l.1
  rw [p] at h
  exact ⟨U,v,i.unique t h⟩

theorem noStraight [IsCharP F 0] (cl : T3Fiber.Closed F)
    (x : PlaneFree k X) (a : Ground k A) (b : Ground k B) (u : Ground k U)
    (v : Ground k V) (p : Ground k P) (q : Ground k Q)
    (ab : A.1≠B.1) (ab' : A.2≠B.2) (pq : P.2≠Q.2)
    (o : Away A B P) (w : Away A B Q)
    (h : Step A B X Y) (j : Step U V Y Z) (r : Route P Q X R)
    (e : Across Z R C D) : ¬Straight k C D :=
  fun g => manyImages cl x a b u v p q ab ab' pq o w h.1 j.1 r
    (e.bound cl (j.2.free u v (h.2.free a b x)) g)

end UnitCircleNetwork.B3
namespace UnitCircleNetwork.B3
open Lean.Grind Chords Chords.Jets E104Extension
variable {F : Type} [Field F] {G H : Pred (F × F)} {k : Base F}
  {p q r z w a b x y s t : F} {X Y Z U V A B C D : Pt F}
  {K : E104Discr.Slice F}
variable {P Q R S T X₁ X₂ : Pt F}

/- At most three labels in each of two injections fail the line test;
this includes both ordinary coincidences and the midpoint exception. -/
theorem awaySize [IsCharP F 0] {I : Type} {f : I → Pt F}
    (inj : ∀ {i j}, (f i).2=(f j).2 → i=j) (A B : Pt F) :
    AtMost (fun i => ¬Away A B (f i)) 3 := by
  have s : ∀ z, AtMost (fun i => (f i).2=z) 1 := by
    intro z;exact AtMost.byCode (fun _ => 0) (by intro x y hx hy _; exact inj (hx.trans hy.symm))
  apply (((s A.2).union (s B.2)).union (s ((A.2+B.2)/2))).weaken
  intro i h
  by_cases a : (f i).2=A.2
  · exact .inl (.inl a)
  by_cases b : (f i).2=B.2
  · exact .inl (.inr b)
  have m : 2*(f i).2=A.2+B.2 := Classical.byContradiction (fun n => h ⟨a,b,n⟩)
  exact .inr (by change (f i).2=(A.2+B.2)/2;grind)

theorem awayPairSize [IsCharP F 0] {I : Type} {f g : I → Pt F}
    (u : ∀ {i j}, (f i).2=(f j).2 → i=j) (v : ∀ {i j}, (g i).2=(g j).2 → i=j)
    (A B : Pt F) :
    AtMost (fun i => ¬(Away A B (f i) ∧ Away A B (g i))) 6 := by
  apply ((awaySize (f:=f) u A B).union (awaySize (f:=g) v A B)).weaken
  intro i h
  by_cases a : Away A B (f i)
  · exact .inr (fun t => h ⟨a,t⟩)
  exact .inl a

end UnitCircleNetwork.B3

