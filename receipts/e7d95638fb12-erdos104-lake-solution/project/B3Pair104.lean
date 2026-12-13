import B3Matching104
import ActualCut104
namespace UnitCircleNetwork.B3
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber
  T4 T4.QE T4.QE.Packets T4.Atoms Cutting
variable {F X Y Z : Type} [Field F] {S : RealSlice F} {H : X → Y → Z → Prop}
  {R R' : Realization F H} {n e h k m l : Nat}
  {x : X} {y : Y} {z : Z}

structure Pairing (S : RealSlice F) (n : Nat) (R R' : Realization F H) : Prop where
  a : Table R S n
  b : Table R' S n
  eq : R.q = R'.q
  er : R.r = R'.r
  ne : ∀ x y z, H x y z → R.c x y z ≠ R'.c x y z

def Proper (p q : Pt F) := p.1 ≠ q.1 ∧ p.2 ≠ q.2

def bad (H : X → Y → Z → Prop) (m : Nat) (i j : X × X) :=
  ¬AtMost (fun w => T4.common H i w ∧ T4.common H j w) (2*m)

namespace Pairing

theorem cap (b : Nonempty (Labels X n)) (P : X → Prop) : AtMost P n :=
  Occ.from_labels (Classical.choice b) P

theorem capRows (b : AtMost (fun _ : X => True) n) (P : X × Y → Prop)
    (u : ∀ x, AtMost (fun y => P (x,y)) m) : AtMost P (n*m) :=
  (rows (Q:=fun x y => P (x,y)) b (fun x _ => u x)).weaken (fun _ h => ⟨trivial,h⟩)

theorem allB (g : Pairing S n R R') (t : H x y z) :
    Triple (R'.p x) (R.q y) (R.r z) (R'.c x y z) := by
  rw [g.eq,g.er]
  exact R'.tri _ _ _ t

theorem proper (g : Pairing S n R R') (t : H x y z) :
    Proper (R.p x) (R'.p x) := by
  have diff : R.p x ≠ R'.p x := by
    intro e
    have a := g.allB t
    rw [← e] at a
    exact g.ne _ _ _ t (triple_center (R.tri _ _ _ t) a)
  have f := g.a.first x
  have r := g.b.first x
  constructor
  · intro e; exact diff (Prod.ext e (f.trans ((congrArg S.star e).trans r.symm)))
  · intro e
    have t := congrArg S.star (f.symm.trans (e.trans r))
    rw [S.twice,S.twice] at t
    exact diff (Prod.ext t e)

theorem reflect {p c : Pt F} (g : p.2=S.star p.1) (t : Chords.on p c) :
    Chords.on p (S.star c.2,S.star c.1) := by
  unfold Chords.on at t
  have h := congrArg S.star t
  rw [S.mul,S.sub,S.sub,Cut.starOne,g,S.twice] at h
  unfold Chords.on
  dsimp only
  rw [g]
  grind

theorem centerStar (a : Table R S n) (t : H x y z) :
    (R.c x y z).2 = S.star (R.c x y z).1 := by
  obtain ⟨p,q,r,h,i,j⟩ := R.tri _ _ _ t
  exact congrArg Prod.snd (uniqueCenter p q r (reflect (a.first x) p)
    (reflect (a.second y) q) (reflect (a.third z) r) h j i)

theorem turn (g : Pairing S n R R') (t : H x y z) :
    Turn (R.p x) (R'.p x) (R.q y) (R.r z) := by
  obtain ⟨p,q,r,h,i,j⟩ := R.tri _ _ _ t
  obtain ⟨p',q',r',h',_,j'⟩ := g.allB t
  have ne := g.ne _ _ _ t
  have eq := (reflectX q r q' r' i ne).symm
  have er : (R.q y).2+(R.r z).2=(R.c x y z).2+(R'.c x y z).2 := by
    have u := congrArg S.star eq
    rw [Grid.starAdd,Grid.starAdd] at u
    rw [g.a.second,g.a.third,centerStar g.a t,centerStar g.b t]
    exact u
  exact ⟨⟨⟨_,_,⟨Ne.symm h,q,p⟩,⟨Ne.symm h',q',p'⟩,eq,er⟩,
    ⟨_,_,⟨Ne.symm j,r,p⟩,⟨Ne.symm j',r',p'⟩,by rw [←eq];grind,by rw [←er];grind⟩⟩,
    _,_,⟨⟨i,q,r⟩,⟨i,q',r'⟩,ne⟩,p,p'⟩

/-- Intersections on actual common columns, charged by a finite value set of
    the last center. The unused side of the column is recovered by Latin. -/
def struck (R : Realization F H) (i j : X × X) (E : F → Prop) (w : Y × Y) :=
  T4.common H i w ∧ ∃ t, H j.2 w.2 t ∧ E (R.c j.2 w.2 t).1

theorem charged (a : Table R S n) (i j : X × X) (E : F → Prop) (b : AtMost E m) :
    AtMost (struck R i j E) m := by
  classical
  let W := {w // struck R i j E w}
  let t := fun w : W => w.property.2.choose
  have visit (w : W) : H j.2 w.val.2 (t w) ∧ E (R.c j.2 w.val.2 (t w)).1 :=
    w.property.2.choose_spec
  obtain ⟨v,u⟩ := b
  refine ⟨fun w => v ⟨_,(visit w).2⟩,?_⟩
  intro w w' e
  have m := congrArg Subtype.val (u e)
  have p := (visit w).1
  have q := (visit w').1
  have y := (R.distinct _ _ _ _ _ _ p q (Prod.ext m
    ((centerStar a p).trans ((congrArg S.star m).trans (centerStar a q).symm)))).2.1
  obtain ⟨d,r,s⟩ := w.property.1
  obtain ⟨d',r',s'⟩ := w'.property.1
  rw [y] at s
  have z := a.lat.z s s'
  subst d'
  exact Subtype.ext (Prod.ext (a.lat.y r r') y)

theorem finiteCurve (inf : Unbounded F) {P : Pt F → Prop} (a : AtMost P n) :
    Within P n := by
  classical
  have w (l : List (Pt F)) : Within (fun p => p ∈ l) l.length := by
    induction l with
    | nil => exact ⟨_,.const 1,⟨(0,0),by grind⟩,by simp⟩
    | cons x l ih =>
      have u : Within (fun p => p=x) 1 := by
        refine ⟨_,Plane.x.add ((Plane.const (0-x.1)).step),⟨(x.1+1,0),?_⟩,?_⟩
        · dsimp; grind
        · intro p h; subst p; grind
      rw [List.length_cons,Nat.add_comm]
      obtain ⟨f,b,c,d⟩ := bindCurves inf u ih
      exact ⟨f,b,c,fun _ q => d _ (List.mem_cons.mp q)⟩
  obtain ⟨c,j⟩ := a
  let f := fun i => if h : ∃ z, c z=i then h.choose.val else ((0,0):Pt F)
  have p (z) : f (c z)=z.val := by
    have h : ∃ a, c a=c z := ⟨z,rfl⟩
    unfold f
    rw [dif_pos h,j h.choose_spec]
  obtain ⟨r,g,u,t⟩ := w ((List.finRange n).map f)
  simp only [List.length_map,List.length_finRange] at g
  exact ⟨r,g,u,fun x b => t x (List.mem_map.mpr ⟨c ⟨x,b⟩,by simp,p ⟨x,b⟩⟩)⟩

end Pairing
end UnitCircleNetwork.B3
