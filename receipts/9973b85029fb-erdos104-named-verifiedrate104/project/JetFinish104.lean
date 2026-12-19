import JetDark104
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c : Pt F} {T a b v x y n : F}

open Chords.Jets.RowWeb
variable {D E M : Motion F} {l : List F} {z : F}


open Packets T4.Atoms
variable {P Q R C : Jet F} {I A J : Type} {i : I}
  {S : Algebra A F} {T₀ : Algebra J F} {d : A → I} {π : J → A}
  {G : I → Jet F → Prop} {f : A → F}

open Cutting
variable {L R' : Laws I F} {U : Law I F} {sl : RealSlice F}
  {X Y Z : Type} {H H₁ H₂ : X → Y → Z → Prop} {J₀ : Realization F H}
  {m b n e t u v₀ : Nat}


abbrev Test (I F : Type) := I → Jet F → Jet F → Jet F → Jet F → Prop

def Ledger (sl : RealSlice F) (W : Test I F) :=
  ∃ t M : Nat, 0<t ∧ ∀ (i : I) {X Y Z : Type} {H : X → Y → Z → Prop}
    {J : Realization F H} {n : Nat} (P : X → Jet F) (Q : Y → Jet F)
    (R : Z → Jet F) (C : X → Y → Z → Jet F), Table J sl n →
    (∀ x, (P x).x=J.p x) → (∀ y, (Q y).x=J.q y) → (∀ z, (R z).x=J.r z) →
    (∀ x y z, H x y z → (C x y z).x=J.c x y z) →
    (∀ x y z, H x y z → W i (P x) (Q y) (R z) (C x y z)) → Cost H n t M

variable {W V : Test I F}

theorem Ledger.union (a : Ledger sl W) (b : Ledger sl V) :
    Ledger sl (fun i P Q R C => W i P Q R C ∨ V i P Q R C) := by
  obtain ⟨e,u,pe,c⟩ := a
  obtain ⟨t,v,pt,d⟩ := b
  refine ⟨e+t,2*(u+v),by omega,?_⟩
  intro i X Y Z H J n P Q R C h p q r s hit
  let A := fun x y z => H x y z ∧ W i (P x) (Q y) (R z) (C x y z)
  let B := fun x y z => H x y z ∧ V i (P x) (Q y) (R z) (C x y z)
  apply combine (H₁:=A) (H₂:=B) h.pos pe pt
  · intro x y z w
    exact (hit _ _ _ w).imp (And.intro w) (And.intro w)
  · exact c i P Q R C (h.sub fun _ _ _ w => w.1) p q r (fun _ _ _ w => s _ _ _ w.1)
      (fun _ _ _ w => w.2)
  · exact d i P Q R C (h.sub fun _ _ _ w => w.1) p q r (fun _ _ _ w => s _ _ _ w.1)
      (fun _ _ _ w => w.2)

theorem Ledger.rot (a : Ledger sl W) :
    Ledger sl (fun i P Q R C => W i Q R P C) := by
  obtain ⟨e,u,pe,c⟩ := a
  refine ⟨e,u,pe,?_⟩
  intro i X Y Z H J n P Q R C h p q r s hit
  obtain ⟨j,g,b⟩ := c i Q R P (fun y z x => C x y z) h.rot q r p
    (fun _ _ _ w => s _ _ _ w) (fun _ _ _ w => hit _ _ _ w)
  exact ⟨j,AtMost.pull (fun t => (t.2.1,t.2.2,t.1))
    (fun _ _ e => congrArg (fun t => (t.2.2,t.1,t.2.1)) e) (fun _ e => e) g,b⟩

theorem Ledger.weaken (a : Ledger sl W)
    (h : ∀ i P Q R C, V i P Q R C → W i P Q R C) : Ledger sl V := by
  obtain ⟨e,u,pe,c⟩ := a
  refine ⟨e,u,pe,?_⟩
  intro i X Y Z H J n P Q R C g p q r s hit
  exact c i P Q R C g p q r s fun _ _ _ w => h _ _ _ _ _ (hit _ _ _ w)

theorem diaLedger [IsCharP F 0] (sl : RealSlice F) :
    Ledger sl (fun (_ : I) _ Q R _ => ¬gap4 Q.x R.x) := by
  refine ⟨2,2,by decide,?_⟩
  intro i X Y Z H J n P Q R C h p q r s hit
  have a := diaCommon (F:=F) (by grind) J.q J.r h.sep.inj.2.1 h.sep.inj.2.2
    (Classical.choice h.xs) (Classical.choice h.ys) h.lat
    (fun x y z w => by rw [←q,←r]; exact hit x y z w)
  let K := n*(3*n^2)
  obtain ⟨m,t,_,w⟩ := Occ.largest (fun j => j^2 ≤ K) (by simp) K
  refine ⟨m,AtMost.of_list ?_,?_⟩
  · intro l nl sub
    have g := latinSquare (Classical.choice h.zs) h.lat a l nl sub
    exact w _ (Nat.le_trans (Nat.le_self_pow (show 2≠0 by decide) _) g) g
  · apply Nat.le_trans (Nat.mul_le_mul_right n t)
    calc
      K*n=3*(n^2)^2 := by unfold K; simp only [Nat.pow_two];ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

theorem transOfGap (a : Chords.on p c) (b : Chords.on q c) (ne : p≠q) (g : gap4 p q) :
    Transverse p q c := by
  intro h
  have m : p.1≠q.1 := fun e => ne (along a b e)
  have r : p.1-c.1=0-(q.1-c.1) := by
    have d : ((p.1-c.1)-(q.1-c.1))*((p.1-c.1)+(q.1-c.1))=0 := by grind
    grind
  unfold Chords.on at a b
  apply g
  grind


end UnitCircleNetwork.T4.QE.Velocity

namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c : Pt F} {T a b v x y n : F}

open Chords.Jets.RowWeb
variable {D E M : Motion F} {l : List F} {z : F}


open Packets T4.Atoms
variable {P Q R C : Jet F} {I A J : Type} {i : I}
  {S : Algebra A F} {T₀ : Algebra J F} {d : A → I} {π : J → A}
  {G : I → Jet F → Prop} {f : A → F}

open Cutting
variable {L R' : Laws I F} {U : Law I F} {sl : RealSlice F}
  {X Y Z : Type} {H H₁ H₂ : X → Y → Z → Prop} {J₀ : Realization F H}
  {m b n e t u v₀ : Nat}


theorem totalLabels (xs : Nonempty (Labels X n)) : AtMost (fun _ : X => True) n := by
  obtain ⟨t⟩ := xs
  exact AtMost.byCode t.f (fun _ _ _ _ h => t.inj h)

theorem viaCenters (J : Realization F H) {x : X} {C : Pt F → Prop}
    {R : Y × Z → Prop} (a : AtMost C m) (hit : ∀ t, R t → H x t.1 t.2 ∧ C (J.c x t.1 t.2)) :
    AtMost R m := by
  apply pullOn a (fun t => J.c x t.1 t.2) (fun t h => (hit t h).2)
  intro u v h g e
  obtain ⟨_,a,b⟩ := J.distinct _ _ _ _ _ _ (hit u h).1 (hit v g).1 e
  exact Prod.ext a b

theorem dark.ledger [IsCharP F 0] (L : Law I F) (s : Grid.Split sl) (big : Large F) :
    Ledger sl (fun i _ _ _ C => dark L i C.x) := by
  obtain ⟨d,g⟩ := dark.within L s.closed big
  refine ⟨1,d+2*d,by decide,?_⟩
  intro i X Y Z H J n P Q R C t p q r h hit
  obtain ⟨f,a,b,e⟩ := g i
  have u : AtMost (fun x => ¬properAt f (J.p x)) d :=
    AtMost.pull _ t.sep.inj.1 (fun _ z => z) (a.exceptional b big.infinite)
  have v := rows (Q:=fun x (w : Y × Z) => H x w.1 w.2) u
    (fun x _ => rowCap t.lat (x:=x) (totalLabels t.ys) (fun _ _ _ => trivial))
  have w := rows (Q:=fun x (w : Y × Z) => H x w.1 w.2)
    (I:=fun x => properAt f (J.p x))
    ((totalLabels t.xs).weaken (fun _ _ => trivial))
    (fun x good => viaCenters (x:=x) J (a.base.cut (J.p x) good)
      (fun u l => ⟨l,by rw [←h _ _ _ l]; exact e _ (hit _ _ _ l),
        Chords.symm (J.tri _ _ _ l).1⟩))
  apply linear
  rw [Nat.add_mul,Nat.mul_comm (2*d)]
  apply (v.union w).weaken
  intro a m
  exact (Classical.em _).elim (fun p => .inr ⟨p,m⟩) (fun p => .inl ⟨p,m⟩)

theorem shifted (V : Rigid F) (h : Chords.on p c) :
    proj (p.1-c.1) (V.vel p)=proj (p.1-c.1) (V.vel c) := by
  unfold Chords.on at h
  unfold proj Rigid.vel
  grind

theorem tag.hit (V : Rigid F) (P : Jet F) :
    AtMost (fun c => Chords.on P.x c ∧ P.v≠V.vel P.x ∧ Radial P.x c P.v (V.vel c)) 2 := by
  by_cases h : P.v=V.vel P.x
  · exact emptyBound (fun _ a => a.2.1 h)
  apply pullOn (crossProj h P.x.1) Prod.fst
  · intro c t
    have e : proj (P.x.1-c.1) P.v=proj (P.x.1-c.1) (V.vel P.x) :=
      t.2.2.trans (shifted V t.1).symm
    unfold proj at *
    grind
  · intro c c' a b u
    exact along (Chords.symm a.1) (Chords.symm b.1) u

def odd (L : Law I F) (i : I) (P C : Jet F) :=
  ∃ V, tag L i V ∧ Spoke P C ∧ P.v≠V.vel P.x ∧ C.v=V.vel C.x

theorem odd.ledger (L : Law I F) (s : Grid.Split sl) (big : Large F) :
    Ledger sl (fun i P _ _ C => odd L i P C) := by
  obtain ⟨m,g⟩ := tag.cap L s.closed big.infinite
  refine ⟨1,m*2,by decide,?_⟩
  intro i X Y Z H J n P Q R C t p q r h hit
  apply linear
  rw [Nat.mul_comm]
  apply AtMost.weaken (rows (Q:=fun x (w : Y × Z) => H x w.1 w.2) (totalLabels t.xs) ?_)
    (fun _ w => ⟨trivial,w⟩)
  intro x _
  apply viaCenters (x:=x) J ((g i).proj (fun V _ => tag.hit V (P x)))
  intro w u
  obtain ⟨V,a,j,z,k⟩ := hit _ _ _ u
  refine ⟨u,V,a,?_⟩
  rw [←h _ _ _ u]
  exact ⟨j.hit,z,by rw [←k]; exact j.one⟩


end UnitCircleNetwork.T4.QE.Velocity

namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c : Pt F} {T a b v x y n : F}

open Chords.Jets.RowWeb
variable {D E M : Motion F} {l : List F} {z : F}


open Packets T4.Atoms
variable {P Q R C : Jet F} {I A J : Type} {i : I}
  {S : Algebra A F} {T₀ : Algebra J F} {d : A → I} {π : J → A}
  {G : I → Jet F → Prop} {f : A → F}

open Cutting
variable {L R' : Laws I F} {U : Law I F} {sl : RealSlice F}
  {X Y Z : Type} {H H₁ H₂ : X → Y → Z → Prop} {J₀ : Realization F H}
  {m b n e t u v₀ : Nat}


def Glare (L : Law I F) (i : I) (P Q R C : Jet F) :=
  prime L i C.x C.v ∧ Spoke P C ∧ Spoke Q C ∧ Spoke R C ∧ noSpeed P Q R

theorem glare [IsCharP F 0] (L : Law I F) (s : Grid.Split sl) (big : Large F) :
    Ledger sl (Glare L) := by
  have o := odd.ledger L s big
  apply ((dark.ledger L s big).union (o.union (o.rot.union o.rot.rot))).weaken
  rintro i P Q R C ⟨a,p,q,r,u⟩
  by_cases e : ∃ V, tag L i V ∧ C.v=V.vel C.x
  · obtain ⟨V,h,z⟩ := e
    right
    by_cases f : P.v=V.vel P.x
    · right
      by_cases g : Q.v=V.vel Q.x
      · exact .inr ⟨V,h,r,u V f g,z⟩
      · exact .inl ⟨V,h,q,g,z⟩
    · exact .inl ⟨V,h,p,f,z⟩
  · exact .inl ⟨C.v,a,e⟩

theorem regular [IsCharP F 0] (L R' : Laws I F) (s : Grid.Split sl) (big : Large F) :
    Ledger sl (Edge L R' · · · · ·) := by
  obtain ⟨t,M,g,h⟩ := graph.bill L R' s big
  refine ⟨t,M,g,?_⟩
  intro i X Y Z H J n P Q R C a p q r _ e
  exact h i P a p fun x y z w => ⟨Q y,R z,C x y z,e x y z w,q y,r z⟩

theorem Live.bill [IsCharP F 0] (L R' : Laws I F) (s : Grid.Split sl) (big : Large F) :
    BillLive sl L R' := by
  let V : Test I F := fun i P Q R C =>
    Triple P.x Q.x R.x C.x ∧ Live L R' i P Q R C
  have d := diaLedger (I:=I) sl
  have t : Ledger sl V := by
    apply ((regular L R' s big).union (((glare L.one s big).union (glare R'.one s big)).union
      (d.union (d.rot.union d.rot.rot)))).weaken
    rintro i P Q R C ⟨h,g⟩
    by_cases a : prime L.one i C.x C.v
    · exact .inr (.inl (.inl ⟨a,g.a,g.b,g.c,g.first⟩))
    by_cases b : prime R'.one i C.x C.v
    · exact .inr (.inl (.inr ⟨b,g.a,g.b,g.c,g.first⟩))
    by_cases u : gap4 Q.x R.x
    · by_cases v : gap4 R.x P.x
      · by_cases w : gap4 P.x Q.x
        · obtain ⟨p,q,r,pq,qr,pr⟩ := h
          have x : gap4 P.x R.x := by unfold gap4 at *;grind
          exact .inl ⟨g.a,⟨g.b,g.qv,g.qw,a,transOfGap p q pq w⟩,
            ⟨g.c,g.rv,g.rw,b,transOfGap p r pr x⟩,transOfGap q r qr u,g.rank⟩
        · exact .inr (.inr (.inr (.inr w)))
      · exact .inr (.inr (.inr (.inl v)))
    · exact .inr (.inr (.inl u))
  obtain ⟨u,v,w,g⟩ := t
  refine ⟨u,v,w,?_⟩
  intro i X Y Z H J n P Q R C a p q r h e
  apply g i P Q R C a p q r h
  intro x y z b
  refine ⟨?_,e x y z b⟩
  rw [p,q,r,h x y z b]
  exact J.tri x y z b


end UnitCircleNetwork.T4.QE.Velocity

