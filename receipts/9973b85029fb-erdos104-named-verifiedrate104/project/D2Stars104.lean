import B3Partner104

namespace UnitCircleNetwork.D2
open Lean.Grind Chords T4 T4.QE T4.QE.Packets B3 Cutting
variable {F X Y Z : Type} [Field F] {S : RealSlice F} {H : X → Y → Z → Prop}
  {J : Realization F H} {n m t M : Nat}
  {p q r c : Pt F}

def Physical (S : RealSlice F) (p : Pt F) := p.2 = S.star p.1
def other (p q c : Pt F) : Pt F := (p.1+q.1-c.1,p.2+q.2-c.2)

/-- Product of the three squared distances minus four times the squared
oriented area determinant, in split coordinates. -/
def phi (p q r : Pt F) :=
  dist2 p q * dist2 p r * dist2 q r + detDen p q r * detDen p q r

private theorem reverseOn (v : on p c) : on c p := by unfold on at *; grind

private theorem mirror (a : Physical S p) (h : on p c) :
    on p (S.star c.2,S.star c.1) := by
  unfold on at *
  have e := congrArg S.star h
  rw [S.mul,S.sub,S.sub,Grid.Line.starOne,←a,a,S.twice] at e
  dsimp; unfold Physical at a; grind

theorem physicalCenter (a : Physical S p) (b : Physical S q) (e : Physical S r)
    (v : Triple p q r c) : Physical S c := by
  have f := triple_center v
    ⟨mirror a v.1,mirror b v.2.1,mirror e v.2.2.1,v.2.2.2⟩
  exact congrArg Prod.snd f

theorem Physical.other (a : Physical S p) (b : Physical S q) (e : Physical S c) :
    Physical S (D2.other p q c) := by
  unfold Physical at *
  simp only [D2.other,S.sub,Grid.starAdd,a,b,e]

theorem otherOn (h : on p c) (j : on q c) :
    on p (other p q c) ∧ on q (other p q c) := by
  simp only [on,other] at *
  grind

theorem otherNe (h : on p c) (nd : dist2 p q≠4) : c ≠ other p q c := by
  intro e
  have a := congrArg Prod.fst e
  have b := congrArg Prod.snd e
  simp only [other] at a b
  unfold on at h
  unfold dist2 at nd
  grind

theorem Physical.separate (a : Physical S p) (b : Physical S q)
    (e : p ≠ q) : dist2 p q ≠ 0 := by
  have x : p.1≠q.1 := fun h => e (Prod.ext h (by rw [a,b,h]))
  have y : p.2≠q.2 := by
    intro h
    rw [a,b] at h
    exact x (by simpa only [S.twice] using congrArg S.star h)
  unfold dist2
  grind

private theorem localPhi (p q r : Pt F) :
    phi p q r =
      (q.1-p.1)*(q.2-p.2)*((r.1-p.1)*(r.2-p.2))*((q.1-p.1-(r.1-p.1))*(q.2-p.2-(r.2-p.2))) +
      ((q.2-p.2)*(r.1-p.1)-(r.2-p.2)*(q.1-p.1))*((q.2-p.2)*(r.1-p.1)-(r.2-p.2)*(q.1-p.1)) := by
  unfold phi dist2 detDen
  grind

private theorem solve (u v w z : F) (nd : v*w-z*u≠0)
    (h : u*v*(w*z)*((u-w)*(v-z))+(v*w-z*u)*(v*w-z*u)=0) :
    ∃ s t, s*t=1 ∧ (u-s)*(v-t)=1 ∧ (w-s)*(z-t)=1 := by
  let d := v*w-z*u
  let s := (u*w*(v-z))*d⁻¹
  let t := (v*z*(w-u))*d⁻¹
  have d1 : d*d⁻¹=1 := Field.mul_inv_cancel nd
  have sx : s*d=u*w*(v-z) := by unfold s; grind
  have tx : t*d=v*z*(w-u) := by unfold t; grind
  have cancel (a b : F) (e : a*d=b*d) : a=b := by grind
  have a : s*t=1 := by
    apply cancel
    apply cancel
    rw [show s*t*d*d=(s*d)*(t*d) by grind,sx,tx]
    unfold d; grind
  have b : v*s+u*t=u*v := by
    apply cancel
    rw [show (v*s+u*t)*d=v*(s*d)+u*(t*d) by grind,sx,tx]
    unfold d;grind
  have c : z*s+w*t=w*z := by
    apply cancel
    rw [show (z*s+w*t)*d=z*(s*d)+w*(t*d) by grind,sx,tx]
    unfold d;grind
  exact ⟨s,t,a,by grind,by grind⟩

theorem phiCenter (a : Physical S p) (b : Physical S q) (e : Physical S r)
    (u : p ≠ q) (v : q ≠ r) (w : p ≠ r) (h : phi p q r = 0) :
    ∃ c, Triple p q r c ∧ Physical S c := by
  have nd : detDen p q r≠0 := by
    have x := a.separate b u
    have y := b.separate e v
    have t := a.separate e w
    unfold phi at h
    grind
  rw [localPhi] at h
  unfold detDen at nd
  obtain ⟨s,t,i,j,k⟩ := solve _ _ _ _ (by grind) h
  have z : Triple p q r (p.1+s,p.2+t) := by
    refine ⟨?_,?_,?_,u,v,w⟩ <;> simp only [on] <;> grind
  exact ⟨_,z,physicalCenter a b e z⟩

private theorem phiNec (u v w z s t : F) (i : s*t=1)
    (j : (u-s)*(v-t)=1) (k : (w-s)*(z-t)=1) :
    u*v*(w*z)*((u-w)*(v-z))+(v*w-z*u)*(v*w-z*u)=0 := by
  let d := v*w-z*u
  have a : s*d=u*w*(v-z) := by unfold d; grind
  have b : t*d=v*z*(w-u) := by unfold d; grind
  calc
    _ = 0-((s*d)*(t*d))+d*d := by rw [a,b]; unfold d; grind
    _ = 0 := by grind

theorem phiOn (a : on p c) (b : on q c) (e : on r c) : phi p q r = 0 := by
  unfold on at *
  rw [localPhi]
  exact phiNec _ _ _ _ (c.1-p.1) (c.2-p.2) (by grind) (by grind) (by grind)

def alternate (J : Realization F H) (t : X × Y × Z) :=
  other (J.q t.2.1) (J.r t.2.2) (J.c t.1 t.2.1 t.2.2)

def Off (J : Realization F H) :=
  ∀ x y z, H x y z → dist2 (J.q y) (J.r z) ≠ 4

theorem alternateOn (J : Realization F H) : B3.Alternate J (alternate J) := by
  intro x y z h
  have t := J.tri _ _ _ h
  exact otherOn t.2.1 t.2.2.1

theorem alternateReal (a : Table J S n) {x : X} {y : Y} {z : Z} (h : H x y z) :
    Physical S (alternate J (x,y,z)) :=
  Physical.other (a.second y) (a.third z)
    (physicalCenter (a.first x) (a.second y) (a.third z) (J.tri _ _ _ h))

theorem alternateNe (j : Off J) {x : X} {y : Y} {z : Z} (h : H x y z) :
    J.c x y z ≠ alternate J (x,y,z) :=
  otherNe (J.tri _ _ _ h).2.1 (j _ _ _ h)

end UnitCircleNetwork.D2

namespace UnitCircleNetwork.D2
open Lean.Grind Chords T4 T4.QE T4.QE.Packets B3 Cutting
variable {F X Y Z : Type} [Field F] {S : RealSlice F} {H : X → Y → Z → Prop}
  {J : Realization F H} {n m t M : Nat}
  {p q r c : Pt F}

def Price (S : RealSlice F) (n m : Nat) :=
  ∀ {X Y Z : Type} {H : X → Y → Z → Prop} {J : Realization F H}
    {b : X → Pt F} {a : X × Y × Z → Pt F}, Table J S n → Partner J S b a →
      AtMost (entries H) m

theorem priced [IsCharP F 0] (D : Grid.Split S) (big : Large F) :
    ∃ t M, 0<t ∧ ∀ n, 0<n → ∃ m, m^t*n ≤ M^t*(n^2)^t ∧ Price S n m := by
  obtain ⟨s,C,ps,c⟩ := partner D big
  refine ⟨s,C,ps,?_⟩
  intro n pn
  obtain ⟨m,h,_,u⟩ := Occ.largest (fun j => j^s*n ≤ C^s*(n^2)^s)
    (by change (0:Nat)^s*n ≤ _; rw [Nat.zero_pow ps,Nat.zero_mul]; exact Nat.zero_le _) (C*n^2)
  refine ⟨m,h,?_⟩
  intro X Y Z H J b a tab alt
  obtain ⟨l,q,z⟩ := c tab alt
  apply q.increase
  exact u l (Occ.unpack _ _ _ ps (by rw [Nat.mul_pow]; exact Nat.le_trans (Nat.le_mul_of_pos_right _ pn) z)) z

def chosen (J : Realization F H) (b : X → Pt F) (x : X) (y : Y) (z : Z) :=
  H x y z ∧ on (b x) (alternate J (x,y,z))

theorem choiceSize (a : Table J S n) (o : Off J) (h : Price S n m)
    (b : X → Pt F) (r : ∀ x, Physical S (b x)) :
    AtMost (entries (chosen J b)) m := by
  let W : Realization F (chosen J b) := {
    p := J.p
    q := J.q
    r := J.r
    c := J.c
    tri := fun _ _ _ e => J.tri _ _ _ e.1
    distinct := fun _ _ _ _ _ _ e f => J.distinct _ _ _ _ _ _ e.1 f.1 }
  have tab : Table W S n :=
    ⟨⟨a.sep.p,a.sep.q,a.sep.r⟩,a.first,a.second,a.third,
      ⟨fun u v => a.lat.x u.1 v.1,fun u v => a.lat.y u.1 v.1,fun u v => a.lat.z u.1 v.1⟩,
      a.xs,a.ys,a.zs,a.pos⟩
  exact h tab (b:=b) (a:=alternate J)
    ⟨fun _ _ _ e => alternateOn J _ _ _ e.1,fun _ _ _ e => e.2,r,
      fun _ _ _ e => alternateNe o e.1⟩

private theorem select {d : Nat} {P : Pt F → Prop} (s : RealSlice F)
    (a : AtMost P d) :
    ∃ b : Fin d → Pt F, (∀ i, Physical s (b i)) ∧
      ∀ c, P c → Physical s c → ∃ i, b i=c := by
  classical
  obtain ⟨f,g⟩ := a
  let Q (i : Fin d) := ∃ c : { x // P x }, f c=i ∧ Physical s c.val
  let b (i : Fin d) := if h : Q i then h.choose.val else ((0,0) : Pt F)
  refine ⟨b,?_,?_⟩
  · intro i
    unfold b
    split
    · rename_i h; exact h.choose_spec.2
    · exact (Grid.starZero s).symm
  · intro c z u
    let x : {x // P x} := ⟨c,z⟩
    have v : Q (f x) := ⟨x,rfl,u⟩
    refine ⟨f x,?_⟩
    unfold b
    rw [dif_pos v]
    exact congrArg Subtype.val (g v.choose_spec.1)

theorem assignedSize (a : Table J S n) (o : Off J) (h : Price S n m)
    {d : Nat} {P : X → Pt F → Prop} (b : ∀ x, AtMost (P x) d) :
    AtMost (fun t : X×Y×Z => entries H t ∧
      ∃ c, P t.1 c ∧ Physical S c ∧ on c (alternate J t)) (d*m) := by
  have f (x : X) := select S (b x)
  let q (i : Fin d) (x : X) := (f x).choose i
  have u := AtMost.exists_fin (fun i => entries (chosen J (q i))) (m:=m)
    (fun i => choiceSize a o h (q i) (fun x => (f x).choose_spec.1 i))
  apply u.weaken
  rintro t ⟨e,c,w,s,t'⟩
  obtain ⟨i,r⟩ := (f t.1).choose_spec.2 _ w s
  exact ⟨i,e,show on (q i t.1) (alternate J t) from (show q i t.1=c from r).symm ▸ t'⟩

abbrev Star (X Y Z : Type) := X × (Y × Z) × (Y × Z) × Y × Z
def live (H : X → Y → Z → Prop) (w : Star X Y Z) :=
  H w.1 w.2.1.1 w.2.1.2 ∧ H w.1 w.2.2.1.1 w.2.2.1.2 ∧ H w.1 w.2.2.2.1 w.2.2.2.2

def alpha (J : Realization F H) (x : X) (e : Y × Z) := alternate J (x,e)
def ordered (J : Realization F H) (w : Star X Y Z) :=
  live H w ∧ phi (alpha J w.1 w.2.1) (alpha J w.1 w.2.2.1) (alpha J w.1 w.2.2.2)=0

def prepay (J : Realization F H) (S : RealSlice F)
    (P : Y → Y → X → Pt F → Prop) (w : Star X Y Z) :=
  live H w ∧ ∃ c, P w.2.1.1 w.2.2.1.1 w.1 c ∧ Physical S c ∧ on c (alpha J w.1 w.2.2.2)

theorem prepaySize (a : Table J S n) (o : Off J) (h : Price S n m)
    {d : Nat} {P : Y → Y → X → Pt F → Prop} (b : ∀ i j x, AtMost (P i j x) d) :
    AtMost (prepay J S P) (n*n*(d*m)) := by
  let enc (w : Star X Y Z) := ((w.2.1.1,w.2.2.1.1),(w.1,w.2.2.2))
  have lim := Pairing.cap a.ys (fun _ => True)
  have all := Pairing.capRows lim (fun _ : Y×Y => True) (fun _ => lim)
  let R (ij : Y×Y) (t : X×Y×Z) :=
    entries H t ∧ ∃ c, P ij.1 ij.2 t.1 c ∧ Physical S c ∧ on c (alternate J t)
  obtain ⟨f,inj⟩ := T4.rows (Q:=R) all (fun ij _ => assignedSize a o h (b ij.1 ij.2))
  have r (x : {w // prepay J S P w}) :
      True ∧ R (enc x.val).1 (enc x.val).2 :=
    ⟨trivial,x.property.1.2.2,x.property.2⟩
  refine ⟨fun x => f ⟨enc x.val,r x⟩,?_⟩
  rintro ⟨⟨x,⟨i,u⟩,⟨j,v⟩,w⟩,h⟩ ⟨⟨x',⟨i',u'⟩,⟨j',v'⟩,w'⟩,h'⟩ e
  have g := congrArg Subtype.val (inj e)
  simp only [enc,Prod.mk.injEq] at g
  obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := g
  have t : u=u' := a.lat.z h.1.1 h'.1.1
  have s : v=v' := a.lat.z h.1.2.1 h'.1.2.1
  subst u' v'
  rfl

def commonKey (J : Realization F H) (i j : Y) (x : X) (c : Pt F) :=
  ∃ u v, H x i u ∧ H x j v ∧ centers (alpha J x (i,u)) (alpha J x (j,v)) c

theorem keySize (a : Table J S n) (i j : Y) (x : X) :
    AtMost (commonKey J i j x) 2 := by
  by_cases b : ∃ c, commonKey J i j x c
  · obtain ⟨_,u,v,r,s,_⟩ := b
    apply (centerCount (alpha J x (i,u)) (alpha J x (j,v))).weaken
    rintro c ⟨u',v',p,q,h⟩
    rw [a.lat.z r p,a.lat.z s q]
    exact h
  exact AtMost.byCode (fun _ => 0) (fun x _ e _ _ => False.elim (b ⟨x,e⟩))

def same (J : Realization F H) (w : Star X Y Z) :=
  live H w ∧ alpha J w.1 w.2.1 = alpha J w.1 w.2.2.2

theorem sameSize (a : Table J S n) (o : Off J) (h : Price S n m) :
    AtMost (same J) (n*n*(1*m)) := by
  let U (i _ : Y) (_ : X) (p : Pt F) := p=J.q i
  have t (i j : Y) (x : X) : AtMost (U i j x) 1 :=
    AtMost.byCode (fun _ => 0) (fun _ _ u v _ => Eq.trans u v.symm)
  apply (prepaySize a o h t).weaken
  rintro ⟨x,e,f,g⟩ ⟨v,w⟩
  exact ⟨v,J.q e.1,rfl,a.second _,w ▸ (alternateOn J _ _ _ v.1).1⟩

def rotate (w : Star X Y Z) : Star X Y Z := (w.1,w.2.2.1,w.2.2.2,w.2.1)

theorem rotateInj : Function.Injective (rotate (X:=X) (Y:=Y) (Z:=Z)) :=
  fun _ _ e => congrArg (fun w => rotate (rotate w)) e

theorem orderedCap (a : Table J S n) (o : Off J) (h : Price S n m) :
    AtMost (ordered J) (5*m*n^2) := by
  have b := sameSize a o h
  have rotateOn {P : Star X Y Z → Prop} {k : Nat} (p : AtMost P k) :
      AtMost (fun w => P (rotate w)) k :=
    AtMost.pull rotate rotateInj (fun _ h => h) p
  have k := prepaySize a o h (keySize a)
  apply (((b.union (rotateOn b)).union (rotateOn (rotateOn b))).union k).increase
    (Nat.le_of_eq (by grind)) |>.weaken
  rintro ⟨x,u,v,w⟩ ⟨⟨j,t,f⟩,l⟩
  by_cases r : alpha J x u=alpha J x w
  · exact .inl (.inl (.inl ⟨⟨j,t,f⟩,r⟩))
  by_cases s : alpha J x u=alpha J x v
  · exact .inl (.inl (.inr ⟨⟨t,f,j⟩,s.symm⟩))
  by_cases z : alpha J x v=alpha J x w
  · exact .inl (.inr ⟨⟨f,j,t⟩,z.symm⟩)
  obtain ⟨c,g,b⟩ := phiCenter (alternateReal a j) (alternateReal a t)
    (alternateReal a f) s z r l
  exact .inr ⟨⟨j,t,f⟩,c,⟨_,_,j,t,s,g.1,g.2.1⟩,b,reverseOn g.2.2.1⟩

theorem orderedBound [IsCharP F 0] (D : Grid.Split S) (big : Large F) :
    ∃ t M : Nat, 0<t ∧ ∀ {X Y Z : Type} {H : X → Y → Z → Prop}
      {J : Realization F H} {n : Nat}, Table J S n → Off J →
        ∃ L, AtMost (ordered J) L ∧ L^t*n ≤ M^t*(n^4)^t := by
  obtain ⟨t,M,p,b⟩ := priced D big
  refine ⟨t,5*M,p,?_⟩
  intro X Y Z H J n a o
  obtain ⟨m,w,tb⟩ := b n a.pos
  refine ⟨_,orderedCap a o tb,?_⟩
  calc
    _ = (5*n^2)^t*(m^t*n) := by
      rw [←Nat.mul_assoc,←Nat.mul_pow,Nat.mul_right_comm 5]
    _ ≤ (5*n^2)^t*(M^t*(n^2)^t) := Nat.mul_le_mul_left _ w
    _ = _ := by
      rw [←Nat.mul_pow,←Nat.mul_pow,←Nat.mul_pow]
      rw [show n^4=n^2*n^2 from Nat.pow_add _ 2 2];congr 1;ac_rfl

end UnitCircleNetwork.D2

namespace UnitCircleNetwork.D2
open Lean.Grind Chords T4 T4.QE T4.QE.Packets B3 Cutting
variable {F X Y Z : Type} [Field F] {S : RealSlice F} {H : X → Y → Z → Prop}
  {J : Realization F H} {n m t M : Nat}
  {p q r c : Pt F}

def distinct (w : Star X Y Z) :=
  w.2.1≠w.2.2.1 ∧ w.2.1≠w.2.2.2 ∧ w.2.2.1≠w.2.2.2

def unordered (J : Realization F H) (u : X × (Y × Z → Prop)) :=
  ∃ a b c : Y×Z, ordered J (u.1,a,b,c) ∧ distinct (u.1,a,b,c) ∧
    u.2 = (fun x => x=a ∨ x=b ∨ x=c)

theorem unorderedCount {L : Nat} (a : AtMost (ordered J) L) :
    AtMost (unordered J) L := by
  let f (w : Star X Y Z) : X × (Y × Z → Prop) :=
    (w.1,fun x => x=w.2.1 ∨ x=w.2.2.1 ∨ x=w.2.2.2)
  have h := a.proj (Q:=fun w u => u=f w) (m:=1)
    (fun _ _ => AtMost.byCode (fun _ => 0) (fun _ _ h g _ => h.trans g.symm))
  rw [Nat.mul_one] at h
  exact h.weaken (by rintro u ⟨x,y,z,r,_,t⟩; exact ⟨_,r,Prod.ext rfl t⟩)

theorem allCounts [IsCharP F 0] (D : Grid.Split S) (big : Large F) :
    ∃ t M : Nat, 0<t ∧ ∀ {X Y Z : Type} {H : X → Y → Z → Prop}
      {J : Realization F H} {n : Nat}, Table J S n → Off J →
        ∃ L, L^t*n ≤ M^t*(n^4)^t ∧ AtMost (ordered J) L ∧
          AtMost (fun w => ordered J w ∧ distinct w) L ∧ AtMost (unordered J) L := by
  obtain ⟨s,C,p,u⟩ := orderedBound D big
  refine ⟨s,C,p,?_⟩
  intro X Y Z H J n a o
  obtain ⟨L,h,b⟩ := u a o
  exact ⟨L,b,h,h.weaken (fun _ t => t.1),unorderedCount h⟩

end UnitCircleNetwork.D2
