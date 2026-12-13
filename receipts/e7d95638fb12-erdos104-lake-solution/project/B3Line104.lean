import Fixed104
/- Specialize a free scalar at a prescribed point. Nonzero residues can
be inverted. Any square root of a regular element is regular. This is
all that is needed here; no valuation extension theorem is used. -/
namespace UnitCircleNetwork.B3
open Lean.Grind Chords Chords.Jets E104Extension
variable {F : Type} [Field F] {G H : Pred (F × F)}
  {x y u v a b r s : F} {k : Base F}

structure Red (G : Pred (F × F)) : Prop where
  one : G (1,1)
  sub : ∀ {x y a b}, G (x,y) → G (a,b) → G (x-a,y-b)
  mul : ∀ {x y a b}, G (x,y) → G (a,b) → G (x*a,y*b)
  null : ∀ {y}, G (0,y) → y=0

def MaxRed (G : Pred (F × F)) := ∀ H, Red H → E104Extension.Sub G H → E104Extension.Sub H G

theorem Red.zero (g : Red G) : G (0,0) := by
  have h := g.sub g.one g.one
  rwa [show (1:F)-1=0 by grind] at h

theorem Red.add (g : Red G) (z : G (x,y)) (w : G (u,v)) : G (x+u,y+v) := by
  have h := g.sub z (g.sub g.zero w)
  rwa [show x-(0-u)=x+u by grind,show y-(0-v)=y+v by grind] at h

theorem Red.unique (g : Red G) (z : G (x,y)) (w : G (x,v)) : y=v := by
  have h := g.sub z w
  rw [show x-x=0 by grind] at h
  have e := g.null h
  grind

theorem Red.nz (g : Red G) (z : G (x,y)) (e : y≠0) : x≠0 :=
  fun h => e (g.null (h ▸ z))

theorem Red.complete (g : Red G) :
    ∃ H, Red H ∧ E104Extension.Sub G H ∧ MaxRed H := by
  apply maximal Red g
  intro W start chain good
  obtain ⟨V,e⟩ := start
  refine ⟨⟨V,e,(good _ e).one⟩,?_,?_,?_⟩
  · intro a b c d p q
    obtain ⟨I,u,i,j⟩ := Extension.chainPair chain p q
    exact ⟨I,u,(good _ u).sub i j⟩
  · intro a b c d p q
    obtain ⟨I,u,i,j⟩ := Extension.chainPair chain p q
    exact ⟨I,u,(good _ u).mul i j⟩
  · rintro y ⟨I,u,p⟩; exact (good _ u).null p

def denom (G : Pred (F × F)) (z : F × F) :=
  ∃ a b, G (a,b) ∧ b≠0 ∧ G (a*z.1,b*z.2)

theorem Red.inv (g : Red G) (m : MaxRed G)
    (h : G (x,y)) (ny : y≠0) : G (x⁻¹,y⁻¹) := by
  have i : E104Extension.Sub G (denom G) := by
    rintro ⟨a,b⟩ e
    exact ⟨_,_,g.one,by grind,g.mul g.one e⟩
  have t : Red (denom G) := by
    refine ⟨i g.one,?_,?_,?_⟩
    · rintro a b c d ⟨s,t,st,p,z⟩ ⟨u,v,uv,q,w⟩
      refine ⟨_,_,g.mul st uv,by grind,?_⟩
      change G (s*u*(a-c),t*v*(b-d))
      rw [show s*u*(a-c)=u*(s*a)-s*(u*c) by grind,
          show t*v*(b-d)=v*(t*b)-t*(v*d) by grind]
      exact g.sub (g.mul uv z) (g.mul st w)
    · rintro a b c d ⟨s,t,st,p,z⟩ ⟨u,v,uv,q,w⟩
      refine ⟨_,_,g.mul st uv,by grind,?_⟩
      change G (s*u*(a*c),t*v*(b*d))
      rw [show s*u*(a*c)=s*a*(u*c) by grind,show t*v*(b*d)=t*b*(v*d) by grind]
      exact g.mul z w
    · rintro c ⟨a,b,_,u,w⟩
      change G (a*0,b*c) at w
      rw [show a*0=0 by grind] at w
      have q := g.null w
      grind
  refine m _ t i ⟨_,_,h,ny,?_⟩
  change G (x*x⁻¹,y*y⁻¹)
  rw [Field.mul_inv_cancel (g.nz h ny),Field.mul_inv_cancel ny]
  exact g.one

end UnitCircleNetwork.B3
namespace UnitCircleNetwork.B3
open Lean.Grind Chords Chords.Jets E104Extension
variable {F : Type} [Field F] {G H : Pred (F × F)}
  {x y u v a b r s : F} {k : Base F}

def quad (G : Pred (F × F)) (r s : F) (z : F × F) :=
  ∃ x y a b, G (x,y) ∧ G (a,b) ∧ z.1=x+a*r ∧ z.2=y+b*s

theorem Red.quadExt (g : Red G) (f : G (r*r,s*s))
    (law : ∀ {x y a b}, G (x,y) → G (a,b) → x+a*r=0 → y+b*s=0) :
    Red (quad G r s) ∧ E104Extension.Sub G (quad G r s) ∧ quad G r s (r,s) := by
  have i : E104Extension.Sub G (quad G r s) := by
    rintro ⟨a,b⟩ h
    exact ⟨_,_,_,_,h,g.zero,show a=a+0*r by grind,show b=b+0*s by grind⟩
  refine ⟨⟨i g.one,?_,?_,?_⟩,i,_,_,_,_,g.zero,g.one,show r=0+1*r by grind,
    show s=0+1*s by grind⟩
  · rintro x y u v ⟨a,b,c,d,q,k,p,h⟩ ⟨e,i,j,l,t,m,w,z⟩
    refine ⟨_,_,_,_,g.sub q t,g.sub k m,?_,?_⟩ <;> simp only at * <;> grind
  · rintro x y u v ⟨a,b,c,d,q,k,p,h⟩ ⟨e,i,j,l,t,m,w,z⟩
    refine ⟨_,_,_,_,g.add (g.mul q t) (g.mul (g.mul k m) f),
      g.add (g.mul q m) (g.mul k t),?_,?_⟩ <;> simp only at * <;> grind
  · rintro y ⟨a,b,c,d,q,k,p,h⟩
    exact h.trans (law q k p.symm)

theorem sqrtExists (cl : T3Fiber.Closed F) (t : F) : ∃ x, x*x=t := by
  obtain ⟨x,h⟩ := cl 1 (by grind) (0-t) [0]
  simp only [T3Fiber.ev] at h
  exact ⟨x,by grind⟩

theorem Red.extendRoot (g : Red G) (cl : T3Fiber.Closed F) (h : G (r*r,v)) :
    ∃ s, s*s=v ∧ Red (quad G r s) ∧ E104Extension.Sub G (quad G r s) ∧
      quad G r s (r,s) := by
  by_cases m : ∃ x y a b, G (x,y) ∧ G (a,b) ∧ x+a*r=0 ∧ b≠0
  · obtain ⟨x,y,a,b,w,u,e,nb⟩ := m
    let s := (0-y)*b⁻¹
    have z : y*y=b*b*v :=
      g.unique (g.mul w w) (by rw [show x*x=a*a*(r*r) by grind]; exact g.mul (g.mul u u) h)
    have i := Field.mul_inv_cancel nb
    have o : s*s=v := by unfold s;grind
    refine ⟨s,o,g.quadExt (s:=s) (by rwa [o]) ?_⟩
    intro c d p q k j l
    have t : d*b=y*q :=
      g.unique (g.mul k u) (by rw [show c*a=x*p by grind];exact g.mul w j)
    unfold s;grind
  · obtain ⟨s,t⟩ := sqrtExists cl v
    refine ⟨s,t,g.quadExt (s:=s) (by rwa [t]) ?_⟩
    intro x y a b w u e
    have b0 : b=0 := Classical.byContradiction (fun n => m ⟨_,_,_,_,w,u,e,n⟩)
    have z : y*y=b*b*v :=
      g.unique (g.mul w w) (by rw [show x*x=a*a*(r*r) by grind];exact g.mul (g.mul u u) h)
    grind

theorem Red.root (g : Red G) (m : MaxRed G)
    (cl : T3Fiber.Closed F) (h : G (r*r,v)) : ∃ s, G (r,s) ∧ s*s=v := by
  obtain ⟨s,p,j,w,q⟩ := g.extendRoot cl h
  exact ⟨s,m _ j w q,p⟩

end UnitCircleNetwork.B3
namespace UnitCircleNetwork.B3
open Lean.Grind Chords Chords.Jets E104Extension
variable {F : Type} [Field F] {G H : Pred (F × F)}
  {x y u v a b r s : F} {k : Base F}


open Transfer

def diagonal (k : Base F) : Pred (F × F) := fun t => k.mem t.1 ∧ t.1=t.2

theorem diagonal.iso (k : Base F) : Iso (diagonal k) := by
  refine ⟨⟨k.one,rfl⟩,?_,?_,?_⟩
  · rintro a b c d ⟨p,q⟩ ⟨s,t⟩; exact ⟨k.sub p s,by simp only at *;grind⟩
  · rintro a b c d ⟨p,q⟩ ⟨s,t⟩; exact ⟨k.mul p s,by simp only at *;grind⟩
  · rintro a b ⟨_,q⟩; change a=b at q; rw [q]

theorem specialize (fre : ¬Dep k 0 x) (y : F) :
    ∃ G, Red G ∧ MaxRed G ∧ Fix G k ∧ G (x,y) := by
  have i := diagonal.iso k
  have j : Red (Poly (diagonal k) x y) := by
    refine ⟨Poly.co i.one,fun a b => Poly.sub i a b,fun a b => Poly.mul i a b,?_⟩
    rintro z ⟨n,t⟩
    change Steps (diagonal k) x y n 0 z at t
    obtain ⟨l,_,m,p,q⟩ := t.source i
    apply Classical.byContradiction
    intro e
    exact fre ⟨l,fun a ha => .coeff (Extension.coeff (m _ ha)).choose_spec.1,q e,p⟩
  obtain ⟨H,h,n,m⟩ := j.complete
  exact ⟨H,h,m,fun {a} v => n (Poly.co (G:=diagonal k) ⟨v,rfl⟩),n (Poly.coord i)⟩

end UnitCircleNetwork.B3

/- Ramification parity for a finite tower obtained by adjoining square
roots of units. Orders are given as differences of natural numbers;
no complete valuation or power-series structure is needed. -/
namespace UnitCircleNetwork.B3
open Lean.Grind Chords Chords.Jets E104Extension
variable {F : Type} [Field F] {G H : Pred (F × F)}
  {x y u v a b r s : F} {k : Base F}


open E104Discr T3Fiber.Curve
variable {p : F} {K : E104Discr.Slice F}

structure Chart (G : Pred (F × F)) (p : F)  : Prop extends Red G where
  max : MaxRed G
  nonzero : p≠0
  atZero : G (p,0)

def IsUnit (G : Pred (F × F)) (x : F) := ∃ y, G (x,y) ∧ y≠0

def Normal (G : Pred (F × F)) (p x : F) :=
  x≠0 → ∃ u, IsUnit G u ∧ ∃ m n : Nat, x * p^m = u * p^n

def Smooth (G : Pred (F × F)) (p : F) (K : E104Discr.Slice F) :=
  ∀ {x}, K.mem x → Normal G p x

theorem Chart.unitMul (g : Chart G p) (h : IsUnit G x) (k : IsUnit G y) :
    IsUnit G (x*y) := by
  obtain ⟨_,a,e⟩ := h
  obtain ⟨_,b,f⟩ := k
  exact ⟨_,g.mul a b,by grind⟩

theorem Chart.unitDiv (g : Chart G p) (h : IsUnit G x) (k : IsUnit G y) :
    IsUnit G (x/y) := by
  obtain ⟨_,a,e⟩ := h
  obtain ⟨_,b,f⟩ := k
  rw [Field.div_eq_mul_inv]
  have := Field.mul_inv_cancel f
  exact ⟨_,g.mul a (g.inv g.max b f),by grind⟩

theorem Chart.normMul (g : Chart G p) (h : Normal G p x) (k : Normal G p y) :
    Normal G p (x*y) := by
  intro e
  obtain ⟨_,a,m,n,v⟩ := h (by grind)
  obtain ⟨_,b,i,j,w⟩ := k (by grind)
  exact ⟨_,g.unitMul a b,m+i,n+j,by rw [Semiring.pow_add,Semiring.pow_add];grind⟩

theorem Chart.normDiv (g : Chart G p) (h : Normal G p x) (k : Normal G p y) :
    Normal G p (x/y) := by
  intro e
  have ny : y≠0 := by intro t;rw [t,Field.div_eq_mul_inv,Field.inv_zero] at e;grind
  obtain ⟨s,a,m,n,v⟩ := h (by rw [Field.div_eq_mul_inv] at e;grind)
  obtain ⟨t,b,i,j,w⟩ := k ny
  have nt : t≠0 := g.nz b.choose_spec.1 b.choose_spec.2
  refine ⟨_,g.unitDiv a b,m+j,n+i,?_⟩
  rw [Semiring.pow_add,Semiring.pow_add]
  grind

theorem Chart.regPow (g : Chart G p) (n : Nat) : ∃ b, G (p^n,b) := by
  induction n with
  | zero => rw [Semiring.pow_zero];exact ⟨_,g.one⟩
  | succ n ih => rw [Semiring.pow_succ];exact ⟨_,g.mul ih.choose_spec g.atZero⟩

theorem Chart.powNz (g : Chart G p) (n : Nat) : p^n≠0 := by
  have := g.nonzero
  induction n with
  | zero => rw [Semiring.pow_zero];grind
  | succ n ih => rw [Semiring.pow_succ];grind

theorem Chart.direction (g : Chart G p) (h : Normal G p x) (e : x≠0) :
    (∃ c, G (x,c)) ∨ (∃ c, G (x⁻¹,c)) := by
  obtain ⟨u,⟨c,f,k⟩,m,n,w⟩ := h e
  by_cases z : m≤n
  · obtain ⟨b,i⟩ := g.regPow (n-m)
    have := g.powNz m
    rw [show n=m+(n-m) by omega,Semiring.pow_add] at w
    exact .inl ⟨_,(show u*p^(n-m)=x by grind) ▸ g.mul f i⟩
  · obtain ⟨b,i⟩ := g.regPow (m-n)
    have := g.powNz n
    have ax := Field.inv_mul_cancel e
    have au := Field.inv_mul_cancel (g.nz f k)
    rw [show m=n+(m-n) by omega,Semiring.pow_add] at w
    exact .inr ⟨_,(show u⁻¹*p^(m-n)=x⁻¹ by grind) ▸ g.mul (g.inv g.max f k) i⟩

end UnitCircleNetwork.B3
namespace UnitCircleNetwork.B3
open Lean.Grind Chords Chords.Jets E104Extension
variable {F : Type} [Field F] {G H : Pred (F × F)}
  {x y u v a b r s : F} {k : Base F}


open E104Discr T3Fiber.Curve
variable {p : F} {K : E104Discr.Slice F}

theorem Chart.noSimple (g : Chart G p) (hx : Normal G p x) (v : IsUnit G (x*x*p)) :
    False := by
  obtain ⟨s,b,e⟩ := v
  have nz := g.nz b e
  obtain ⟨u,⟨t,a,k⟩,m,n,l⟩ := hx (by grind)
  have h : (x*x*p)*p^(m+m) = (u*u)*p^(n+n+1) := by
    rw [Semiring.pow_succ,Semiring.pow_add,Semiring.pow_add];grind
  by_cases d : m≤n
  · let j := n+n-(m+m)
    obtain ⟨r,hj⟩ := g.regPow j
    rw [show n+n+1=m+m+(j+1) by unfold j;omega,Semiring.pow_add _ (m+m),Semiring.pow_succ] at h
    have nn := g.powNz (m+m)
    have f := g.mul (g.mul a a) (g.mul hj g.atZero)
    rw [show u*u*(p^j*p)=x*x*p by grind] at f
    have := g.unique b f;grind
  · let j := m+m-(n+n+1)-1
    obtain ⟨r,hj⟩ := g.regPow j
    rw [show m+m=n+n+1+(j+1) by unfold j;omega,Semiring.pow_add _ (n+n+1),Semiring.pow_succ _ j] at h
    have nn := g.powNz (n+n+1)
    have f := g.mul b (g.mul hj g.atZero)
    rw [show x*x*p*(p^j*p)=u*u by grind] at f
    have := g.unique (g.mul a a) f;grind

theorem unitNormal (p : F) (u : IsUnit G x) : Normal G p x :=
  fun _ => ⟨_,u,0,0,rfl⟩

theorem Chart.normEither [IsCharP F 0] (g : Chart G p)
    (h : Normal G p x) (l : G (y/x,v)) (nx : x≠0) :
    Normal G p (x+y) ∨ (x-y≠0 ∧ Normal G p (x-y)) := by
  by_cases d : 1+v≠0
  · left
    have u : IsUnit G (1+y/x) := ⟨_,g.add g.one l,d⟩
    rw [show x+y=x*(1+y/x) by grind]
    exact g.normMul h (unitNormal p u)
  · right
    have t : 1-v≠0 := by grind
    have u : IsUnit G (1-y/x) := ⟨_,g.sub g.one l,t⟩
    have n := g.nz (g.sub g.one l) t
    rw [show x-y=x*(1-y/x) by grind]
    exact ⟨by grind,g.normMul h (unitNormal p u)⟩

theorem Chart.normSum [IsCharP F 0] (g : Chart G p)
    (h : Normal G p x) (k : Normal G p y) (d : Normal G p (x*x-y*y)) :
    Normal G p (x+y) := by
  by_cases nx : x=0
  · rwa [nx,show (0:F)+y=y by grind]
  by_cases ny : y=0
  · rwa [ny,show x+(0:F)=x by grind]
  rcases g.direction (g.normDiv k h) (by grind) with ⟨c,m⟩ | ⟨c,m⟩
  · rcases g.normEither h m nx with t|⟨t,u⟩
    · exact t
    · rw [show x+y=(x*x-y*y)/(x-y) by grind]; exact g.normDiv d u
  · rw [show (y/x)⁻¹=x/y by grind] at m
    rcases g.normEither k m ny with t|⟨t,u⟩
    · rwa [show x+y=y+x by grind]
    · have z : Normal G p (y*y-x*x) := by
        rw [show y*y-x*x=(0-1)*(x*x-y*y) by grind]
        exact g.normMul (unitNormal p ⟨_,g.sub g.zero g.one,by grind⟩) d
      rw [show x+y=(y*y-x*x)/(y-x) by grind]
      exact g.normDiv z u

def extend (K : E104Discr.Slice F) (r : F) (h : K.mem (r*r)) : E104Discr.Slice F where
  mem := K.InQuad r
  zero := K.base K.zero
  one := K.base K.one
  add := fun x y => K.quadAdd x y
  sub := fun x y => K.quadSub x y
  mul := fun x y => K.quadMul (by rwa [show r^2=r*r by grind]) x y
  div := by
    intro x y a b
    by_cases n : y=0
    · rw [n,Field.div_eq_mul_inv,Field.inv_zero,show x*0=0 by grind]
      exact K.base K.zero
    · exact K.quadDiv (by rwa [show r^2=r*r by grind]) a b n

theorem Chart.extend [IsCharP F 0] (g : Chart G p) (z : Smooth G p K)
    (h : K.mem (r*r)) (u : IsUnit G r) :
    Smooth G p (B3.extend K r h) := by
  rintro x ⟨a,b,ca,cb,rfl⟩
  refine g.normSum (z ca) (g.normMul (z cb) (unitNormal p u)) (z ?_)
  rw [show b*r*(b*r)=b*b*(r*r) by grind]
  exact K.sub (K.mul ca ca) (K.mul (K.mul cb cb) h)

end UnitCircleNetwork.B3
namespace UnitCircleNetwork.B3
open Lean.Grind Chords Chords.Jets E104Extension
variable {F : Type} [Field F] {G H : Pred (F × F)}
  {x y u v a b r s : F} {k : Base F}


open E104Discr T3Fiber.Curve
variable {p : F} {K : E104Discr.Slice F}

open E104Plane.Paired 
variable {B : E104Plane.Coeff F}

theorem Chart.poly (g : Chart G p)
    (i : Transfer.Fix G (E104Plane.Chart.baseRing B)) {l : List F}
    (o : Over B l) : (∃ c, G (horner p l,c)) ∧ Normal G p (horner p l) := by
  induction l with
  | nil => exact ⟨⟨_,g.zero⟩,fun e => (e rfl).elim⟩
  | cons a l ih =>
    obtain ⟨⟨c,j⟩,t⟩ := ih o.tail
    have m := g.add (i (a:=a) (o _ List.mem_cons_self)) (g.mul g.atZero j)
    rw [show a+0*c=a by grind] at m
    refine ⟨⟨_,m⟩,?_⟩
    by_cases z : a=0
    · rw [horner,z,show 0+p*horner p l=p*horner p l by grind]
      refine g.normMul (fun _ => ⟨_,⟨_,g.one,by grind⟩,0,1,?_⟩) t
      grind
    · exact unitNormal p ⟨_,m,z⟩

def rational (B : E104Plane.Coeff F) (p : F) := (generated B (p,0)).slice genInv

theorem Chart.rational (g : Chart G p)
    (i : Transfer.Fix G (E104Plane.Chart.baseRing B)) : Smooth G p (B3.rational B p) := by
  rintro u ⟨v,w,n,h⟩
  change w.ev p 0≠0 at n
  change u*w.ev p 0=v.ev p 0 at h
  obtain ⟨l,a,t⟩ := lineRep v p
  obtain ⟨m,b,s⟩ := lineRep w p
  rw [show u=horner p l/horner p m by grind]
  exact g.normDiv (g.poly i a).2 (g.poly i b).2

def sign (K : E104Discr.Slice F) (r : F) : Pred (F × F) :=
  fun t => ∃ a b, K.mem a ∧ K.mem b ∧ t.1 = a+b*r ∧ t.2 = a-b*r

theorem sign.fixed (h : K.mem x) : sign K r (x,x) :=
  ⟨x,0,h,K.zero,show x=x+0*r by grind,show x=x-0*r by grind⟩

theorem sign.root (K : E104Discr.Slice F) (r : F) : sign K r (r,0-r) :=
  ⟨0,1,K.zero,K.one,show r=0+1*r by grind,show 0-r=0-1*r by grind⟩

theorem sign.iso (h : K.mem (r*r)) (e : ¬K.mem r) : Transfer.Iso (sign K r) := by
  refine ⟨fixed K.one,?_,?_,?_⟩
  · rintro x y v w ⟨a,b,s,t,j,l⟩ ⟨c,d,k,m,q,f⟩
    exact ⟨_,_,K.sub s k,K.sub t m,by simp only at *;grind,by simp only at *;grind⟩
  · rintro x y v w ⟨a,b,s,t,j,l⟩ ⟨c,d,k,m,q,f⟩
    exact ⟨_,_,K.add (K.mul s k) (K.mul (K.mul t m) h),K.add (K.mul s m) (K.mul t k),
      by simp only at *; grind,by simp only at *;grind⟩
  · rintro x y ⟨a,b,s,t,j,l⟩
    simp only at j l
    by_cases n : b=0
    · grind
    · constructor
      · intro ex
        exact (e (by rw [show r=(0-a)/b by grind];exact K.div (K.sub K.zero s) t)).elim
      · intro ey
        exact (e (by rw [show r=a/b by grind];exact K.div s t)).elim

theorem Chart.flip (g : Chart G p) (z : Smooth G p K)
    (h : K.mem (r*r)) (u : IsUnit G (r*r*p)) :
    ∃ H, Transfer.Iso H ∧ Transfer.Max H ∧ (∀ {x}, K.mem x → H (x,x)) ∧ H (r,0-r) := by
  obtain ⟨H,i,j,m⟩ := (sign.iso h (fun c => g.noSimple (z c) u)).complete
  exact ⟨H,i,m,fun v => j (sign.fixed v),j (sign.root K r)⟩

end UnitCircleNetwork.B3

/- Chord radicals and their residues on vertical and horizontal lines. -/
namespace UnitCircleNetwork.B3
open Lean.Grind Chords Chords.Jets E104Extension
variable {F : Type} [Field F] {G H : Pred (F × F)} {k : Base F}
  {p q r z w a b x y s t : F} {X Y Z U V A B C D : Pt F}
  {K : E104Discr.Slice F}

def Rad (x y r : F) := r*r*y=x*(x*y-4)

def rx (X A C : Pt F) := 2*C.1-X.1-A.1
def ry (X A C : Pt F) := X.2+A.2-2*C.2

theorem radX (h : centers X A C) : Rad (X.1-A.1) (X.2-A.2) (rx X A C) := by
  obtain ⟨_,q,s⟩ := h
  have u := chordX q s
  unfold Rad rx
  grind

theorem radY (h : centers X A C) : Rad (X.2-A.2) (X.1-A.1) (ry X A C) := by
  obtain ⟨_,q,s⟩ := h
  have u := chordX (p:=(X.2,X.1)) (q:=(A.2,A.1)) (c:=(C.2,C.1))
    (by unfold on at *;simp only;grind) (by unfold on at *;simp only;grind)
  simp only at u
  unfold Rad ry
  grind

def Reg (G : Pred (F × F)) (x : F) := ∃ a, G (x,a)

theorem Red.two (g : Red G) : G (2,2) := by
  have h := g.add g.one g.one
  rwa [show (1:F)+1=2 by grind] at h

theorem Red.four (g : Red G) : G (4,4) := by
  have h := g.add g.two g.two
  rwa [show (2:F)+2=4 by grind] at h

theorem Red.div (g : Red G) (m : MaxRed G) (h : G (x,a)) (j : G (y,b))
    (n : b≠0) : G (x/y,a/b) := by
  rw [Field.div_eq_mul_inv,Field.div_eq_mul_inv]
  exact g.mul h (g.inv m j n)

theorem Red.half [IsCharP F 0] (g : Red G) (m : MaxRed G) (h : G (2*x,y)) :
    G (x,y/2) := by
  have s := g.div m h g.two (by grind)
  rwa [show 2*x/2=x by grind] at s

theorem Rad.square (h : Rad x y r) (n : y≠0) : r*r=x*(x*y-4)/y := by
  unfold Rad at h;grind

theorem Rad.reg (u : Rad x y r) (g : Red G) (m : MaxRed G)
    (cl : T3Fiber.Closed F) (h : G (x,a)) (j : G (y,b)) (n : b≠0) :
    ∃ t, G (r,t) ∧ Rad a b t := by
  have v := g.div m (g.mul h (g.sub (g.mul h j) g.four)) j n
  rw [←u.square (g.nz j n)] at v
  obtain ⟨t,v,e⟩ := g.root m cl v
  exact ⟨_,v,by unfold Rad;grind⟩

theorem Rad.nonreg [IsCharP F 0] (u : Rad x y r) (g : Red G)
    (h : G (x,a)) (j : G (y,0)) (n : a≠0) : ¬Reg G r := by
  rintro ⟨t,v⟩
  have w := g.mul (g.mul v v) j
  rw [show r*r*y=x*(x*y-4) from u] at w
  have := g.unique w (g.mul h (g.sub (g.mul h j) g.four))
  grind

theorem Rad.recover (u : Rad x y r) (g : Red G) (m : MaxRed G)
    (cl : T3Fiber.Closed F) (h : Reg G r) (j : G (y,b)) (n : b≠0) : Reg G x := by
  obtain ⟨c,h⟩ := h
  have ny := g.nz j n
  have z := g.div m g.two j n
  have v := g.add (g.mul h h) (g.mul z z)
  rw [show r*r+2/y*(2/y)=(x-2/y)*(x-2/y) by unfold Rad at u;grind] at v
  obtain ⟨t,v,_⟩ := g.root m cl v
  have w := g.add v z
  rw [show x-2/y+2/y=x by grind] at w
  exact ⟨_,w⟩

theorem Rad.slice (u : Rad x y r) (h : K.mem x) (j : K.mem y) (n : y≠0) :
    K.mem (r*r) := by
  rw [u.square n]
  have q : K.mem 4 := by rw [show (4:F)=2+2 by grind];exact K.add K.two K.two
  exact K.div (K.mul h (K.sub (K.mul h j) q)) j

end UnitCircleNetwork.B3
namespace UnitCircleNetwork.B3
open Lean.Grind Chords Chords.Jets E104Extension
variable {F : Type} [Field F] {G H : Pred (F × F)} {k : Base F}
  {p q r z w a b x y s t : F} {X Y Z U V A B C D : Pt F}
  {K : E104Discr.Slice F}

def Ground (k : Base F) (A : Pt F) := k.mem A.1 ∧ k.mem A.2

theorem Ground.mem (h : Ground k A) : Over k A :=
  ⟨(Gen.coeff h.1).dep,(Gen.coeff h.2).dep⟩

theorem outsideX (t : PlaneFree k X) (m : k.mem a) : X.1≠a := by
  intro e;exact t.2 (e ▸ (Gen.coeff (x:=X.2) m).dep)

theorem outsideY (t : PlaneFree k X) (m : k.mem a) : X.2≠a := by
  intro e;exact t.1 (e ▸ (Gen.coeff (x:=X.1) m).dep)

structure Line (G : Pred (F × F)) (k : Base F) (X : Pt F) (b : F)
    : Prop extends Chart G (X.2-b) where
  free : PlaneFree k X
  label : k.mem b
  fix : Transfer.Fix G k
  left : G (X.1,X.1)
  right : G (X.2,b)

def horizontal (k : Base F) (X : Pt F) (b : F) :=
  rational (E104Plane.Paired.ringOf (hull k [X.1])) (X.2-b)

theorem line (t : PlaneFree k X) (m : k.mem b) :
    ∃ G, Line G k X b ∧ Smooth G (X.2-b) (horizontal k X b) := by
  have u : ¬Dep (hull k [X.1]) 0 X.2 := fun q => t.1 (single_iff.mp q)
  obtain ⟨G,g,j,i,h⟩ := specialize u b
  have m' := g.sub h (i (hull.left m))
  rw [show b-b=0 by grind] at m'
  have q : Chart G (X.2-b) := ⟨g,j,by have := outsideY t m;grind,m'⟩
  exact ⟨G,⟨q,t,m,fun e => i (hull.left e),i (hull.right List.mem_cons_self),h⟩,
    q.rational (B:=E104Plane.Paired.ringOf (hull k [X.1])) i⟩

theorem horizBase (e : k.mem a) : (horizontal k X b).mem a :=
  T3Fiber.Curve.Fraction.coeff (hull.left e)

theorem horizX : (horizontal k X b).mem X.1 :=
  T3Fiber.Curve.Fraction.coeff (hull.right List.mem_cons_self)

theorem horizY (e : k.mem b) : (horizontal k X b).mem X.2 := by
  have t : (horizontal k X b).mem (X.2-b) := T3Fiber.Curve.Fraction.poly .x
  have h := (horizontal k X b).add t (horizBase e)
  rwa [show X.2-b+b=X.2 by grind] at h

theorem Line.off [IsCharP F 0] (g : Line G k X b)
    (a : Ground k A) (n : b≠A.2) :
    (X.1-A.1)*(b-A.2)≠4 := by
  intro z
  have nz : b-A.2≠0 := by grind
  have j : Dep k 0 X.1 := (show A.1+4*(b-A.2)⁻¹=X.1 by have := Field.mul_inv_cancel nz; grind) ▸
    (Gen.coeff (x:=(0:F)) (k:=k) a.1).dep.add
    ((Gen.coeff (k:=k) (show k.mem 4 by
      have e := k.add (k.add k.one k.one) (k.add k.one k.one)
      rwa [show (1:F)+1+(1+1)=4 by grind] at e)).dep.mul
        ((Gen.coeff (k.sub g.label a.2)).dep.inv nz))
  exact g.free.2 ((j.over hull.left ((hull k [X.2]).zero)) |> single_iff.mp)

theorem Line.unit [IsCharP F 0] (g : Line G k X b)
    (cl : T3Fiber.Closed F) (a : Ground k A) (n : b≠A.2)
    (h : centers X A C) : IsUnit G (rx X A C) := by
  obtain ⟨v,q,t⟩ := (radX h).reg g.toRed g.max cl
    (g.sub g.left (g.fix a.1)) (g.sub g.right (g.fix a.2)) (by grind)
  have := g.off a n
  have := outsideX g.free a.1
  exact ⟨_,q,by unfold Rad at t;grind⟩

theorem Line.pole [IsCharP F 0] (g : Line G k X A.2)
    (a : Ground k A) (h : centers X A C) : IsUnit G (rx X A C*rx X A C*(X.2-A.2)) := by
  rw [show rx X A C*rx X A C*(X.2-A.2)=(X.1-A.1)*((X.1-A.1)*(X.2-A.2)-4) from radX h]
  have u := g.sub g.left (g.fix a.1)
  have := outsideX g.free a.1
  exact ⟨_,g.mul u (g.sub (g.mul u g.atZero) g.four),by grind⟩

end UnitCircleNetwork.B3
namespace UnitCircleNetwork.B3
open Lean.Grind Chords Chords.Jets E104Extension
variable {F : Type} [Field F] {G H : Pred (F × F)} {k : Base F}
  {p q r z w a b x y s t : F} {X Y Z U V A B C D : Pt F}
  {K : E104Discr.Slice F}

/- A one-way paired step, and the same condition with both orientations.
The reverse direction supplies genericity of intermediate points. -/
def Beam (A B X Y C D : Pt F) :=
  centers X A C ∧ centers X B D ∧ X.1+Y.1=C.1+D.1 ∧ X.2+Y.2=C.2+D.2

def Route (A B X Y : Pt F) := ∃ C D, Beam A B X Y C D
def Step (A B X Y : Pt F) := Route A B X Y ∧ Route A B Y X

theorem Beam.swap (e : Beam A B X Y C D) : Beam B A X Y D C :=
  ⟨e.2.1,e.1,by rw [e.2.2.1];grind,by rw [e.2.2.2];grind⟩

theorem Route.swap (e : Route A B X Y) : Route B A X Y := by
  obtain ⟨_,_,u⟩ := e;exact ⟨_,_,u.swap⟩

theorem Step.swap (e : Step A B X Y) : Step B A X Y :=
  ⟨e.1.swap,e.2.swap⟩

theorem Beam.sumX (e : Beam A B X Y C D) :
    2*Y.1=A.1+B.1+rx X A C+rx X B D := by
  have := e.2.2.1;unfold rx;grind

theorem Beam.sumY (e : Beam A B X Y C D) :
    2*Y.2=A.2+B.2-ry X A C-ry X B D := by
  have := e.2.2.2;unfold ry;grind

theorem Route.over (e : Route A B X Y) (a : Ground k A) (b : Ground k B)
    (hx : Over k X) : Over k Y := by
  obtain ⟨c,d,q,s,i,j⟩ := e
  have u := hx.center a.mem q
  have v := hx.center b.mem s
  rw [Over,show Y.1=c.1+d.1-X.1 by grind,show Y.2=c.2+d.2-X.2 by grind]
  exact ⟨(u.1.add v.1).sub hx.1,(u.2.add v.2).sub hx.2⟩

theorem Route.hold [IsCharP F 0] (e : Route A B X Y) (a : Ground k A) (b : Ground k B)
    (W : Motion F) (h : Kills k W) (hx : W.atPt X=(0,0)) : W.atPt Y=(0,0) := by
  obtain ⟨c,d,q,s,i,j⟩ := e
  have u := T3Fiber.Curve.fixedCenter charZero q.2.1 q.2.2 q.1 hx
    (Prod.ext (h a.1) (h a.2))
  have v := T3Fiber.Curve.fixedCenter charZero s.2.1 s.2.2 s.1 hx
    (Prod.ext (h b.1) (h b.2))
  have z := congrArg W.d i
  have t := congrArg W.d j
  simp only [W.add,Motion.atPt,Prod.mk.injEq] at *
  grind

theorem Route.free [IsCharP F 0] (e : Route A B X Y) (a : Ground k A) (b : Ground k B)
    (hy : PlaneFree k Y) : PlaneFree k X := by
  constructor
  · intro s
    obtain ⟨W,h,t,j⟩ := T4.QE.twoAxes (K:=E104Plane.Paired.ringOf k) hy.1 hy.2 X.1
    have f := e.hold a b W h (Prod.ext t (s.kill charZero h t))
    simp only [Motion.atPt,Prod.mk.injEq] at f;grind
  · intro s
    obtain ⟨W,h,t,j⟩ := T4.QE.twoAxes (K:=E104Plane.Paired.ringOf k) hy.1 hy.2 X.2
    have f := e.hold a b W h (Prod.ext (s.kill charZero h t) t)
    simp only [Motion.atPt,Prod.mk.injEq] at f;grind

theorem Route.bound (A B X : Pt F) : AtMost (Route A B X) 4 := by
  have f : ∀ c d, AtMost (fun Y => Beam A B X Y c d) 1 := by
    intro c d
    refine AtMost.byCode (fun _ => 0) ?_
    rintro y z ⟨_,_,u,v⟩ ⟨_,_,i,j⟩ _
    exact Prod.ext (by grind) (by grind)
  have h := (centerCount X A).proj
    (fun c _ => (centerCount X B).proj (fun d _ => f c d))
  exact h.weaken (by rintro y ⟨c,d,t⟩;exact ⟨c,t.1,d,t.2.1,t⟩)

end UnitCircleNetwork.B3
namespace UnitCircleNetwork.B3
open Lean.Grind Chords Chords.Jets E104Extension
variable {F : Type} [Field F] {G H : Pred (F × F)} {k : Base F}
  {p q r z w a b x y s t : F} {X Y Z U V A B C D : Pt F}
  {K : E104Discr.Slice F}

theorem Line.out [IsCharP F 0] (g : Line G k X b)
    (cl : T3Fiber.Closed F) (a : Ground k A) (m : Ground k B)
    (d : A.1≠B.1) (e : b≠A.2)
    (i : Rad (b-A.2) (X.1-A.1) x) (j : Rad (b-B.2) (X.1-B.1) y) :
    ¬k.mem (x+y) := by
  intro h
  have nz : ¬Dep k 0 X.1 :=
    fun u => g.free.2 (single_iff.mp (u.over hull.left ((hull k [X.2]).zero)))
  obtain ⟨H,r,l,f,v⟩ := specialize nz A.1
  obtain ⟨t,w,_⟩ := j.reg r l cl (f (k.sub g.label m.2))
    (r.sub v (f m.1)) (by grind)
  have u := r.sub (f h) w
  rw [show x+y-y=x by grind] at u
  have z := r.sub v (f a.1)
  rw [show A.1-A.1=0 by grind] at z
  exact i.nonreg r (f (k.sub g.label a.2)) z (by grind) ⟨_,u⟩

theorem Line.vertical [IsCharP F 0] (g : Line G k X b)
    (cl : T3Fiber.Closed F) (a : Ground k A) (m : Ground k B)
    (d : A.1≠B.1) (e : A.2≠B.2) (h : Route A B X Y) :
    ∃ t, G (Y.2,t) ∧ ¬k.mem t := by
  obtain ⟨C,D,h⟩ := h
  obtain ⟨r,u,i⟩ := (radY h.1).reg g.toRed g.max cl
    (g.sub g.right (g.fix a.2)) (g.sub g.left (g.fix a.1))
    (by have := outsideX g.free a.1;grind)
  obtain ⟨s,v,j⟩ := (radY h.2.1).reg g.toRed g.max cl
    (g.sub g.right (g.fix m.2)) (g.sub g.left (g.fix m.1))
    (by have := outsideX g.free m.1;grind)
  have p := g.sub (g.sub (g.add (g.fix a.2) (g.fix m.2)) u) v
  rw [←h.sumY] at p
  refine ⟨_,g.half g.max p,?_⟩
  intro f
  have z := k.sub (k.add a.2 m.2) (k.add f f)
  rw [show A.2+B.2-((A.2+B.2-r-s)/2+(A.2+B.2-r-s)/2)=r+s by grind] at z
  by_cases q : b=A.2
  · rw [show r+s=s+r by grind] at z
    exact g.out cl m a d.symm (by grind) j i z
  · exact g.out cl a m d q i j z

theorem Beam.regX [IsCharP F 0] (h : Beam A B X Y C D)
    (g : Red G) (m : MaxRed G) (f : Transfer.Fix G k)
    (a : Ground k A) (b : Ground k B)
    (p : Reg G (rx X A C)) (q : Reg G (rx X B D)) : Reg G Y.1 := by
  obtain ⟨u,i⟩ := p
  obtain ⟨v,j⟩ := q
  have w := g.add (g.add (g.add (f a.1) (f b.1)) i) j
  rw [←h.sumX] at w
  exact ⟨_,g.half m w⟩

theorem Line.reg [IsCharP F 0] (g : Line G k X b)
    (cl : T3Fiber.Closed F) (a : Ground k A) (m : Ground k B)
    (d : b≠A.2) (e : b≠B.2) (h : Route A B X Y) : Reg G Y.1 := by
  obtain ⟨_,_,h⟩ := h
  exact h.regX g.toRed g.max g.fix a m
    ⟨_,(g.unit cl a d h.1).choose_spec.1⟩ ⟨_,(g.unit cl m e h.2.1).choose_spec.1⟩

theorem Line.bad [IsCharP F 0] (g : Line G k X A.2)
    (cl : T3Fiber.Closed F) (a : Ground k A) (m : Ground k B)
    (e : A.2≠B.2) (h : Route A B X Y) : ¬Reg G Y.1 := by
  rintro ⟨v,j⟩
  obtain ⟨C,D,h⟩ := h
  obtain ⟨s,u,_⟩ := g.unit cl m e h.2.1
  have t := g.sub (g.sub (g.mul g.two j) (g.add (g.fix a.1) (g.fix m.1))) u
  rw [show 2*Y.1-(A.1+B.1)-rx X B D=rx X A C by have := h.sumX;grind] at t
  exact (radX h.1).nonreg g.toRed (g.sub g.left (g.fix a.1)) g.atZero
    (by have := outsideX g.free a.1;grind) ⟨_,t⟩

theorem Line.competitor [IsCharP F 0] (g : Line G k X b)
    (cl : T3Fiber.Closed F) (a : Ground k A) (m : Ground k B)
    (c : Ground k C) (d : Ground k D) (e : A.1≠B.1) (j : A.2≠B.2)
    (t : b≠A.2) (l : b≠B.2)
    (u : Route A B X Y) (v : Route C D Y Z) : Reg G Z.1 := by
  obtain ⟨q,h⟩ := g.reg cl a m t l u
  obtain ⟨p,w,n⟩ := g.vertical cl a m e j u
  obtain ⟨_,_,r⟩ := v
  refine r.regX g.toRed g.max g.fix c d ?_ ?_
  · obtain ⟨_,i,_⟩ := (radX r.1).reg g.toRed g.max cl
      (g.sub h (g.fix c.1)) (g.sub w (g.fix c.2))
      (by have f : p≠C.2 := fun eq => n (eq ▸ c.2);grind)
    exact ⟨_,i⟩
  · obtain ⟨_,i,_⟩ := (radX r.2.1).reg g.toRed g.max cl
      (g.sub h (g.fix d.1)) (g.sub w (g.fix d.2))
      (by have f : p≠D.2 := fun eq => n (eq ▸ d.2);grind)
    exact ⟨_,i⟩

end UnitCircleNetwork.B3
namespace UnitCircleNetwork.B3
open Lean.Grind Chords Chords.Jets E104Extension
variable {F : Type} [Field F] {G H : Pred (F × F)} {k : Base F}
  {p q r z w a b x y s t : F} {X Y Z U V A B C D : Pt F}
  {K : E104Discr.Slice F}

/- Extending the sign of one radical to every rival two-step witness
uses only the maximal graph extending a coefficient isomorphism. -/
open Transfer

def MapPt (G : Pred (F × F)) (X Y : Pt F) := G (X.1,Y.1) ∧ G (X.2,Y.2)

theorem Ground.fixed (a : Ground k X) (h : Fix G k) : MapPt G X X := ⟨h a.1,h a.2⟩

theorem MapPt.over (h : MapPt G X Y) (i : Iso G) : Over i.dom X :=
  ⟨(Gen.coeff (k:=i.dom) ⟨_,h.1⟩).dep,(Gen.coeff (k:=i.dom) ⟨_,h.2⟩).dep⟩

theorem MapPt.on (h : MapPt G X Y) (i : Iso G) (j : MapPt G U V) (a : Chords.on X U) :
    Chords.on Y V := by
  have t := i.mul (i.sub h.1 j.1) (i.sub h.2 j.2)
  rw [show (X.1-U.1)*(X.2-U.2)=1 from a] at t
  exact i.unique t i.one

theorem MapPt.ne (h : MapPt G X Y) (i : Iso G) (j : MapPt G U V) (a : X≠U) : Y≠V := by
  intro e
  subst V
  exact a (Prod.ext (i.flip.unique (x:=Y.1) h.1 j.1) (i.flip.unique (x:=Y.2) h.2 j.2))

theorem MapPt.center (h : MapPt G X Y) (i : Iso G) (m : Transfer.Max G)
    (cl : T3Fiber.Closed F) (j : MapPt G A B) (a : centers X A C) :
    ∃ D, MapPt G C D ∧ centers Y B D := by
  have d := (h.over i).center (j.over i) a
  obtain ⟨u,v⟩ := i.full (T4.QE.hasRoots cl) m _ d.1
  obtain ⟨w,q⟩ := i.full (T4.QE.hasRoots cl) m _ d.2
  have t : MapPt G C (u,w) := ⟨v,q⟩
  exact ⟨_,t,h.ne i j a.1,h.on i t a.2.1,j.on i t a.2.2⟩

theorem MapPt.sum (h : MapPt G X Y) (i : Iso G)
    (j : MapPt G C U) (l : MapPt G D V)
    (a : X.1+Z.1=C.1+D.1) (b : X.2+Z.2=C.2+D.2) :
    ∃ W, MapPt G Z W ∧ Y.1+W.1=U.1+V.1 ∧ Y.2+W.2=U.2+V.2 := by
  have p := i.sub (i.add j.1 l.1) h.1
  have q := i.sub (i.add j.2 l.2) h.2
  rw [show C.1+D.1-X.1=Z.1 by grind] at p
  rw [show C.2+D.2-X.2=Z.2 by grind] at q
  exact ⟨(_, _),⟨p,q⟩,by simp only;grind,by simp only;grind⟩

theorem MapPt.route (h : MapPt G X Y) (i : Iso G) (m : Transfer.Max G)
    (cl : T3Fiber.Closed F) (a : MapPt G A A) (b : MapPt G B B)
    (e : Route A B X Z) : ∃ W, MapPt G Z W ∧ Route A B Y W := by
  obtain ⟨C,D,u,v,p,q⟩ := e
  obtain ⟨U,s,j⟩ := h.center i m cl a u
  obtain ⟨V,t,l⟩ := h.center i m cl b v
  obtain ⟨W,w,h,g⟩ := h.sum i s t p q
  exact ⟨W,w,U,V,j,l,h,g⟩

theorem MapPt.two (i : Iso G) : G ((2:F),2) := by
  have s := i.add i.one i.one
  rwa [show (1:F)+1=2 by grind] at s

theorem MapPt.rxFix [IsCharP F 0] (h : MapPt G X X) (i : Iso G)
    (m : Transfer.Max G) (cl : T3Fiber.Closed F) (j : MapPt G A A)
    (a : centers X A C) (t : G (rx X A C,rx X A C)) : MapPt G C C := by
  obtain ⟨D,w,c⟩ := h.center i m cl j a
  have e := i.unique t (i.sub (i.sub (i.mul (MapPt.two i) w.1) h.1) j.1)
  have v : C=D := Classical.byContradiction (fun ne =>
    diffX (Chords.symm a.2.1) (Chords.symm c.2.1) ne (by unfold rx at e;grind))
  rwa [←v] at w

theorem Beam.fix [IsCharP F 0] (e : Beam A B X Y C D) (i : Iso G)
    (m : Transfer.Max G) (cl : T3Fiber.Closed F) (h : MapPt G X X) (j : MapPt G A A)
    (l : MapPt G B B) (t : G (rx X A C,rx X A C)) (u : G (rx X B D,rx X B D)) :
    MapPt G Y Y := by
  obtain ⟨W,w,p,q⟩ := h.sum i (h.rxFix i m cl j e.1 t) (h.rxFix i m cl l e.2.1 u)
    e.2.2.1 e.2.2.2
  have eq : Y=W := Prod.ext (by have := e.2.2.1;grind) (by have := e.2.2.2;grind)
  rwa [←eq] at w

end UnitCircleNetwork.B3
namespace UnitCircleNetwork.B3
open Lean.Grind Chords Chords.Jets E104Extension
variable {F : Type} [Field F] {G H : Pred (F × F)} {k : Base F}
  {p q r z w a b x y s t : F} {X Y Z U V A B C D : Pt F}
  {K : E104Discr.Slice F}

structure Stage (G : Pred (F × F)) (k : Base F) (X : Pt F) (b : F)
    (K : E104Discr.Slice F) : Prop where
  smooth : Smooth G (X.2-b) K
  inc : ∀ {x}, k.mem x → K.mem x
  left : K.mem X.1
  right : K.mem X.2

theorem stage (t : PlaneFree k X) (m : k.mem b) :
    ∃ G K, Line G k X b ∧ Stage G k X b K := by
  obtain ⟨G,i,j⟩ := line t m
  exact ⟨G,_,i,⟨j,fun e => horizBase e,horizX,horizY m⟩⟩

theorem Stage.rad (s : Stage G k X b K) (a : Ground k A)
    (u : centers X A C) : K.mem (rx X A C*rx X A C) :=
  (radX u).slice (K.sub s.left (s.inc a.1)) (K.sub s.right (s.inc a.2))
    (by have := diffY u.2.1 u.2.2 u.1;grind)

theorem Stage.next [IsCharP F 0] (s : Stage G k X b K) (g : Line G k X b)
    (cl : T3Fiber.Closed F) (a : Ground k A) (n : b≠A.2) (u : centers X A C) :
    ∃ L : E104Discr.Slice F, Stage G k X b L ∧
      (∀ {x}, K.mem x → L.mem x) ∧ L.mem (rx X A C) :=
  ⟨_,⟨g.toChart.extend s.smooth (s.rad a u) (g.unit cl a n u),
       fun v => K.base (s.inc v),K.base s.left,K.base s.right⟩,
    fun v => K.base v,K.root _⟩

theorem Stage.sign [IsCharP F 0] (s : Stage G k X A.2 K) (g : Line G k X A.2)
    (a : Ground k A) (u : centers X A C) :
    ∃ H, Transfer.Iso H ∧ Transfer.Max H ∧ (∀ {v}, K.mem v → H (v,v)) ∧
      H (rx X A C,0-rx X A C) :=
  g.toChart.flip s.smooth (s.rad a u) (g.pole a u)

theorem Beam.conjugate {X₁ X₂ : Pt F} [IsCharP F 0] (cl : T3Fiber.Closed F)
    (e : Beam A B Y X C D) (f : Beam U V Y Z X₁ X₂)
    (t : PlaneFree k Y) (a : Ground k A) (b : Ground k B)
    (u : Ground k U) (v : Ground k V) (m : U.2≠A.2) (n : U.2≠B.2) (l : U.2≠V.2) :
    ∃ H, Transfer.Iso H ∧ Transfer.Max H ∧ Transfer.Fix H k ∧
      MapPt H X X ∧ H (Z.1,Z.1-rx Y U X₁) := by
  obtain ⟨G,K,g,r⟩ := stage t u.2
  obtain ⟨L,s,_,j⟩ := r.next g cl a m e.1
  obtain ⟨N,w,p,h⟩ := s.next g cl b n e.2.1
  obtain ⟨M,x,q,d⟩ := w.next g cl v l f.2.1
  obtain ⟨H,i,m,fix,neg⟩ := x.sign g u f.1
  have fixk : Transfer.Fix H k := fun t => fix (x.inc t)
  have ix : MapPt H X X := e.fix i m cl ⟨fix x.left,fix x.right⟩
    (a.fixed fixk) (b.fixed fixk) (fix (q (p j))) (fix (q h))
  refine ⟨H,i,m,fixk,ix,?_⟩
  have z := i.add (i.add (i.add (fixk u.1) (fixk v.1)) neg) (fix d)
  rw [←f.sumX] at z
  have o : H (Z.1+Z.1,(Z.1-rx Y U X₁)+(Z.1-rx Y U X₁)) := by
    rwa [show 2*Z.1=Z.1+Z.1 by grind,
      show U.1+V.1+(0-rx Y U X₁)+rx Y V X₂=(Z.1-rx Y U X₁)+(Z.1-rx Y U X₁) by
        have := f.sumX;grind] at z
  obtain ⟨w,iw⟩ := i.full (T4.QE.hasRoots cl) m _
    ((Gen.coeff (k:=i.dom) (x:=(0:F)) (show i.dom.mem (Z.1+Z.1) from ⟨_,o⟩)).dep.mul
      ((Gen.coeff (k:=i.dom) (show i.dom.mem 2 from ⟨_,MapPt.two i⟩)).dep.inv (by grind)))
  rw [show (Z.1+Z.1)*(2:F)⁻¹=Z.1 by have := Field.mul_inv_cancel (show (2:F)≠0 by grind);grind] at iw
  have z' := i.unique (i.add iw iw) o
  rwa [show w=Z.1-rx Y U X₁ by grind] at iw

end UnitCircleNetwork.B3
namespace UnitCircleNetwork.B3
open Lean.Grind Chords Chords.Jets E104Extension
variable {F : Type} [Field F] {G H : Pred (F × F)} {k : Base F}
  {p q r z w a b x y s t : F} {X Y Z U V A B C D : Pt F}
  {K : E104Discr.Slice F}

def Path (A B U V X Z : Pt F) := ∃ Y, Step A B X Y ∧ Step U V Y Z

theorem Path.flip (e : Path A B U V X Z) : Path U V A B Z X := by
  obtain ⟨Y,p,q⟩ := e
  exact ⟨Y,⟨q.2,q.1⟩,⟨p.2,p.1⟩⟩

theorem Path.free [IsCharP F 0] (e : Path A B U V X Z)
    (a : Ground k A) (b : Ground k B) (u : Ground k U) (v : Ground k V)
    (t : PlaneFree k X) : PlaneFree k Z := by
  obtain ⟨Y,p,q⟩ := e
  exact q.2.free u v (p.2.free a b t)

def Twin (A B U V X Z : Pt F) := ∃ Y, Route A B X Y ∧ Route U V Y Z
theorem Path.twin (e : Path A B U V X Z) : Twin A B U V X Z := by
  obtain ⟨Y,p,q⟩ := e
  exact ⟨Y,p.1,q.1⟩

theorem Twin.reg [IsCharP F 0] (g : Line G k X b) (cl : T3Fiber.Closed F)
    (a : Ground k A) (m : Ground k B)
    (c : Ground k C) (d : Ground k D) (e : A.1≠B.1) (j : A.2≠B.2)
    (t : b≠A.2) (l : b≠B.2) (p : Twin A B C D X Z) : Reg G Z.1 := by
  obtain ⟨Y,u,v⟩ := p
  exact g.competitor cl a m c d e j t l u v

theorem Twin.conj [IsCharP F 0] {S T P Q X₁ X₂ : Pt F}
    (cl : T3Fiber.Closed F) (e : Beam A B Y X C D) (f : Beam U V Y Z X₁ X₂)
    (t : PlaneFree k Y) (a : Ground k A) (b : Ground k B)
    (u : Ground k U) (v : Ground k V) (m : U.2≠A.2) (n : U.2≠B.2) (l : U.2≠V.2)
    (s : Ground k S) (w : Ground k T) (g : Ground k P) (j : Ground k Q)
    (p : Twin S T P Q X Z) :
    ∃ R, Twin S T P Q X R ∧ R.1=Z.1-rx Y U X₁ := by
  obtain ⟨H,i,z,h,r,d⟩ := Beam.conjugate cl e f t a b u v m n l
  obtain ⟨Y',u',v'⟩ := p
  obtain ⟨W,c,q⟩ := r.route i z cl (s.fixed h) (w.fixed h) u'
  obtain ⟨R,m',f'⟩ := c.route i z cl (g.fixed h) (j.fixed h) v'
  exact ⟨R,⟨W,q,f'⟩,i.unique m'.1 d⟩

theorem lineRecovery [IsCharP F 0] {S T P Q : Pt F}
    (cl : T3Fiber.Closed F) (p : Path A B U V X Z) (q : Path S T P Q X Z)
    (t : PlaneFree k X) (a : Ground k A) (b : Ground k B)
    (u : Ground k U) (v : Ground k V) (s : Ground k S) (w : Ground k T)
    (j : Ground k P) (l : Ground k Q)
    (ax : A.1≠B.1) (ab : A.2≠B.2) (ua : U.2≠A.2) (ub : U.2≠B.2) (uv : U.2≠V.2)
    (st : S.1≠T.1) (st' : S.2≠T.2) :
    A.2=S.2 ∨ A.2=T.2 := by
  by_cases x : A.2=S.2
  · exact .inl x
  right;apply Classical.byContradiction;intro y
  obtain ⟨G,g,_⟩ := line t a.2
  obtain ⟨Y,h,r⟩ := p
  have fy := h.2.free a b t
  have bad := g.bad cl a b ab h.1
  obtain ⟨C,D,e⟩ := h.2
  obtain ⟨X₁,X₂,f⟩ := r.1
  obtain ⟨R,p',k'⟩ := Twin.conj cl e f fy a b u v ua ub uv s w j l q.twin
  obtain ⟨z,tz⟩ := Twin.reg g cl s w j l st st' x y q.twin
  obtain ⟨z',tz'⟩ := Twin.reg g cl s w j l st st' x y p'
  have w' := g.sub tz tz'
  rw [show Z.1-R.1=rx Y U X₁ by grind] at w'
  obtain ⟨c,j',n⟩ := g.vertical cl a b ax ab h.1
  obtain ⟨d,o⟩ := (radX f.1).recover g.toRed g.max cl ⟨_,w'⟩
    (g.sub j' (g.fix u.2)) (by have ne : c≠U.2 := fun f => n (f ▸ u.2);grind)
  have v' := g.add o (g.fix u.1)
  rw [show Y.1-U.1+U.1=Y.1 by grind] at v'
  exact bad ⟨_,v'⟩

end UnitCircleNetwork.B3

