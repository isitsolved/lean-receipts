import VelocityFocus104
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c : Pt F} {X Y T a b u v x y n : F}

open Chords.Jets.RowWeb
variable {D E M : Motion F} {l : List F} {z : F}

def probe (D : Motion F) (u z : F) := D.d (D.d z)-3*u*D.d z

theorem probe.zero (a : D.d u=u*u) (r : Pt F)
    (x : D.d r.1=0) (y : D.d r.2=0) : probe D u (proj u r)=0 := by
  have h : D.d (proj u r)=u*u*(u+u)*r.2 := by
    simp only [proj,D.add,D.mul,a,x,y]
    grind
  unfold probe
  rw [h]
  simp only [D.add,D.mul,a,y]
  grind

theorem probe.mix (v w : F) (a : D.d z=0) :
    probe D u (v-z*w)=probe D u v-z*probe D u w := by
  simp only [probe,D.sub,D.mul,a,D.add,D.zero]
  grind

theorem probe.split (a : D.d u=u*u) (r : Pt F) :
    probe D u (proj u r)=D.d (D.d r.1)-3*u*D.d r.1+
      u*u*D.d (D.d r.2)+u*u*u*D.d r.2 := by
  simp only [probe,proj,D.add,D.mul,a]
  grind

namespace Sweep
variable (s : Sweep k p c u)

def tangent : Motion F := scale s.D (u*u)

theorem unit : s.tangent.d u=u*u := by
  simp only [tangent,scale,s.du]
  grind

theorem immobile (m : (frame k c).mem z) : s.tangent.d z=0 := by
  simp only [tangent,scale,s.d m];grind

variable [IsCharP F 0]
theorem first (m : (frame k p).mem z) :
    s.tangent.d z=u*u*s.A.d z-s.B.d z := s.along m

theorem second (m : (frame k p).mem z) :
    s.tangent.d (s.tangent.d z) =
      2*u*u*u*s.A.d z+u*u*u*u*s.A.d (s.A.d z)-
      2*u*u*s.A.d (s.B.d z)+s.B.d (s.B.d z) := by
  rw [s.first m,s.tangent.sub,s.tangent.mul,s.tangent.mul,s.unit,
    s.first (s.a.stable m),s.first (s.b.stable m),s.commute m]
  grind

def coeff (q : Pt F) : List F :=
  [s.B.d (s.B.d q.1),3*s.B.d q.1,
    s.B.d (s.B.d q.2)-2*s.A.d (s.B.d q.1),0-(s.A.d q.1+s.B.d q.2),
    s.A.d (s.A.d q.1)-2*s.A.d (s.B.d q.2),3*s.A.d q.2,s.A.d (s.A.d q.2)]

theorem probeForm (v : overBase (frame k p) q) :
    probe s.tangent u (proj u q)=horner u (s.coeff q) := by
  rw [probe.split s.unit,s.second v.1,s.second v.2,s.first v.1,s.first v.2]
  simp only [coeff,horner]
  grind

omit [IsCharP F 0] in
theorem coeffs (v : overBase (frame k p) q) :
    Paired.Over (coefficients (frame k p)) (s.coeff q) := by
  let P := frame k p
  have two : P.mem 2 := by rw [show (2:F)=1+1 by grind];exact P.add P.one P.one
  have three : P.mem 3 := by rw [show (3:F)=2+1 by grind];exact P.add two P.one
  intro t h
  simp only [coeff,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s.b.stable (s.b.stable v.1)
  · exact P.mul three (s.b.stable v.1)
  · exact P.sub (s.b.stable (s.b.stable v.2)) (P.mul two (s.a.stable (s.b.stable v.1)))
  · exact P.sub P.zero (P.add (s.a.stable v.1) (s.b.stable v.2))
  · exact P.sub (s.a.stable (s.a.stable v.1)) (P.mul two (s.a.stable (s.b.stable v.2)))
  · exact P.mul three (s.a.stable v.2)
  · exact s.a.stable (s.a.stable v.2)

theorem rational (v : overBase (frame k p) q) :
    (hull (frame k p) [u]).mem (probe s.tangent u (proj u q)) := by
  rw [s.probeForm v]
  exact (genOfOver u (s.coeffs v)).inside hull.left hull.head

theorem skew (v : overBase (frame k p) q) (e : probe s.tangent u (proj u q)=0) :
    s.A.d q.2=0 ∧ s.B.d q.1=0 ∧ s.A.d q.1+s.B.d q.2=0 := by
  have zero : ∀ t, t∈s.coeff q → t=0 := by
    intro t m
    apply Classical.byContradiction
    intro h
    exact transIff.mp s.tr ⟨s.coeff q,fun _ z => Gen.coeff (s.coeffs v _ z),
      ⟨t,m,h⟩,(s.probeForm v).symm.trans e⟩
  have a := zero (3*s.A.d q.2) (by simp [coeff])
  have b := zero (3*s.B.d q.1) (by simp [coeff])
  have h := zero (0-(s.A.d q.1+s.B.d q.2)) (by simp [coeff])
  grind

end Sweep


end UnitCircleNetwork.T4.QE.Velocity
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c : Pt F} {X Y T a b u v x y n : F}

open Chords.Jets.RowWeb
variable {D E M : Motion F} {l : List F} {z : F}

variable {r w : Pt F} {V : Rigid F}

theorem extendVelocity (m : overBase (frame k c) q) (n : V.over (closure k))
    (e : proj u q=proj u (V.vel c)) (fre : ¬Dep (frame k c) 0 u) : q=V.vel c := by
  have i : InBase (closure k) (frame k c) := closure.mono hull.left
  exact separate fre m (evaluated ⟨frame.fst,frame.snd⟩ ⟨i n.1,i n.2.1,i n.2.2⟩) e

namespace Sweep
variable [IsCharP F 0] (s : Sweep k p c u)
include s

theorem affine (v : overBase (frame k p) q) (e : probe s.tangent u (proj u q)=0) :
    ∃ V : Rigid F, V.over (closure k) ∧ q=V.vel p := by
  obtain ⟨aq,bq,tr⟩ := s.skew v e
  have h : s.A.d (s.A.d q.1)=0 := by
    have t := congrArg s.A.d tr
    rw [s.A.add,s.commute v.2,aq,s.B.zero,s.A.zero] at t
    grind
  have j : s.B.d (s.A.d q.1)=0 := by rw [←s.commute v.1,bq,s.A.zero]
  have r := s.rigid (s.a.stable v.1) h j
  let L := s.A.d q.1
  let V : Rigid F := ⟨q.1-L*p.1,q.2+L*p.2,L⟩
  have m := s.a.stable v.1
  have x : s.B.d p.1=0 := s.b.dy
  have y : s.B.d p.2=1 := s.b.dx
  refine ⟨V,⟨?_,?_,r⟩,?_⟩
  · apply s.rigid ((frame k p).sub v.1 ((frame k p).mul m frame.fst))
    · rw [s.A.sub,s.A.mul,h,s.a.dx]; grind
    · rw [s.B.sub,s.B.mul,j,x,bq]; grind
  · apply s.rigid ((frame k p).add v.2 ((frame k p).mul m frame.snd))
    · rw [s.A.add,s.A.mul,h,s.a.dy,aq]; grind
    · rw [s.B.add,s.B.mul,j,y]; grind
  · apply Prod.ext <;> simp only [V,Rigid.vel] <;> grind

theorem join (v : overBase (frame k p) q) (m : overBase (frame k c) w)
    (e : proj u q=proj u w) :
    ∃ V : Rigid F, V.over (closure k) ∧ q=V.vel p ∧ w=V.vel c := by
  have z := probe.zero s.unit w (s.immobile m.1) (s.immobile m.2)
  rw [←e] at z
  obtain ⟨V,j,h⟩ := s.affine v z
  have w0 : Chords.on p c := by unfold Chords.on;rw [s.xeq];exact s.yeq
  have n := projected w0 (V.radial p c)
  rw [s.xeq,←h] at n
  exact ⟨V,j,h,extendVelocity m j (e.symm.trans n) s.loose⟩

end Sweep

theorem velocityRigidity [IsCharP F 0] (free : PlaneFree k p)
    (fre : ¬Dep (frame k p) 0 (p.1-c.1)) (h : Chords.on p c)
    (v : overBase (frame k p) q) (m : overBase (frame k c) w)
    (e : Chords.tangent p c q w) :
    ∃ V : Rigid F, V.over (closure k) ∧ q=V.vel p ∧ w=V.vel c := by
  obtain ⟨s⟩ := sweep free fre h rfl
  exact s.join v m (projected h e)


end UnitCircleNetwork.T4.QE.Velocity
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c : Pt F} {X Y T a b u v x y n : F}

open Chords.Jets.RowWeb
variable {D E M : Motion F} {l : List F} {z : F}


variable {r w f g : Pt F} {V W : Rigid F} {t : F}

theorem overFrame : InBase (closure k) (frame k p) := closure.mono hull.left

theorem independentCoord (h : PlaneFree k p) : ¬Dep k 0 p.1 :=
  fun d => h.2 (single_iff.mp (closure.mono hull.left d))

theorem freezeAt [IsCharP F 0] (k : Chords.Base F) (h : ∀ M, Kills k M → M.d z=0) :
    Dep k 0 z := by
  apply Classical.byContradiction
  intro g
  obtain ⟨M,m,w⟩ := Extension.variation charZero k z g
  have := h M m
  grind

theorem freezeFrame [IsCharP F 0] (h : ∀ M, Kills (frame k c) M → M.d z=0) :
    (frame k c).mem z := (freezeAt _ h).flatten

theorem pinned [IsCharP F 0] (d : Dep k p.1 p.2) (h : Chords.on p c)
    (f : ¬Dep (frame k p) 0 (p.1-c.1)) :
    InBase (frame k p) (frame k c) := by
  obtain ⟨j,m,b⟩ := d.slope charZero (S:=frame k p)
    frame.incl relativeInv frame.fst frame.snd
  intro z w
  apply freezeFrame
  intro M g
  have a : Kills k M := fun u => g (frame.incl u)
  have l := M.squared h
  rw [g frame.fst,g frame.snd,b M a] at l
  have r : M.d p.1=0 := by
    by_cases h : M.d p.1=0
    · exact h
    have v : proj (p.1-c.1) (1,j) = proj (p.1-c.1) (0,0) := by
      unfold proj
      have hi := Field.mul_inv_cancel h
      have := congrArg (·*(M.d p.1)⁻¹) l
      grind
    have := separate f (q:=(1,j)) (r:=(0,0))
      ⟨(frame k p).one,m⟩ ⟨(frame k p).zero,(frame k p).zero⟩ v
    grind
  exact frame.kills a r (d.kill charZero a r) charZero w

theorem shared (v : V.over (frame k p)) (w : W.over (frame k p))
    (eq : V.vel c=W.vel c) (f : ¬Dep (frame k p) 0 (p.1-c.1)) : V=W := by
  let K := frame k p
  have h1 : V.a+V.l*c.1=W.a+W.l*c.1 := congrArg Prod.fst eq
  have h2 : V.b-V.l*c.2=W.b-W.l*c.2 := congrArg Prod.snd eq
  have tl : V.l=W.l := by
    apply Classical.byContradiction
    intro bad
    have ne : V.l-W.l≠0 := by grind
    have ab : K.mem (W.a-V.a) := K.sub w.1 v.1
    have iv := inverse (L:=K) relativeInv (K.sub v.2.2 w.2.2) ne
    have c₁ : K.mem c.1 := by
      have := Field.mul_inv_cancel ne
      rw [show c.1=(W.a-V.a)*(V.l-W.l)⁻¹ by grind]
      exact K.mul ab iv
    exact f (Gen.coeff (K.sub frame.fst c₁)).dep
  cases V; cases W
  grind

def adjust (z : F) (r w : Pt F) : Pt F := (r.1-z*w.1,r.2-z*w.2)

def shift (z : F) (V W : Rigid F) : Rigid F :=
  ⟨V.a-z*W.a,V.b-z*W.b,V.l-z*W.l⟩

theorem shift.eval : (shift z V W).vel p=adjust z (V.vel p) (W.vel p) := by
  apply Prod.ext <;>simp only [adjust,shift,Rigid.vel] <;>grind

theorem shift.over (i : InBase (closure k) K) (m : K.mem z)
    (v : V.over (closure k)) (w : W.over (closure k)) : (shift z V W).over K :=
  ⟨K.sub (i v.1) (K.mul m (i w.1)),K.sub (i v.2.1) (K.mul m (i w.2.1)),
    K.sub (i v.2.2) (K.mul m (i w.2.2))⟩

theorem adjust.mem (a : K.mem z) (v : overBase K f) (w : overBase K g) :
    overBase K (adjust z f g) :=
  ⟨K.sub v.1 (K.mul a w.1),K.sub v.2 (K.mul a w.2)⟩

theorem adjust.proj : proj u (adjust z f g)=proj u f-z*proj u g := by
  simp only [Velocity.proj,adjust];grind


end UnitCircleNetwork.T4.QE.Velocity
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c : Pt F} {X Y T a b u v x y n : F}

open Chords.Jets.RowWeb
variable {D E M : Motion F} {l : List F} {z : F}


variable {r w f g j b₀ X₁ Y₁ : Pt F} {V W : Rigid F} {t : F}

structure Mark (k : Chords.Base F) (p c : Pt F) : Prop where
  first : Dep k p.1 p.2
  last : Dep k p.2 p.1
  free : ¬Dep k 0 p.1
  head : Chords.on p c

theorem Mark.grow [IsCharP F 0] (z : Mark k p c)
    (a : Chords.on q c) (b : p≠q) (e : p.1-c.1=u) (l : q.1-c.1=n)
    (g : PlaneFree (frame k p) (u,n)) : Pencil k (frame k q) p q u n := by
  have nn : ¬Dep (frame k p) 0 n := independentCoord (p:=(n,u)) ⟨g.2,g.1⟩
  have m : InBase (hull k [p.1]) (frame k p) :=
    hull.inc frame.incl relativeInv (fun _ i => (List.mem_singleton.mp i).symm ▸ frame.fst)
  have x := Chords.diffX z.head a b
  apply realize z.first z.last
    (fun t => nn (closure.mono frame.incl t))
    (unstackOne z.free (fun t => nn (closure.mono m (single_iff.mpr t))))
    (fun t => g.2 (single_iff.mp (closure.mono
      (pairSimple (incTrans frame.incl hull.left) generated.inv
        (hull.left frame.fst) hull.head) t))) (by grind) (by grind)
  have y := z.head
  unfold Chords.on at a y
  rw [e] at y
  rw [l] at a
  grind

theorem liftField (i : InBase k K) (z : V.over k) : V.over K :=
  ⟨i z.1,i z.2.1,i z.2.2⟩

theorem Mark.side [IsCharP F 0] (m : Mark k p c)
    (cl : T3Fiber.Closed F) (inf : Unbounded F)
    (a : Chords.on q c) (b : p≠q)
    (g : PlaneFree (frame k p) (p.1-c.1,q.1-c.1))
    (lm : Dep k p.1 t) (ff : overBase (frame k q) f) (gg : overBase (frame k q) j)
    (e : overBase (frame k c) w)
    (h : proj (q.1-c.1) (adjust t f j)=proj (q.1-c.1) w) :
    ∃ V : Rigid F, V.over (frame k p) ∧ adjust t f j=V.vel q ∧ w=V.vel c := by
  have r := m.grow a b rfl rfl g
  obtain ⟨s⟩ := sweep r.free r.tr a rfl
  have l : (frame k p).mem t := lm.over hull.left hull.head
  have i : InBase (frame k p) (frame k c) :=
    pinned m.first m.head (independentCoord (p:=(p.1-c.1,q.1-c.1)) g)
  by_cases d : Dep k 0 t
  · obtain ⟨V,y,j,v⟩ := s.join (adjust.mem (overFrame d) ff gg) e h
    exact ⟨V,liftField overFrame y,j,v⟩
  have z := probe.zero s.unit w (s.immobile e.1) (s.immobile e.2)
  rw [←h,adjust.proj,probe.mix _ _ (s.immobile (i l))] at z
  have a₀ : probe s.tangent (q.1-c.1) (proj (q.1-c.1) j)=0 := by
    apply Classical.byContradiction
    intro nz
    apply d
    apply r.constant cl inf lm
    have hi := Field.mul_inv_cancel nz
    have tj := s.rational gg
    have tf := s.rational ff
    have val : t=probe s.tangent (q.1-c.1) (proj (q.1-c.1) f)*
        (probe s.tangent (q.1-c.1) (proj (q.1-c.1) j))⁻¹ := by grind
    rw [val]
    exact (hull (frame k q) [q.1-c.1]).mul tf (inverse generated.inv tj nz)
  obtain ⟨V,y,hv⟩ := s.affine ff (by grind)
  obtain ⟨W,x,hw⟩ := s.affine gg a₀
  have law : adjust t f j=(shift t V W).vel q := by rw [hv,hw,shift.eval]
  refine ⟨shift t V W,shift.over overFrame l y x,law,?_⟩
  have radial := projected a ((shift t V W).radial q c)
  have vc := evaluated ⟨frame.fst,frame.snd⟩ (shift.over overFrame (i l) y x)
  rw [law] at h
  exact separate s.loose e vc (h.symm.trans radial)

theorem Mark.both [IsCharP F 0] (m : Mark k p c)
    (cl : T3Fiber.Closed F) (inf : Unbounded F)
    (a : Chords.on q c) (b : p≠q)
    (u : Chords.on r c) (v : p≠r)
    (g : PlaneFree (frame k p) (p.1-c.1,q.1-c.1))
    (h : PlaneFree (frame k p) (p.1-c.1,r.1-c.1))
    (lm : Dep k p.1 t) (ff : overBase (frame k q) f) (gg : overBase (frame k q) j)
    (rr : overBase (frame k r) X₁) (ss : overBase (frame k r) Y₁)
    (e : overBase (frame k c) w) (e₀ : overBase (frame k p) b₀)
    (pp : proj (p.1-c.1) b₀=proj (p.1-c.1) w)
    (qq : proj (q.1-c.1) (adjust t f j)=proj (q.1-c.1) w)
    (tt : proj (r.1-c.1) (adjust t X₁ Y₁)=proj (r.1-c.1) w) :
    ∃ V : Rigid F, b₀=V.vel p ∧ adjust t f j=V.vel q ∧ adjust t X₁ Y₁=V.vel r := by
  obtain ⟨V,mv,y,jv⟩ := m.side cl inf a b g lm ff gg e qq
  obtain ⟨W,mw,x,jw⟩ := m.side cl inf u v h lm rr ss e tt
  have fre : ¬Dep (frame k p) 0 (p.1-c.1) := independentCoord (p:=(p.1-c.1,q.1-c.1)) g
  have eq := shared mv mw (jv.symm.trans jw) fre
  subst W
  refine ⟨V,?_,y,x⟩
  rw [jv,←projected m.head (V.radial p c)] at pp
  exact separate fre e₀ (evaluated ⟨frame.fst,frame.snd⟩ mv) pp


end UnitCircleNetwork.T4.QE.Velocity
