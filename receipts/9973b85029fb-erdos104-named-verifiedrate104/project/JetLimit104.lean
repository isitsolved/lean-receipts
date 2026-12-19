import JetGeometry104
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired Packets T4.Atoms
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c : Pt F}
variable {P Q R C : Jet F} {I A J : Type} {i : I}
  {S : Algebra A F} {T₀ : Algebra J F} {d : A → I} {π : J → A}
  {G : I → Jet F → Prop} {f : A → F}

namespace UniformJet
variable (g : UniformJet G) (cl : T3Fiber.Closed F) (big : Large F)
  (inf : Unbounded F) (geo : Limited G)
include g cl inf

theorem sectionSizes :
    ∃ m n, (∀ i (p : Pt F) x, EitherSize (fun y => jetV G i p (x,y)) m) ∧
      ∀ i p, EitherSize (familyV G i p) n := by
  let S := allCoeff (I × Pt F × F) F
  let M := allCoeff (I × Pt F) F
  have p : Point S.more (fun j => j.1.2.1) :=
    ⟨Algebra.pull (c:=fun j : I × Pt F × F => j.2.1.1) (S:=S) trivial,
     Algebra.pull (c:=fun j : I × Pt F × F => j.2.1.2) (S:=S) trivial⟩
  have t : Tags S.more (fun j => j.1.1) :=
    (each (F:=F) (Prod.fst : I × Pt F × F → I)).comp (π:=Prod.fst) (fun _ h => Algebra.pull h)
  have v : Point S.more (fun j => (j.1.2.2,j.2)) :=
    ⟨Algebra.pull (c:=fun j : I × Pt F × F => j.2.2) (S:=S) trivial,S.last⟩
  have h := g.projectedJet cl inf t p _ _ id (fun _ j => j) _ v
  obtain ⟨m,r⟩ := h.dichotomy
  have j : Tags M.more (fun a => a.1.1) :=
    (each (F:=F) (Prod.fst : I × Pt F → I)).comp (π:=Prod.fst) (fun _ h => Algebra.pull h)
  have q : Point M.more (fun a => a.1.2) :=
    ⟨Algebra.pull (c:=fun j : I × Pt F => j.2.1) (S:=M) trivial,
     Algebra.pull (c:=fun j : I × Pt F => j.2.2) (S:=M) trivial⟩
  obtain ⟨n,z⟩ := (g.sectionV cl inf j q M.last).dichotomy
  exact ⟨m,n,fun i p x => r (i,p,x),fun i p => z (i,p)⟩

theorem thinSide : Bind (fun i B => ∀ x y, ¬horiz G i y → live G i (x,y) → Dep B y x) := by
  let d := fun z : I×F => z.1
  let v := fun z : I×F => [z.2]
  let S := inventory d v
  have h : S.mem Prod.snd := ⟨[],fun _ _ _ u => u _ List.mem_cons_self⟩
  have t : Tags S.more (fun j => j.1.1) :=
    Tags.comp (d:=d) (S:=S) (π:=Prod.fst) (params d v) (fun _ u => Algebra.pull u)
  have p : Point S.more (fun a => (a.2,a.1.2)) := ⟨S.last,Algebra.pull h⟩
  apply (Packets.scalar inf (g.firstLive cl inf t p)).freeze
  intro i B w x y u h
  exact single_iff.mp (w (i,y) rfl _ hull.left (fun _ e => hull.right e) (smallOfNot u) x h)

theorem sectionChoices :
    ∃ m n, (∀ i x, EitherSize (fun y => live G i (x,y)) m) ∧
      ∀ i y, EitherSize (fun x => live G i (x,y)) n := by
  let S := allCoeff (I × F) F
  have t : Tags S.more (fun j => j.1.1) :=
    (each (F:=F) (Prod.fst : I × F → I)).comp (π:=Prod.fst) (fun _ h => Algebra.pull h)
  have h : S.more.mem (fun j => j.1.2) := Algebra.pull (c:=Prod.snd) (S:=S) trivial
  obtain ⟨m,r⟩ := (g.firstLive cl inf t (α:=fun j => (j.1.2,j.2)) ⟨h,S.last⟩).dichotomy
  obtain ⟨n,z⟩ := (g.firstLive cl inf t (α:=fun j => (j.2,j.1.2)) ⟨S.last,h⟩).dichotomy
  exact ⟨m,n,fun i x => r (i,x),fun i y => z (i,y)⟩

omit inf in
include big geo in
theorem velocity [IsCharP F 0] (i : I) (p v : Pt F) :
    Small (fun w => G i ⟨p,v,w⟩) := by
  obtain ⟨k,h,gk⟩ := geo.enough big i
  have y : Point (allCoeff Unit F) (fun _ => p) := ⟨trivial,trivial⟩
  have z : Point (allCoeff Unit F) (fun _ => v) := ⟨trivial,trivial⟩
  apply (g.output (each (fun _ : Unit => i)) y z).bound cl big.infinite ()
    ((h.extend (xy p)).extend (xy v))
  intro w a
  have r := (gk h ⟨p,v,w⟩ a).1
  have t : InBase (frame (frame k p) v) (frame (hull k (xy p)) v) :=
    frame.inc (closure.mono hull.left) frame.fst frame.snd frame.closed
  exact liftPoint t r

omit inf in
include big geo in
theorem bounds [IsCharP F 0] :
    ∃ m n j, ∀ i, AtMost (vert G i) m ∧ AtMost (horiz G i) n ∧ AtMost (extra G i) j := by
  let T := allCoeff I F
  let inf := big.infinite
  have t : Tags T.more Prod.fst := (each (F:=F) (id:I → I)).comp
    (π:=Prod.fst) (fun _ h => Algebra.pull h)
  obtain ⟨a,ca⟩ := (g.front cl inf t T.last).dichotomy
  obtain ⟨b,cb⟩ := (g.back cl inf t T.last).dichotomy
  obtain ⟨c,cc⟩ := (g.exc cl inf t T.last).dichotomy
  obtain ⟨m,n,xw,yw⟩ := g.sectionChoices cl inf
  refine ⟨a,b,c,?_⟩
  intro i
  obtain ⟨k,h,r,s⟩ := (geo.join (g.thinSide cl inf)).enough big i
  have reject : ∀ p, live G i p → PlaneFree k p → False := by
    intro p l u
    have w : Point (allCoeff Unit F) (fun _ => p) := ⟨trivial,trivial⟩
    apply Small.avoid _ l
    apply (g.projectedJet cl inf (each (fun _ : Unit => i)) w).bound cl inf () (h.extend (xy p))
    rintro v ⟨q,j⟩
    exact (r h ⟨p,v,q⟩ j).2.1 u
  refine ⟨(ca i).resolve_right ?_,(cb i).resolve_right ?_,(cc i).resolve_right ?_⟩
  · intro all
    obtain ⟨x,v,fx⟩ := h.choose (R:=vert G i) ⟨a,all⟩
    obtain ⟨y,l,fy⟩ := (h.extend [x]).choose ((cofinite_iff inf (xw i x)).mpr v)
    exact reject (x,y) l (joinAxis fx (fun j => fy (single_iff.mpr j)))
  · intro all
    obtain ⟨y,v,fy⟩ := h.choose (R:=horiz G i) ⟨b,all⟩
    obtain ⟨x,l,fx⟩ := (h.extend [y]).choose ((cofinite_iff inf (yw i y)).mpr v)
    have q := joinAxis fy (fun j => fx (single_iff.mpr j))
    exact reject (x,y) l ⟨q.2,q.1⟩
  · intro all
    obtain ⟨x,⟨y,w,_,no,l⟩,fx⟩ := h.choose (R:=extra G i) ⟨c,all⟩
    obtain ⟨v,⟨q,j⟩,fv⟩ := genericPair (ample (p:=(x,y)) h) w
    exact (r h ⟨(x,y),v,q⟩ j).2.2 fx (s x y no l) fv

end UniformJet
end UnitCircleNetwork.T4.QE.Velocity
