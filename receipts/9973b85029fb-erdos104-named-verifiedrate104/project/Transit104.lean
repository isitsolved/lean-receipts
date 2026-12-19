import Packets104
namespace UnitCircleNetwork.T4.QE.Packets
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Atoms

variable {F A D X : Type} [Field F] {n k b : Nat}
  {d : A → D} {v : A → List F} {B C : Chords.Base F}
  {P Q : A → Chords.Base F → Prop} {f : A → F} {T : Algebra A F}


theorem planeTrivial (inf : Unbounded F) {g : Pt F → F}
    (t : Plane n g) (w : ∃ z, g z ≠ 0) :
    Bind (fun (_ : D) C => ∀ z, g z = 0 → ¬PlaneFree C z) := by
  obtain ⟨z,hz⟩ := w
  let T := inventory (F:=F) (fun i : D => i) (fun _ => [])
  have one : T.more.mem (fun i => g (i.2,z.2)) :=
    planeMem (S:=T.more) (i:=fun i => i.1) (P:=fun _ : D => g)
      inf (fun _ => t) (fun f => Algebra.pull (params _ _ f))
      (p:=fun i => (i.2,z.2)) ⟨T.last,T.more.const _⟩
  let U := inventory (F:=F) (fun i : D × F => i.1) (fun i => [i.2])
  have x : U.mem (fun i => i.2) :=
    ⟨[],fun i _ _ b => b _ List.mem_cons_self⟩
  have two : U.more.mem (fun i => g (i.1.2,i.2)) :=
    planeMem (S:=U.more) (i:=fun i => i.1.1) (P:=fun _ : D => g)
      inf (fun _ => t) (fun f => Algebra.pull (params _ _ f))
      (p:=fun i => (i.1.2,i.2)) ⟨Algebra.pull x,U.last⟩
  obtain ⟨l,a⟩ := atom (d:=fun i : D => i) (v:=fun _ => []) one
  obtain ⟨m,b⟩ := atom (d:=fun i : D × F => i.1) (v:=fun i => [i.2]) two
  refine ⟨l++m,?_⟩
  intro i C c q zero free
  have e : ¬Dep C 0 q.1 := fun h => free.2 (single_iff.mp (closure.mono hull.left h))
  have s : ¬Dep (hull C [q.1]) 0 q.2 := fun h => free.1 (single_iff.mp h)
  have e1 := a i C (fun _ mem => c _ (List.mem_append.mpr (.inl mem)))
      (by intro y h; contradiction) _ e
  have e2 := b (i,q.1) (hull C [q.1])
    (fun _ mem => hull.left (c _ (List.mem_append.mpr (.inr mem))))
    (fun _ h => hull.right h) _ s
  exact e2.mp zero ⟨z.2,fun h => e1.mp h ⟨z.1,hz⟩⟩

end UnitCircleNetwork.T4.QE.Packets
namespace UnitCircleNetwork.T4.QE.Packets
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Atoms

variable {F A D X : Type} [Field F] {n k b : Nat}
  {d : A → D} {v : A → List F} {B C : Chords.Base F}
  {P Q : A → Chords.Base F → Prop} {f : A → F} {T : Algebra A F}


variable {U : D → Pt F → Prop} {V : D → Link F}

theorem Fiber.within (inf : Unbounded F)
    (h : Fiber (allCoeff D F) U) :
    ∃ e, ∀ i, ¬Broad (U i) → Within (U i) e := by
  have m : Map (allCoeff D F) (planeAlg D F) Prod.fst :=
    fun f _ => ⟨0,fun i => Plane.const (f i)⟩
  have z : Point (planeAlg D F) Prod.snd :=
    ⟨⟨1,fun _ => .x⟩,⟨1,fun _ => .y⟩⟩
  obtain ⟨e,w⟩ := (h _ _ _ m _ z).within inf
  exact ⟨e,fun i a => w i (notBroad a)⟩

def Propagates (V : Link F) (d e : Nat) :=
  ∀ a f, Plane d f → (∃z,f z ≠ 0) → Within (fun r => ∃q, f q=0 ∧ V a q r) e

theorem Uniform.imageSmall [IsCharP F 0] (cl : T3Fiber.Closed F) (u : Large F)
    (h : Uniform V) (fin : ∀ i a q, Small (V i a q)) (i : D) (a : Pt F)
    {f : Pt F → F} (t : Plane n f) (w : ∃ z, f z ≠ 0) :
    ¬Broad (fun r => ∃q, f q=0 ∧ V i a q r) := by
  have guard : Bind (fun (_ : D) C => Over C a) :=
    ⟨[fun _ => a.1,fun _ => a.2],fun _ _ m =>
      ⟨closure.incl (m _ List.mem_cons_self),
       closure.incl (m _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩⟩
  obtain ⟨B,p,k,y⟩ := (((h.forward cl u.infinite fin).join
    (planeTrivial u.infinite t w)).join guard).enough u i
  intro b
  obtain ⟨r,⟨q,eq,e⟩,g⟩ := b.full p (l:=[]) (Fresh.full trivial)
  exact onCurve k.1 y e (k.2 q eq) ((fullPlane g).weaken span.base)

theorem Uniform.propagate [IsCharP F 0] (cl : T3Fiber.Closed F) (u : Large F)
    (h : Uniform V) (fin : ∀ i a q, Small (V i a q)) (n : Nat) :
    ∃ e, ∀ i, Propagates (V i) n e := by
  let R := {f : Pt F → F // Plane n f}
  let I := D × Pt F × R
  let U := fun i : I => fun r => ∃ q, i.2.2.val q = 0 ∧ V i.1 i.2.1 q r
  have fi : Fiber (allCoeff I F) U := by
    intro X S π m r z
    have j : Point S (fun x => (π x).2.1) :=
      ⟨@m (fun a => a.2.1.1) trivial,@m (fun a => a.2.1.2) trivial⟩
    apply existsPoint cl u.infinite
    intro Y T β g q v
    have ev := planeMem u.infinite (S:=T) (P:=fun i : R => i.val)
      (i:=fun y => (π (β y)).2.2) (fun i => i.property)
      (fun f => g (@m (fun i => f i.2.2) trivial)) v
    exact (Formula.zero ev).both (h _ _ (fun y => (π (β y)).1)
      (fun f => g (@m (fun i => f i.1) trivial)) (j.comp g) v (z.comp g))
  obtain ⟨e,z⟩ := fi.within u.infinite
  exact ⟨e,fun i a f t w =>
    z (i,a,⟨f,t⟩) (h.imageSmall cl u fin i a t w)⟩

end UnitCircleNetwork.T4.QE.Packets

#check UnitCircleNetwork.T4.QE.Packets.planeTrivial
#print axioms UnitCircleNetwork.T4.QE.Packets.planeTrivial
#check UnitCircleNetwork.T4.QE.Packets.Fiber.within
#print axioms UnitCircleNetwork.T4.QE.Packets.Fiber.within
#check UnitCircleNetwork.T4.QE.Packets.Uniform.imageSmall
#print axioms UnitCircleNetwork.T4.QE.Packets.Uniform.imageSmall
#check UnitCircleNetwork.T4.QE.Packets.Uniform.propagate
#print axioms UnitCircleNetwork.T4.QE.Packets.Uniform.propagate
