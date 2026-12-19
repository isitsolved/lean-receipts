import Transit104
/-! Recovered interface for the existential shared-column test.
No dimension assumptions, component enumeration or row-dependent fees. -/
namespace UnitCircleNetwork.T4.QE.Packets
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Atoms

variable {F A D X Y : Type} [Field F] {n k b d h : Nat}
  {B C : Chords.Base F} {S : Algebra A F}
  {V : D → Link F} {W : Link F} {U : D → Allowed F}
  {a a' p p' q q' r t : Pt F} {l : List F}


def track (W : Link F) (a a' q q' : Pt F) :=
  ∃ r, W a q r ∧ W a' q' r

def share (W : Link F) (a a' b b' q' : Pt F) :=
  ∃ q, track W a a' q q' ∧ track W b b' q q'

def high (W : Link F) (a a' b b' : Pt F) :=
  T4.unlimited (share W a a' b b')

def thick (W : Link F) (a a' b b' : Pt F) :=
  Broad (share W a a' b b')

def projected (W : Link F) (a a' b' : Pt F) :=
  ∃ b, thick W a a' b b'

theorem Uniform.track (cl : T3Fiber.Closed F) (inf : Unbounded F) (g : Uniform V) :
    Family (fun i => Packets.track (V i)) := by
  intro A S π co a a' q q' x y z w
  apply existsPoint cl inf
  intro E T σ map r u
  exact (g _ _ (fun j => π (σ j)) (fun f => map (co f)) (x.comp map) (z.comp map) u).both
    (g _ _ (fun j => π (σ j)) (fun f => map (co f)) (y.comp map) (w.comp map) u)

theorem Uniform.footprint (cl : T3Fiber.Closed F) (inf : Unbounded F) (g : Uniform V)
    {i : A → D} (co : ∀ z : D → F, S.mem (fun a => z (i a)))
    {a a' b b' : A → Pt F} (x : Point S a) (y : Point S a')
    (z : Point S b) (w : Point S b') :
    Fiber S (fun j => share (V (i j)) (a j) (a' j) (b j) (b' j)) := by
  intro E T π m q' t'
  apply existsPoint cl inf
  intro G R σ r q t
  have v := g.track cl inf
  let u := fun j => i (π (σ j))
  have c : ∀ f : D → F, R.mem (fun j => f (u j)) := fun f => r (m (co f))
  exact (v _ _ u c ((x.comp m).comp r) ((y.comp m).comp r) t (t'.comp r)).both
    (v _ _ u c ((z.comp m).comp r) ((w.comp m).comp r) t (t'.comp r))

theorem Uniform.limits (cl : T3Fiber.Closed F) (inf : Unbounded F) (g : Uniform V) :
    Fiber (allCoeff (D × Pair F × Pair F) F)
      (fun i => share (V i.1) i.2.1.1 i.2.1.2 i.2.2.1 i.2.2.2) :=
  g.footprint (A:=D × Pair F × Pair F) (S:=allCoeff (D × Pair F × Pair F) F) cl inf (i:=Prod.fst) (a:=fun i => i.2.1.1) (a':=fun i => i.2.1.2)
    (b:=fun i => i.2.2.1) (b':=fun i => i.2.2.2)
    (fun _ => trivial) ⟨trivial,trivial⟩ ⟨trivial,trivial⟩
    ⟨trivial,trivial⟩ ⟨trivial,trivial⟩

theorem Uniform.high (cl : T3Fiber.Closed F) (inf : Unbounded F) (g : Uniform V) :
    Family (fun i => Packets.high (V i)) :=
  fun _ _ _ co {_ _ _ _} x y z w => (g.footprint cl inf co x y z w).infinite cl inf

theorem Uniform.heavy (cl : T3Fiber.Closed F) (inf : Unbounded F) (g : Uniform V) :
    Family (fun i => Packets.thick (V i)) :=
  fun _ _ _ co {_ _ _ _} x y z w => (g.footprint cl inf co x y z w).broad inf

theorem Uniform.project3 (cl : T3Fiber.Closed F) (inf : Unbounded F) (g : Uniform V) :
    Uniform (fun i => projected (V i)) := by
  intro A S π co a a' b' x y w
  apply existsPoint cl inf
  intro E T σ m b z
  exact g.heavy cl inf _ _ (fun j => π (σ j)) (fun f => m (co f))
    (x.comp m) (y.comp m) z (w.comp m)

structure Bounded (W : Link F) (k : Nat) : Prop where
  right : ∀ a q, AtMost (W a q) k
  middle : ∀ a r, AtMost (fun q => W a q r) k
  left : ∀ q r, AtMost (fun a => W a q r) k

theorem Uniform.bounded (cl : T3Fiber.Closed F) (inf : Unbounded F) (g : Uniform V)
    (f : ∀ i a q, Small (V i a q)) (r : ∀ i a s, Small (fun q => V i a q s))
    (cyc : ∀ i q s, Small (fun a => V i a q s)) :
    ∃ k, ∀ i, Bounded (V i) k := by
  obtain ⟨i,x⟩ := g.cap cl inf
  obtain ⟨j,y⟩ := g.swap.cap cl inf
  obtain ⟨l,z⟩ := g.cyclic.cap cl inf
  refine ⟨i+j+l,fun t => ⟨?_,?_,?_⟩⟩
  · exact fun a q => (x t a q (f t a q).avoid).increase (by omega)
  · exact fun a s => (y t a s (r t a s).avoid).increase (by omega)
  · exact fun q s => (z t q s (cyc t q s).avoid).increase (by omega)

omit [Field F] in
theorem Bounded.track (b : Bounded W k) (a a' q' : Pt F) :
    AtMost (fun q => Packets.track W a a' q q') (k*k) := by
  refine ((b.right a' q').proj
    (Q:=fun r q => W a q r) (fun r _ => b.middle a r)).weaken ?_
  rintro q ⟨s,e,f⟩
  exact ⟨s,f,e⟩

omit [Field F] in
theorem Bounded.paths (b : Bounded W k) (a a' p' q' : Pt F) :
    AtMost (fun p => share W a a' p p' q') (k*(k*(k*k))) := by
  have u := (b.right a' q').proj
    (Q:=fun s p => ∃ q, W a q s ∧ ∃ t, W p' q' t ∧ W p q t)
    (fun s _ => (b.middle a s).proj
      (Q:=fun q p => ∃ t, W p' q' t ∧ W p q t)
      (fun q _ => (b.right p' q').proj (Q:=fun t p => W p q t)
        (fun t _ => b.left q t)))
  apply u.weaken
  rintro p ⟨q,⟨s,x,y⟩,t,z,w⟩
  exact ⟨s,y,q,x,t,w,z⟩

omit [Field F] in
theorem commonPoint {L : List X} {R : X → Pt F → Prop}
    (h : ∀ x, x ∈ L → Broad (R x)) : Broad (fun t => ∀ x, x ∈ L → R x t) := by
  induction L with
  | nil =>
    have a : Cofinite (fun _ : F => True) :=
      ⟨0,⟨fun x => (x.property trivial).elim,fun x _ _ => (x.property trivial).elim⟩⟩
    simpa [Broad] using (show Cofinite (fun _ : F => Cofinite (fun _ : F => True)) from
      Small.sub a (fun _ t _ => t a))
  | cons x L ih =>
    have a := h x List.mem_cons_self
    have b := ih (fun y u => h _ (List.mem_cons_of_mem _ u))
    simpa only [List.forall_mem_cons] using a.meet b

omit [Field F] in
theorem Bounded.thick' (inf : Unbounded F) (b : Bounded W k) (a a' p' : Pt F) :
    AtMost (fun p => thick W a a' p p') (k*(k*(k*k))) := by
  apply AtMost.of_list
  intro L nodup h
  obtain ⟨q',x⟩ := (commonPoint (L:=L) (R:=fun p => share W a a' p p') h).get inf
  exact (b.paths a a' p' q').list L nodup x

end UnitCircleNetwork.T4.QE.Packets

#check UnitCircleNetwork.T4.QE.Packets.Uniform.track
#print axioms UnitCircleNetwork.T4.QE.Packets.Uniform.track
#check UnitCircleNetwork.T4.QE.Packets.Uniform.footprint
#print axioms UnitCircleNetwork.T4.QE.Packets.Uniform.footprint
#check UnitCircleNetwork.T4.QE.Packets.Uniform.limits
#print axioms UnitCircleNetwork.T4.QE.Packets.Uniform.limits
#check UnitCircleNetwork.T4.QE.Packets.Uniform.high
#print axioms UnitCircleNetwork.T4.QE.Packets.Uniform.high
#check UnitCircleNetwork.T4.QE.Packets.Uniform.heavy
#print axioms UnitCircleNetwork.T4.QE.Packets.Uniform.heavy
#check UnitCircleNetwork.T4.QE.Packets.Uniform.project3
#print axioms UnitCircleNetwork.T4.QE.Packets.Uniform.project3
#check UnitCircleNetwork.T4.QE.Packets.Uniform.bounded
#print axioms UnitCircleNetwork.T4.QE.Packets.Uniform.bounded
#check UnitCircleNetwork.T4.QE.Packets.Bounded.track
#print axioms UnitCircleNetwork.T4.QE.Packets.Bounded.track
#check UnitCircleNetwork.T4.QE.Packets.Bounded.paths
#print axioms UnitCircleNetwork.T4.QE.Packets.Bounded.paths
#check UnitCircleNetwork.T4.QE.Packets.commonPoint
#print axioms UnitCircleNetwork.T4.QE.Packets.commonPoint
#check UnitCircleNetwork.T4.QE.Packets.Bounded.thick'
#print axioms UnitCircleNetwork.T4.QE.Packets.Bounded.thick'
