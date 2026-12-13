import Packets104

/-! A nonzero chord polynomial defines a uniformly constructible finite-fiber link. -/

namespace UnitCircleNetwork.T4.QE.ChordLink
open Lean.Grind Chords Chords.T3Fiber Packets
variable {F A : Type} [Field F] {d : Nat}

structure PolyD (F : Type) [Field F] (d : Nat) where
  f : Pt F → F
  plane : Plane d f
  nz : ∃ v, f v ≠ 0

def goodX (G : PolyD F d) (a : F) := ∃ b, G.f (a,b) ≠ 0
def goodY (G : PolyD F d) (b : F) := ∃ a, G.f (a,b) ≠ 0

def rel (G : PolyD F d) (a q r : Pt F) :=
  (∃ c, Triple a q r c) ∧ openTri a q r ∧
    goodX G (dist2 a q) ∧ goodY G (dist2 a r) ∧ G.f (dist2 a q,dist2 a r)=0

theorem finiteBadX (G : PolyD F d) :
    AtMost (fun a => ¬goodX G a) d := by
  obtain ⟨⟨a,b⟩,h⟩ := G.nz
  refine ((G.plane.horizontal b).roots ⟨a,h⟩).weaken ?_
  intro X hX
  exact Classical.byContradiction fun h => hX ⟨b,h⟩

theorem finiteBadY (G : PolyD F d) :
    AtMost (fun b => ¬goodY G b) d := by
  obtain ⟨⟨a,b⟩,h⟩ := G.nz
  refine ((G.plane.vertical a).roots ⟨b,h⟩).weaken ?_
  intro Y hY
  exact Classical.byContradiction fun h => hY ⟨a,h⟩

private theorem distPlane (p : Pt F) (b : F) : Plane 2 (fun q => dist2 p q - b) := by
  have hx : Plane 1 (fun q : Pt F => q.1 + -p.1) :=
    Plane.x.add ((Plane.const (-p.1)).step)
  have hy : Plane 1 (fun q : Pt F => q.2 + -p.2) :=
    Plane.y.add ((Plane.const (-p.2)).step)
  have e := (hx.mul hy).add ((Plane.const (-b)).step.step)
  apply Eq.mp ?_ e
  congr 1
  funext q
  unfold dist2
  grind

private theorem distProper [IsCharP F 0] {p c : Pt F} (hp : on p c) (b : F) :
    properAt (fun q => dist2 p q - b) c := by
  obtain ⟨u,hu,htu⟩ := on_turn (Chords.symm hp)
  by_cases hb : b = 0
  · refine ⟨-u,by grind,?_⟩
    have hi := Field.mul_inv_cancel hu
    have hj := Field.mul_inv_cancel (show -u ≠ 0 by grind)
    rw [hb,htu]
    unfold turn dist2
    grind
  · refine ⟨u,hu,?_⟩
    rw [←htu]
    unfold dist2
    grind

private theorem fixedDist [IsCharP F 0] {p c : Pt F} (hp : on p c) (b : F) :
    AtMost (fun q => on q c ∧ dist2 p q = b) 4 := by
  have z := (distPlane p b).base.cut c (distProper hp b)
  refine z.weaken ?_
  intro q h
  change dist2 p q - b = 0 ∧ on q c
  exact ⟨by rw [h.2]; grind,h.1⟩

theorem lastSmall [IsCharP F 0] (G : PolyD F d) (a q : Pt F) :
    Atoms.Small (rel G a q) := by
  by_cases g : goodX G (dist2 a q)
  · have roots := (G.plane.vertical (dist2 a q)).roots g
    have z := (centerCount a q).proj (Q:=fun c r =>
      ∃ b, G.f (dist2 a q,b)=0 ∧ (on r c ∧ dist2 a r = b))
      (fun c hc => roots.proj (fun b _ => fixedDist hc.2.1 b))
    exact ⟨_,z.weaken (fun r h => by
      obtain ⟨c,t⟩ := h.1
      exact ⟨c,⟨t.2.2.2.1,t.1,t.2.1⟩,dist2 a r,h.2.2.2.2,t.2.2.1,rfl⟩)⟩
  · refine ⟨0,⟨fun r => False.elim (g r.property.2.2.1),
      fun r _ _ => False.elim (g r.property.2.2.1)⟩⟩

theorem middleSmall [IsCharP F 0] (G : PolyD F d) (a r : Pt F) :
    Atoms.Small (fun q => rel G a q r) := by
  by_cases g : goodY G (dist2 a r)
  · have roots := (G.plane.horizontal (dist2 a r)).roots g
    have z := (centerCount a r).proj (Q:=fun c q =>
      ∃ b, G.f (b,dist2 a r)=0 ∧ (on q c ∧ dist2 a q = b))
      (fun c hc => roots.proj (fun b _ => fixedDist hc.2.1 b))
    exact ⟨_,z.weaken (fun q h => by
      obtain ⟨c,t⟩ := h.1
      exact ⟨c,⟨t.2.2.2.2.2,t.1,t.2.2.1⟩,dist2 a q,h.2.2.2.2,t.2.1,rfl⟩)⟩
  · refine ⟨0,⟨fun q => False.elim (g q.property.2.2.2.1),
      fun q _ _ => False.elim (g q.property.2.2.2.1)⟩⟩

private theorem distMem {S : Algebra A F} {a q : A → Pt F}
    (ha : Point S a) (hq : Point S q) : S.mem (fun i => dist2 (a i) (q i)) :=
  S.mul (S.sub ha.1 hq.1) (S.sub ha.2 hq.2)

theorem uniform (closed : T3Fiber.Closed F) (inf : Unbounded F) :
    Packets.Uniform (rel (F:=F) (d:=d)) := by
  intro A S G coeff a q r ha hq hr
  have u := distMem ha hq
  have v := distMem ha hr
  have gx : Formula S (fun i => goodX (G i) (dist2 (a i) (q i))) := by
    apply eliminate (S:=S) (R:=fun (b : A × F) => (G b.1).f (dist2 (a b.1) (q b.1),b.2) ≠ 0) closed inf
    refine (Formula.zero (planeMem (D:=PolyD F d) inf (fun g => g.plane)
      (i:=fun (b : A × F) => G b.1) (fun f => Algebra.pull (coeff f))
      (p:=fun b => (dist2 (a b.1) (q b.1),b.2))
      ⟨Algebra.pull u,S.last⟩)).neg
  have gy : Formula S (fun i => goodY (G i) (dist2 (a i) (r i))) := by
    apply eliminate (S:=S) (R:=fun (b : A × F) => (G b.1).f (b.2,dist2 (a b.1) (r b.1)) ≠ 0) closed inf
    refine (Formula.zero (planeMem (D:=PolyD F d) inf (fun g => g.plane)
      (i:=fun (b : A × F) => G b.1) (fun f => Algebra.pull (coeff f))
      (p:=fun b => (b.2,dist2 (a b.1) (r b.1)))
      ⟨S.last,Algebra.pull v⟩)).neg
  have tr : Formula S (fun i => ∃ c, Triple (a i) (q i) (r i) c) := by
    exact existsPoint closed inf (fun _ _ _ h _ c => tri (ha.comp h) (hq.comp h) (hr.comp h) c)
  have op : Formula S (fun i => openTri (a i) (q i) (r i)) :=
    (gap4Test hr ha).both ((gap4Test hq hr).both (gap4Test ha hq))
  have f : Formula S (fun i => (G i).f (dist2 (a i) (q i),dist2 (a i) (r i)) = 0) :=
    Formula.zero (planeMem inf (fun i => i.plane) coeff ⟨u,v⟩)
  exact tr.both (op.both (gx.both (gy.both f)))

end UnitCircleNetwork.T4.QE.ChordLink
#print axioms UnitCircleNetwork.T4.QE.ChordLink.uniform
#print axioms UnitCircleNetwork.T4.QE.ChordLink.lastSmall
#print axioms UnitCircleNetwork.T4.QE.ChordLink.middleSmall
