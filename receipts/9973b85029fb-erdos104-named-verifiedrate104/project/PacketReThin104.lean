import PacketReRankNames104
/-! Uniform projection of thick fibers for the retained-grid bound.
Every scalar list is arbitrary, and the degrees are chosen before any
actual point, occupation count or varying coefficient is supplied. -/
namespace UnitCircleNetwork.T4.QE.Packets
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Atoms

variable {F A D X Y : Type} [Field F] {n k b d h : Nat}
  {B C : Chords.Base F} {S : Algebra A F}
  {V : D → Link F} {W : Link F} {U : D → Allowed F}
  {a a' p p' q q' r t : Pt F} {l : List F}


def Tight (p : X → Pt F) (d h : Nat) :=
  ∀ f, Plane d f → (∃ x, f x ≠ 0) → AtMost (fun i => f (p i)=0) h

theorem Tight.low {p : X → Pt F} (x : Tight p d h) (m : b≤d) :
    Tight p b h := fun f z n => x f (upPlane z m) n

theorem Tight.count {p : X → Pt F} (x : Tight p d h) {q : Pt F → Prop}
    (w : Within q d) : AtMost (fun i => q (p i)) h := by
  obtain ⟨f,z,c,t⟩ := w
  exact (x f z c).weaken (fun _ v => t _ v)

variable {R : D → Pt F → Pt F → Prop}

def Bi (R : D → Pt F → Pt F → Prop) :=
  ∀ (A : Type) (S : Algebra A F) (i : A → D),
    (∀ z : D → F, S.mem (fun t => z (i t))) →
    ∀ ⦃p q⦄, Point S p → Point S q → Formula S (fun t => R (i t) (p t) (q t))

theorem Uniform.project2 (cl : T3Fiber.Closed F) (inf : Unbounded F) (g : Uniform V) :
    Bi (fun i => firstLarge (V i)) := by
  intro A S i c p q x y
  have f : Fiber S (fun t a => V (i t) a (p t) (q t)) :=
    fun _ _ π m _ z => g _ _ (fun j => i (π j)) (fun v => m (c v)) z (x.comp m) (y.comp m)
  exact f.infinite cl inf

theorem Bi.leaf (g : Bi R) :
    Fiber (allCoeff (D × Pt F) F) (fun a => R a.1 a.2) :=
  fun _ _ π m _ z => g _ _ (fun t => (π t).1) (fun f => @m (fun a => f a.1) trivial)
    (p:=fun t => (π t).2) ⟨@m (fun a => a.2.1) trivial,@m (fun a => a.2.2) trivial⟩ z

theorem Bi.face (inf : Unbounded F) (g : Bi R) :
    Fiber (allCoeff D F) (fun i a => Broad (R i a)) := by
  intro A S π m a x
  have f : Fiber S (fun t => R (π t) (a t)) :=
    fun _ _ σ w _ z => g _ _ (fun j => π (σ j)) (fun v => w (@m v trivial)) (x.comp w) z
  exact f.broad inf

theorem Uniform.face (inf : Unbounded F) (g : Uniform V) :
    Bi (fun i a p => Broad (V i a p)) := by
  intro A S i c p q x y
  have f : Fiber S (fun t => V (i t) (p t) (q t)) :=
    fun _ _ π m _ z => g _ _ (fun j => i (π j)) (fun v => m (c v)) (x.comp m) (y.comp m) z
  exact f.broad inf

theorem fourFace (inf : Unbounded F) (g : Family U) :
    Uniform (fun i a p q => Broad (U i a p q)) := by
  intro A S i c p q r x y z
  have f : Fiber S (fun t => U (i t) (p t) (q t) (r t)) :=
    fun _ _ π m _ l => g _ _ (fun j => i (π j)) (fun v => m (c v))
      (x.comp m) (y.comp m) (z.comp m) l
  exact f.broad inf

theorem fourLeaf (g : Family U) :
    Fiber (allCoeff (D × Pt F × Pair F) F)
      (fun a => U a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  fun _ _ π m _ z => g _ _ (fun t => (π t).1) (fun f => @m (fun a => f a.1) trivial)
    (p:=fun t => (π t).2.1) (q:=fun t => (π t).2.2.1) (r:=fun t => (π t).2.2.2)
    ⟨@m (fun a => a.2.1.1) trivial,@m (fun a => a.2.1.2) trivial⟩
    ⟨@m (fun a => a.2.2.1.1) trivial,@m (fun a => a.2.2.1.2) trivial⟩
    ⟨@m (fun a => a.2.2.2.1) trivial,@m (fun a => a.2.2.2.2) trivial⟩ z

def Thin2 (R : Pt F → Pt F → Prop) :=
  ¬Broad (fun x => Broad (R x))
def Thin3 (W : Link F) :=
  ¬Broad (fun x => Broad (fun y => Broad (W x y)))
def Thin4 (W : Allowed F) :=
  ¬Broad (fun x => Broad (fun y => Broad (fun z => Broad (W x y z))))

theorem exclude2 [IsCharP F 0] {R : Pt F → Pt F → Prop} (p : Plenty B)
    (avoid : ∀ x y, Full B (xy x++xy y) → ¬ R x y) : Thin2 R := by
  intro all
  obtain ⟨x,h,r⟩ := all.full p (Fresh.full (show Fresh B [] from trivial))
  rw [List.append_nil] at r
  obtain ⟨y,e,m⟩ := h.full p r
  exact avoid _ _ m.flip e

theorem exclude3 [IsCharP F 0] (p : Plenty B)
    (avoid : ∀ x y z, Full B (xy x++xy y++xy z) → ¬W x y z) : Thin3 W := by
  intro all
  obtain ⟨x,h,r⟩ := all.full p (Fresh.full (show Fresh B [] from trivial))
  rw [List.append_nil] at r
  obtain ⟨y,e,m⟩ := h.full p r
  obtain ⟨z,w,t⟩ := e.full p m
  exact avoid x y z (t.permute (by intro a h; simp at h ⊢; grind)
    (by simp only [List.length_append]; omega)) w

theorem exclude4 [IsCharP F 0] {U : Allowed F} (p : Plenty B)
    (avoid : ∀ x y z t, Full B (xy x++xy y++xy z++xy t) → ¬U x y z t) : Thin4 U := by
  intro all
  obtain ⟨x,h,r⟩ := all.full p (Fresh.full (show Fresh B [] from trivial))
  rw [List.append_nil] at r
  obtain ⟨y,e,m⟩ := h.full p r
  obtain ⟨z,w,t⟩ := e.full p m
  obtain ⟨c,j,k⟩ := w.full p t
  exact avoid x y z c (k.permute (by intro a h; simp at h ⊢; grind)
    (by simp only [List.length_append]; omega)) j

private theorem nextSlice {a m : Nat} {Z : X → Pt F → Prop} {p : Y → Pt F}
    (size : AtMost (fun _ : X => True) a) (size' : AtMost (fun _ : Y => True) n)
    (bad : AtMost (fun x => Broad (Z x)) m)
    (profile : ∀ x, ¬Broad (Z x) → Within (Z x) d) (fee : Tight p d h) :
    AtMost (fun z : X × Y => Z z.1 (p z.2)) (m*n+a*h) := by
  have e := rows (Q:=fun _ _ => (True : Prop)) bad (fun _ _ => size')
  have f := rows (Q:=fun x y => Z x (p y)) (size.weaken
    (P:=fun x => ¬Broad (Z x)) (fun _ _ => trivial))
    (fun x t => fee.count (profile x t))
  apply (e.union f).weaken
  intro z w
  by_cases t : Broad (Z z.1)
  · exact .inl ⟨t,trivial⟩
  exact .inr ⟨t,w⟩

omit [Field F] in
private theorem squareGrid (sx : AtMost (fun _ : X => True) n) :
    AtMost (fun _ : X × X => True) (n^2) := by
  rw [Nat.pow_two]
  exact (rows (Q:=fun _ _ => True) sx (fun _ _ => sx)).weaken (fun _ _ => ⟨trivial,trivial⟩)

theorem Bi.thin (inf : Unbounded F) (g : Bi R) :
    ∃ d, ∀ i, Thin2 (R i) → ∀ {X Y : Type} {n h : Nat} {p : X → Pt F} {q : Y → Pt F},
      AtMost (fun _ : X => True) n → AtMost (fun _ : Y => True) n →
      Tight p d h → Tight q d h →
      AtMost (fun z : X × Y => R i (p z.1) (q z.2)) (2*h*n) := by
  obtain ⟨j,base⟩ := (g.face inf).within inf
  obtain ⟨k,leaf⟩ := g.leaf.within inf
  refine ⟨j+k,?_⟩
  intro i t X Y n h p q u v x y
  have e := nextSlice (Z:=fun z => R i (p z)) u v
    ((x.low (Nat.le_add_right _ _)).count (base i t))
    (fun z => leaf (i,p z)) (y.low (Nat.le_add_left _ _))
  rw [Nat.mul_comm n h,←Nat.two_mul,←Nat.mul_assoc] at e
  exact e

theorem Uniform.thin (inf : Unbounded F) (g : Uniform V) :
    ∃ d, ∀ i, Thin3 (V i) → ∀ {X : Type} {n h : Nat} {p : X → Pt F},
      AtMost (fun _ : X => True) n → Tight p d h →
      AtMost (fun z : (X × X) × X => V i (p z.1.1) (p z.1.2) (p z.2)) (3*h*n^2) := by
  obtain ⟨j,base⟩ := (g.face inf).thin inf
  obtain ⟨k,leaf⟩ := g.last.within inf
  refine ⟨j+k,?_⟩
  intro i t X n h p u x
  have f := x.low (Nat.le_add_right j k)
  have e := nextSlice (Z:=fun z : X × X => V i (p z.1) (p z.2)) (squareGrid u) u
    (base i t u u f f) (fun z => leaf (i,p z.1,p z.2)) (x.low (Nat.le_add_left _ _))
  rw [Nat.mul_assoc (2*h),←Nat.pow_two,Nat.mul_comm (n^2) h] at e
  rw [show 3*h=2*h+h by omega,Nat.add_mul]
  exact e

theorem fourThin (inf : Unbounded F) (g : Family U) :
    ∃ d, ∀ i, Thin4 (U i) → ∀ {X : Type} {n h : Nat} {p : X → Pt F},
      AtMost (fun _ : X => True) n → Tight p d h →
      AtMost (fun z : ((X × X) × X) × X =>
        U i (p z.1.1.1) (p z.1.1.2) (p z.1.2) (p z.2)) (4*h*n^3) := by
  obtain ⟨j,base⟩ := (fourFace inf g).thin inf
  obtain ⟨k,leaf⟩ := (fourLeaf g).within inf
  refine ⟨j+k,?_⟩
  intro i t X n h p u x
  have v := (rows (Q:=fun _ _ => True) (squareGrid u) (fun _ _ => u)).weaken
    (P:=fun _ : (X × X) × X => True) (fun _ _ => ⟨trivial,trivial⟩)
  rw [←Nat.pow_succ] at v
  have e := nextSlice (Z:=fun z : (X × X) × X =>
      U i (p z.1.1) (p z.1.2) (p z.2)) v u (base i t u (x.low (Nat.le_add_right _ _)))
    (fun z => leaf (i,p z.1.1,p z.1.2,p z.2)) (x.low (Nat.le_add_left _ _))
  rw [Nat.mul_assoc (3*h),←Nat.pow_succ,Nat.mul_comm (n^3) h] at e
  rw [show 4*h=3*h+h by omega,Nat.add_mul]
  exact e

end UnitCircleNetwork.T4.QE.Packets

#check UnitCircleNetwork.T4.QE.Packets.Tight.low
#print axioms UnitCircleNetwork.T4.QE.Packets.Tight.low
#check UnitCircleNetwork.T4.QE.Packets.Tight.count
#print axioms UnitCircleNetwork.T4.QE.Packets.Tight.count
#check UnitCircleNetwork.T4.QE.Packets.Uniform.project2
#print axioms UnitCircleNetwork.T4.QE.Packets.Uniform.project2
#check UnitCircleNetwork.T4.QE.Packets.Bi.leaf
#print axioms UnitCircleNetwork.T4.QE.Packets.Bi.leaf
#check UnitCircleNetwork.T4.QE.Packets.Bi.face
#print axioms UnitCircleNetwork.T4.QE.Packets.Bi.face
#check UnitCircleNetwork.T4.QE.Packets.Uniform.face
#print axioms UnitCircleNetwork.T4.QE.Packets.Uniform.face
#check UnitCircleNetwork.T4.QE.Packets.fourFace
#print axioms UnitCircleNetwork.T4.QE.Packets.fourFace
#check UnitCircleNetwork.T4.QE.Packets.fourLeaf
#print axioms UnitCircleNetwork.T4.QE.Packets.fourLeaf
#check UnitCircleNetwork.T4.QE.Packets.exclude2
#print axioms UnitCircleNetwork.T4.QE.Packets.exclude2
#check UnitCircleNetwork.T4.QE.Packets.exclude3
#print axioms UnitCircleNetwork.T4.QE.Packets.exclude3
#check UnitCircleNetwork.T4.QE.Packets.exclude4
#print axioms UnitCircleNetwork.T4.QE.Packets.exclude4
#check UnitCircleNetwork.T4.QE.Packets.Bi.thin
#print axioms UnitCircleNetwork.T4.QE.Packets.Bi.thin
#check UnitCircleNetwork.T4.QE.Packets.Uniform.thin
#print axioms UnitCircleNetwork.T4.QE.Packets.Uniform.thin
#check UnitCircleNetwork.T4.QE.Packets.fourThin
#print axioms UnitCircleNetwork.T4.QE.Packets.fourThin
