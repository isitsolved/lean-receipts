import D1Cost104
import C4Mix104

namespace Erdos104D1
open Erdos104.OrderDet Erdos104C4 Finset UnitCircleNetwork UnitCircleNetwork.T4.QE
noncomputable section
open scoped Classical
variable {K F X Y : Type} [Field K] [Field F] {P I : Type*} {S : Finset P}
    {v : P → LocalOrder K} {B D E T : ℝ} {L : Finset I} {w : I → ℝ}
    {a : Y → Jet K} {R : I → X → Y → Prop} {u : X → Jet K}
    {U : Finset X} {V : Finset Y} {n p : ℕ} {s : Steps L w S T}
    {ev : K →+* F} {ε : ℝ}

def mirrorJet (u : Jet K) : Jet K := (u.1.swap,u.2.swap)

theorem mirror_pay {z : Jet K} (h : Paid S v B z) :
    Paid S v B (mirrorJet z) := by
  obtain ⟨q,t,i⟩ := h
  exact ⟨q,t,fun j => ⟨(i j).2.1,(i j).1,(i j).2.2.2,(i j).2.2.1⟩⟩

theorem Test.mirror (m : Test s v U V u a R B p n) :
    Test s v U V (mirrorJet ∘ u) (mirrorJet ∘ a) R B p n := by
  refine ⟨m.prod,m.unit,fun x => mirror_pay (m.pay x),fun y => mirror_pay (m.cover y),
    m.cost,?_,m.hn,m.left,m.right,m.few⟩
  intro i hi x y e
  have h₁ : dist4 (mirrorJet (u x)) (mirrorJet (a y)) = dist4 (u x) (a y) := by
    simp only [dist4,mirrorJet,Prod.swap]; ring
  have h₂ : dot4 (mirrorJet (u x)) (mirrorJet (a y)) = dot4 (u x) (a y) := by
    simp only [dot4,mirrorJet,Prod.swap]; ring
  simpa only [Function.comp_apply,near,h₁,h₂] using m.active i hi x y e

theorem Test.flip (m : Test s v U V u a R B p n) :
    Test s v V U a u (Erdos104C4.flip R) B p n := by
  refine ⟨m.prod,m.unit,m.cover,m.pay,m.cost,?_,m.hn,m.right,m.left,m.few.rev⟩
  intro i hi y x e
  have h₁ : dist4 (a y) (u x) = dist4 (u x) (a y) := by unfold dist4;ring
  have h₂ : dot4 (a y) (u x) = dot4 (u x) (a y) := by unfold dot4;ring
  simpa only [near,h₁,h₂] using m.active i hi x y e

def image (ev : K →+* F) (z : K×K) := (ev z.1,ev z.2)

theorem Test.both [CharZero K] [Infinite K] (e : Precision ε)
    (m : Test s v U V u a R B e.p n)
    (cx : Clear U (points ev u) (2*e.d) e.p n)
    (cy : Clear V (points ev a) (2*e.d) e.p n) :
    ∃ h : Velocity.Signals F (2*e.d),
      missed L w U V R (fun x => Velocity.accepts h (points ev u x) (image ev (u x).2))
        ≤ 2*ε*n^2*B := by
  obtain ⟨l,q⟩ := Test.single e m cx cy
  obtain ⟨r,t⟩ := Test.single e m.mirror cx.swap cy.swap
  let h : Velocity.Scalar F (2*e.d) :=
    ⟨fun p => r.ev p.swap,fun t => by
      have g {i : ℕ} {f : F × F → F} (w : T4.Plane i f) :
          T4.Plane i (fun p => f p.swap) := by
        induction w with
        | const x => exact .const _
        | x => exact .y
        | y => exact .x
        | add _ _ a b => exact a.add b
        | mul _ _ a b => exact a.mul b
        | step _ a => exact a.step
      exact g (r.plane t),fun p => r.vertical p.swap⟩
  let f x := l.fits (points ev u x) (ev (u x).2.1)
  let g x := h.fits (points ev u x) (ev (u x).2.2)
  exact ⟨(l,h),(missed_and s.pos R f g).trans ((add_le_add q t).trans_eq (by ring))⟩

def forV (u : X → Velocity.Jet K) : X → Jet K := fun x => ((u x).x,(u x).v)
def forW (u : X → Velocity.Jet K) : X → Jet K := fun x => ((u x).x,(u x).w)

def view (ev : K →+* F) (z : Velocity.Jet K) : Velocity.Jet F :=
  ⟨image ev z.x,image ev z.v,image ev z.w⟩

structure Pair (s : Steps L w S T) (v : P → LocalOrder K) (U : Finset X) (V : Finset Y)
    (l : X → Velocity.Jet K) (r : Y → Velocity.Jet K)
    (R : I → X → Y → Prop) (B : ℝ) (p n : ℕ) : Prop where
  left : Test s v U V (forV l) (forV r) R B p n
  right : Test s v U V (forW l) (forW r) R B p n

variable {l : X → Velocity.Jet K} {r : Y → Velocity.Jet K}

theorem Pair.reverse (m : Pair s v U V l r R B p n) :
    Pair s v V U r l (Erdos104C4.flip R) B p n := ⟨m.left.flip,m.right.flip⟩

theorem Pair.four [CharZero K] [Infinite K] (e : Precision ε)
    (m : Pair s v U V l r R B e.p n)
    (cx : Clear U (fun x => (view ev (l x)).x) (2*e.d) e.p n)
    (cy : Clear V (fun y => (view ev (r y)).x) (2*e.d) e.p n) :
    ∃ h : Velocity.ControlPair F (2*e.d),
      missed L w U V R (fun x => Velocity.lawful h (view ev (l x))) ≤ 4*ε*n^2*B := by
  obtain ⟨a,q⟩ := Test.both (ev:=ev) e m.left cx cy
  obtain ⟨b,t⟩ := Test.both (ev:=ev) e m.right cx cy
  let f x := Velocity.accepts a (view ev (l x)).x (view ev (l x)).v
  let g x := Velocity.accepts b (view ev (l x)).x (view ev (l x)).w
  exact ⟨(a,b),(missed_and s.pos R f g).trans ((add_le_add q t).trans_eq (by ring))⟩

end
end Erdos104D1
#print axioms Erdos104D1.Pair.four
