import JetLimit104
namespace UnitCircleNetwork.T4.QE.Velocity
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Chords.T3Fiber.Curve
  E104Plane E104Plane.Paired Packets T4.Atoms
variable {F : Type} [Field F] {k K : Chords.Base F} {p q c : Pt F}
variable {P Q R C : Jet F} {I A J : Type} {i : I}
  {S : Algebra A F} {T₀ : Algebra J F} {d : A → I} {π : J → A}
  {G : I → Jet F → Prop} {f : A → F}

namespace UniformJet
variable (g : UniformJet G) (cl : T3Fiber.Closed F) (inf : Unbounded F)
include g cl inf

theorem thinFront : Bind (fun i B => ∀ x y, ¬vert G i x → live G i (x,y) → Dep B x y) := by
  let d := fun z : I×F => z.1
  let v := fun z : I×F => [z.2]
  let S := inventory d v
  have h : S.mem Prod.snd := ⟨[],fun _ _ _ u => u _ List.mem_cons_self⟩
  have t : Tags S.more (fun j => j.1.1) :=
    Tags.comp (d:=d) (S:=S) (π:=Prod.fst) (params d v) (fun _ u => Algebra.pull u)
  have p : Point S.more (fun a => (a.1.2,a.2)) := ⟨Algebra.pull h,S.last⟩
  apply (Packets.scalar inf (g.firstLive cl inf t p)).freeze
  intro i B w x y u h
  exact single_iff.mp (w (i,x) rfl _ hull.left (fun _ e => hull.right e) (smallOfNot u) y h)


theorem axes : Bind (fun i B => ∀ p, live G i p →
    (¬vert G i p.1 → Dep B p.1 p.2) ∧ (¬horiz G i p.2 → Dep B p.2 p.1)) := by
  apply ((g.thinFront cl inf).join (g.thinSide cl inf)).imp
  exact fun _ _ h p u => ⟨fun v => h.1 p.1 p.2 v u,fun v => h.2 p.1 p.2 v u⟩

end UniformJet
end UnitCircleNetwork.T4.QE.Velocity
