import B3Pair104
namespace UnitCircleNetwork.B3
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber
  T4 T4.QE T4.QE.Packets T4.Atoms Cutting
variable {F X Y Z : Type} [Field F] {S : RealSlice F} {H : X → Y → Z → Prop}
  {R R' : Realization F H} {n e h k m l : Nat}
  {x : X} {y : Y} {z : Z}


namespace Pairing

theorem speaks (g : Pairing S n R R') {i : X × X} {a x : X}
    (prop : Away (R.p i.1) (R'.p i.1) (R.p a) ∧ Away (R.p i.1) (R'.p i.1) (R'.p a))
    (hard : bad H m i (a,x)) (contact : H x y z)
    {L : F → Prop} {D : Pt F → Prop} {E : F → Prop} (em : AtMost E m)
    (charge : ∀ X Z R₀ c d T, asks (R.p i.1) (R'.p i.1) (R.p i.2) (R'.p i.2)
      (R.p a) (R'.p a) (R.q y) (R.p x) (R'.p x) X Z R₀ c d T →
      L (R.p x).1 ∨ L (R'.p x).1 ∨ E c.1 ∨ E d.1 ∨ D T) :
    L (R.p x).1 ∨ L (R'.p x).1 ∨ D (R.r z) := by
  apply Classical.byContradiction
  intro no
  apply hard
  rw [Nat.two_mul]
  apply ((charged g.a i (a,x) E em).union (charged g.b i (a,x) E em)).weaken
  intro w h
  obtain ⟨u,v⟩ := h
  obtain ⟨z₁,e₁,e₂⟩ := u
  obtain ⟨z₂,e₃,e₄⟩ := v
  have p := g.proper e₁
  have t := g.proper e₃
  have ok : Gate (R.p i.1) (R'.p i.1) (R.p a) (R'.p a) := ⟨p.1,p.2,t.2,prop⟩
  have cross : Across (R.q w.2) (R.r z₂) (R.c x w.2 z₂) (R'.c x w.2 z₂) := by
    have u := R.tri _ _ _ e₄
    have v := g.allB e₄
    exact ⟨⟨u.2.2.2.2.1,u.2.1,u.2.2.1⟩,⟨v.2.2.2.2.1,v.2.1,v.2.2.1⟩,g.ne _ _ _ e₄⟩
  have result := charge (R.q w.1) (R.q w.2) (R.r z₂) (R.c x w.2 z₂) (R'.c x w.2 z₂)
    (R.r z) ⟨ok,(g.turn contact).1.1,⟨R.r z₁,g.turn e₁,g.turn e₂⟩,g.turn e₃,
      cross,(R.tri _ _ _ e₄).1,(R'.tri _ _ _ e₄).1⟩
  rcases result with t|t|t|t|t
  · exact False.elim (no (.inl t))
  · exact False.elim (no (.inr (.inl t)))
  · exact .inl ⟨⟨z₁,e₁,e₂⟩,z₂,e₄,t⟩
  · exact .inr ⟨⟨z₁,e₁,e₂⟩,z₂,e₄,t⟩
  · exact False.elim (no (.inr (.inr t)))

theorem narrow (g : Pairing S n R R') (inf : Unbounded F) (p : Certificate F k m e)
    (i : X × X) (a : X)
    (prop : Away (R.p i.1) (R'.p i.1) (R.p a) ∧ Away (R.p i.1) (R'.p i.1) (R'.p a)) :
    Occ.Narrow H R.r (2*k+e) (fun x => bad H m i (a,x)) := by
  intro y
  obtain ⟨L,D,l,d,u⟩ := p (R.p i.1) (R'.p i.1) (R.p i.2) (R'.p i.2) (R.p a) (R'.p a) (R.q y)
  have exc := (AtMost.pull (fun x => (R.p x).1) (g.a.sep.p true)
    (P:=fun x => L (R.p x).1) (fun _ t => t) l).union
    (AtMost.pull (fun x => (R'.p x).1) (g.b.sep.p true)
      (P:=fun x => L (R'.p x).1) (fun _ t => t) l)
  let v := fun (x : X) (t : Pt F) => ∃ z, H x y z ∧ R.r z=t
  have one : ∀ x, AtMost (v x) 1 := by
    intro x
    apply AtMost.byCode (fun _ => 0)
    rintro _ _ ⟨z,h,rfl⟩ ⟨z',h',rfl⟩ _
    exact congrArg R.r (g.a.lat.z h h')
  have f := finiteCurve inf (exc.proj (Q:=v) (fun x _ => one x))
  rw [Nat.mul_one,←Nat.two_mul] at f
  obtain ⟨r,s,t,rw⟩ := bindCurves inf f d
  refine ⟨r,s,t,?_⟩
  rintro _ ⟨x,z,j,h,rfl⟩
  obtain ⟨E,em,pr⟩ := u (R.p x) (R'.p x)
  apply rw
  rcases g.speaks prop j h em pr with v|v|v
  · exact .inl ⟨x,.inl v,z,h,rfl⟩
  · exact .inl ⟨x,.inr v,z,h,rfl⟩
  · exact .inr v

theorem badSize [IsCharP F 0] (g : Pairing S n R R') (inf : Unbounded F)
    (p : Certificate F k m e) (hp : 0<h)
    (sh : ∀ P, Occ.Narrow H R.r (2*k+e) P → AtMost P h) :
    AtMost (incidences (bad H m)) (7*h*n^3) := by
  have xn := cap g.a.xs (fun _ => True)
  have nn := capRows xn (fun _ : X × X => True) (fun _ => xn)
  have size (i : X × X) : AtMost (bad H m i) (6*n+n*h) := by
    let T := fun x => Away (R.p i.1) (R'.p i.1) (R.p x) ∧ Away (R.p i.1) (R'.p i.1) (R'.p x)
    have r : AtMost (fun x => ¬ T x) 6 :=
      awayPairSize (f:=R.p) (g:=R'.p) (fun {_ _} eq => g.a.sep.p false eq) (fun {_ _} eq => g.b.sep.p false eq) _ _
    have s := rows (Q:=fun _ _ => True) r (fun _ _ => xn)
    have t := rows (Q:=fun x y => bad H m i (x,y)) (cap g.a.xs T)
      (fun x l => sh _ (g.narrow inf p i x l))
    apply (s.union t).weaken
    intro j b
    by_cases v : T j.1
    · exact .inr ⟨v,b⟩
    · exact .inl ⟨v,trivial⟩
  apply (capRows nn (incidences (bad H m)) size).increase
  calc
    _ ≤ n*n*(7*(h*n)) := Nat.mul_le_mul_left _ (by
      have u := Nat.le_mul_of_pos_left n hp
      rw [Nat.mul_comm n h]
      omega)
    _ = _ := by rw [Nat.pow_succ n 2,Nat.pow_two]; ac_rfl

end Pairing
end UnitCircleNetwork.B3
