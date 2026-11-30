import TrianglePrefix

namespace HuberTriangle

/-- A choice allowed by the published perimeter-then-area rule. -/
def SourceStep (u v : Triple) : Prop :=
  Primitive v ∧ Extends u v ∧ ∀ t, Primitive t → Extends u t → ¬ Better t v

/-- Source index 1 is represented by 0. -/
def SourceSequence (s : ℕ → Triple) : Prop :=
  s 0 = ⟨3,4,5⟩ ∧ ∀ i, SourceStep (s i) (s (i+1))

private theorem has_competitor (u : Triple) : ∃ t, Primitive t ∧ Extends u t := by
  let k := perimeter u + 1
  let a := 4*k+4
  let b := 4*k*k+8*k+3
  let c := 4*k*k+8*k+5
  have hx : u.x < k := by dsimp [k,perimeter]; omega
  have hy : u.y < k := by dsimp [k,perimeter]; omega
  have hz : u.z < k := by dsimp [k,perimeter]; omega
  have hk : 0 < k := by omega
  have hab : a*(k+1)=b+1 := by dsimp [a,b]; ring
  have hc : a.Coprime b := by
    have hx' : a.gcd b ∣ a*(k+1) := dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) _
    have hy' := Nat.gcd_dvd_right a b
    rw [hab] at hx'
    have h1 := Nat.dvd_sub hx' hy'
    simpa [Nat.Coprime] using Nat.dvd_one.mp (show a.gcd b ∣ 1 by simpa using h1)
  refine ⟨⟨a,b,c⟩, ⟨?_,?_,?_,?_, hc⟩, ?_, ?_, ?_⟩
  · change 0 < a; dsimp [a]; omega
  · change a < b; dsimp [a,b]; nlinarith
  · change b < c; dsimp [b,c]; omega
  · change a*a+b*b=c*c; dsimp [a,b,c]; ring
  · change u.x < a; dsimp [a]; omega
  · change u.y < b; dsimp [b]; nlinarith
  · change u.z < c; dsimp [c]; nlinarith

private theorem has_source_step (u : Triple) : ∃ v, SourceStep u v := by
  classical
  let P := fun p => ∃ t, Primitive t ∧ Extends u t ∧ perimeter t = p
  obtain ⟨t0,h0,e0⟩ := has_competitor u
  have eP : ∃ p, P p := ⟨_,t0,h0,e0,rfl⟩
  let p := Nat.find eP
  obtain ⟨t1,h1,e1,hp⟩ := Nat.find_spec eP
  let A := fun a => ∃ t, Primitive t ∧ Extends u t ∧ perimeter t = p ∧ area2 t = a
  have eA : ∃ a, A a := ⟨_,t1,h1,e1,hp,rfl⟩
  obtain ⟨v,hv,ev,pv,av⟩ := Nat.find_spec eA
  refine ⟨v,hv,ev,fun t ht et bt => ?_⟩
  have hp' : p ≤ perimeter t := Nat.find_min' eP ⟨t,ht,et,rfl⟩
  rcases bt with lt | ⟨eq,lt⟩
  · omega
  · have ha' : Nat.find eA ≤ area2 t := Nat.find_min' eA ⟨t,ht,et,eq.trans pv,rfl⟩
    omega

noncomputable def sourceRow : ℕ → Triple
  | Nat.zero => ⟨3,4,5⟩
  | Nat.succ i => Classical.choose (has_source_step (sourceRow i))

theorem sourceRow_valid : SourceSequence sourceRow :=
  ⟨rfl,fun i => Classical.choose_spec (has_source_step (sourceRow i))⟩

end HuberTriangle
