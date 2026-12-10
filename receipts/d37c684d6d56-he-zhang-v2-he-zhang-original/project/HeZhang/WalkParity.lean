import HeZhang.MapOrbit

namespace HeZhang.FacialMap
variable {n : Nat} (G : Map n)

/-- Parity starts even at the chosen vertex and toggles with every edge. -/
inductive WalkParity (root : Fin n) : Fin n → Bool → Prop
| nil : WalkParity root root false
| step : WalkParity root x b → y ∈ G.neighbors x → WalkParity root y (!b)

variable {G}
private theorem no_opposite {root x : Fin n} {b : Bool} (p : WalkParity G root x b)
    (noOdd : ¬ WalkParity G root root true) : ¬ WalkParity G root x (!b) := by
  induction p with
  | nil => exact noOdd
  | @step x b y p adj ih =>
    intro q
    apply ih
    simpa using WalkParity.step q (G.symmetric _ _ adj)

private theorem has_parity (root x : Fin n) : ∃ b, WalkParity G root x b := by
  have path := G.connected [] (by simp) root x (by simp) (by simp)
  induction path with
  | start => exact ⟨_,.nil⟩
  | step _ he _ ih =>
    obtain ⟨b,p⟩ := ih
    exact ⟨_,p.step he⟩

/-- A single basepoint suffices. Adjacency follows from parity consistency
on appending a single real edge. -/
theorem bipartition_iff_no_odd_return (root : Fin n) :
    Nonempty (Bipartition G) ↔ ¬ WalkParity G root root true := by
  constructor
  · rintro ⟨P⟩ odd
    have law {x b} (p : WalkParity G root x b) :
        P.part x = (if b then !(P.part root) else P.part root) := by
      induction p with
      | nil => rfl
      | @step x b y p h ih => rw [P.cross _ _ h, ih]; cases b <;> simp
    have h := law odd
    cases e : P.part root <;> simp [e] at h
  · intro noOdd
    classical
    let part (x : Fin n) := Classical.choose (has_parity (G := G) root x)
    have paths (x : Fin n) : WalkParity G root x (part x) :=
      Classical.choose_spec (has_parity root x)
    refine ⟨⟨part, ?_⟩⟩
    intro x y adj
    have h := no_opposite ((paths x).step adj) noOdd
    have q := paths y
    cases hx : part x <;> cases hy : part y <;> simp_all

end HeZhang.FacialMap
#print axioms HeZhang.FacialMap.bipartition_iff_no_odd_return
