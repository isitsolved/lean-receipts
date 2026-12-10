import HeZhang.FiniteOrbit

namespace HeZhang.Forcing

variable {L : Type u} {R : Type v} {adj selected : L → R → Prop}

/-- Edge-respecting bijection between the two parts of a bipartite graph. -/
structure Matching (adj : L → R → Prop) where
  mate : L → R
  back : R → L
  leftInv : ∀ x, back (mate x) = x
  rightInv : ∀ y, mate (back y) = y
  edge : ∀ x, adj x (mate x)

def CompletelyForcing (adj selected : L → R → Prop) : Prop :=
  ∀ M N : Matching adj, (∀ x, selected x (M.mate x) → N.mate x = M.mate x) →
    ∀ x, N.mate x = M.mate x

structure Permutation (L : Type u) where
  step : L → L
  prev : L → L
  backward : ∀ x, prev (step x) = x
  forward : ∀ x, step (prev x) = x

def Permutation.onOrbit (p : Permutation L) (x z : L) : Prop :=
  ∃ n, advance p.step x n = z

/-- The directed orbit gives left vertices in cyclic order. At a left
vertex z the two alternating edges go to M(z) and M(step z). Only the
orbit of base is used. A nontrivial periodic orbit of a bijection visits
distinct vertices until its first return. -/
structure MissedOrbit (M : Matching adj) (selected : L → R → Prop) where
  perm : Permutation L
  base : L
  moves : perm.step base ≠ base
  returns : ∃ n, 0 < n ∧ advance perm.step base n = base
  alternate : ∀ z, perm.onOrbit base z → adj z (M.mate (perm.step z))
  misses : ∀ z, perm.onOrbit base z → ¬ selected z (M.mate z)

private theorem orbit_next (p : Permutation L) (x z : L) (hz : p.onOrbit x z) :
    p.onOrbit x (p.step z) := by
  obtain ⟨n,rfl⟩ := hz
  exact ⟨n+1,rfl⟩

private theorem orbit_prev (p : Permutation L) (x z : L)
    (ret : ∃ n, 0 < n ∧ advance p.step x n = x) (hz : p.onOrbit x z) :
    p.onOrbit x (p.prev z) := by
  obtain ⟨n,rfl⟩ := hz
  cases n with
  | zero =>
    obtain ⟨k,hk,hr⟩ := ret
    cases k with
    | zero => omega
    | succ k =>
      exact ⟨k, (p.backward _).symm.trans (congrArg p.prev hr)⟩
  | succ n => exact ⟨n, (p.backward _).symm⟩

/-- Flip exactly one orbit and retain the original matching everywhere else. -/
theorem missedOrbit_not_forcing (M : Matching adj) (C : MissedOrbit M selected) :
    ¬ CompletelyForcing adj selected := by
  classical
  let p := C.perm
  let S := p.onOrbit C.base
  let f (z) := if S z then p.step z else z
  let g (z) := if S z then p.prev z else z
  have gf (z) : g (f z) = z := by
    by_cases hz : S z
    · simp [f, g, hz, show S (p.step z) from orbit_next _ _ _ hz, p.backward]
    · simp [f, g, hz]
  have fg (z) : f (g z) = z := by
    by_cases hz : S z
    · simp [g, f, hz, show S (p.prev z) from orbit_prev _ _ _ C.returns hz, p.forward]
    · simp [g, f, hz]
  let N : Matching adj := {
    mate := fun z => M.mate (f z)
    back := fun y => g (M.back y)
    leftInv := fun z => by rw [M.leftInv, gf]
    rightInv := fun y => by rw [fg, M.rightInv]
    edge := fun z => by
      by_cases hz : S z
      · simpa [f, hz, p] using C.alternate z hz
      · simpa [f, hz] using M.edge z }
  intro cf
  have agrees := cf M N (fun z hs => by
    have hz : ¬ S z := fun h => C.misses z h hs
    show M.mate (f z) = M.mate z
    simp [f, hz]) C.base
  have hbase : S C.base := ⟨0,rfl⟩
  change M.mate (f C.base) = M.mate C.base at agrees
  have h := congrArg M.back agrees
  simp only [M.leftInv] at h
  exact C.moves (by simpa [f,hbase,p] using h)

/-- Following a competing matching edge and then the original matching
backwards yields a permutation of the left vertices. -/
def difference (M N : Matching adj) : Permutation L where
  step x := M.back (N.mate x)
  prev x := N.back (M.mate x)
  backward x := by simp [M.rightInv, N.leftInv]
  forward x := by simp [N.rightInv, M.leftInv]

theorem missedOrbit_of_disagreement (vertices : List L) (covers : ∀ x, x ∈ vertices)
    (M N : Matching (L := L) (R := R) adj) (selected : L → R → Prop)
    (agrees : ∀ x, selected x (M.mate x) → N.mate x = M.mate x)
    (base : L) (diff : N.mate base ≠ M.mate base) :
    Nonempty (MissedOrbit M selected) := by
  let p := difference M N
  have inj {x y} (h : p.step x = p.step y) : x = y :=
    (p.backward x).symm.trans ((congrArg p.prev h).trans (p.backward y))
  have moved : p.step base ≠ base := by
    intro h
    exact diff ((M.rightInv _).symm.trans (congrArg M.mate h))
  refine ⟨{ perm := p, base := base, moves := moved,
            returns := finite_return vertices covers p.step inj base,
            alternate := ?_, misses := ?_ }⟩
  · intro z _
    simpa [p,difference,M.rightInv] using N.edge z
  · intro z hz hs
    have fixed : p.step z = z := by simp [p,difference,agrees z hs,M.leftInv]
    obtain ⟨n,rfl⟩ := hz
    apply moved
    clear hs
    induction n with
    | zero => exact fixed
    | succ n ih =>
      have h := inj fixed
      exact ih h

/-- Finite bipartite matching criterion, quantified over either choice of
matched half via the universal matching M. -/
theorem completelyForcing_iff_no_missedOrbit (vertices : List L) (covers : ∀ x, x ∈ vertices)
    (adj selected : L → R → Prop) :
    CompletelyForcing adj selected ↔ ∀ M : Matching adj, ¬ Nonempty (MissedOrbit M selected) := by
  constructor
  · intro h M ⟨C⟩
    exact missedOrbit_not_forcing M C h
  · intro h M N agrees x
    apply Classical.byContradiction
    intro he
    exact h M (missedOrbit_of_disagreement vertices covers M N selected agrees x he)

end HeZhang.Forcing

#print axioms HeZhang.Forcing.completelyForcing_iff_no_missedOrbit
