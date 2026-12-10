import HeZhang.FacialMap

namespace HeZhang.FacialMap
variable {n : Nat} {G : Map n}

/-- Flip on a vertex set along a second pairing; vertices outside keep
their old partners. This works for either alternating half of a cycle. -/
theorem forcing_hits_flip (M : Perfect G) (s : List (Fin n × Fin n))
    (hs : forcing G s) (inside : Fin n → Prop)
    (closedM : ∀ x, inside x → inside (M.mate x))
    (alt : Fin n → Fin n) (closedAlt : ∀ x, inside x → inside (alt x))
    (invAlt : ∀ x, inside x → alt (alt x) = x)
    (adjAlt : ∀ x, inside x → alt x ∈ G.neighbors x)
    (base : Fin n) (hb : inside base) (hmoves : alt base ≠ M.mate base) :
    ∃ x, inside x ∧ alt x ≠ M.mate x ∧ edge x (M.mate x) ∈ s := by
  classical
  let N : Perfect G := {
    mate := fun x => if inside x then alt x else M.mate x
    adjacent := fun x => by split <;> rename_i h; exact adjAlt x h; exact M.adjacent x
    invol := fun x => by
      by_cases hx : inside x
      · simp [hx, closedAlt x hx, invAlt x hx]
      · have hout : ¬ inside (M.mate x) := fun h => hx (M.invol x ▸ closedM _ h)
        simp [hx, hout, M.invol] }
  apply Classical.byContradiction
  intro nohit
  have agree (x) (hsel : edge x (M.mate x) ∈ s) : N.mate x = M.mate x := by
    by_cases hx : inside x
    · apply Classical.byContradiction
      intro hne
      exact nohit ⟨x,hx,by simpa [N,hx] using hne,hsel⟩
    · simp [N,hx]
  exact hmoves (by simpa [N,hb] using hs M N agree base)

end HeZhang.FacialMap
#print axioms HeZhang.FacialMap.forcing_hits_flip
