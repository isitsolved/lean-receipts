import HobbsSolution

/-! A separate check of the mathematical formulation.  The final statement uses
only mathlib definitions in its hypotheses and conclusion.  In particular, the
embedding below both preserves and reflects adjacency. -/

open SimpleGraph
namespace HobbsAudit
universe u
variable {V : Type u}

theorem claw_iff (G : SimpleGraph V) :
    Hobbs.ClawFree G ↔ ¬ Nonempty (completeBipartiteGraph (Fin 1) (Fin 3) ↪g G) := by
  constructor
  · rintro free ⟨f⟩
    have e (i : Fin 3) : G.Adj (f (.inl 0)) (f (.inr i)) :=
      f.map_rel_iff.mpr (.inl ⟨rfl, rfl⟩)
    have n (i j : Fin 3) : ¬ G.Adj (f (.inr i)) (f (.inr j)) := by
      intro a
      rcases f.map_rel_iff.mp a with h | h
      · cases h.1
      · cases h.2
    rcases free (e 0) (e 1) (e 2) (f.injective.ne (by decide))
        (f.injective.ne (by decide)) (f.injective.ne (by decide)) with a | a | a
    · exact n 0 1 a
    · exact n 0 2 a
    · exact n 1 2 a
  · intro noClaw v a b c va vb vc ab ac bc
    by_contra bad
    obtain ⟨nab, nac, nbc⟩ := (show ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c from by
      simpa only [not_or] using bad)
    have three : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    let g : (Fin 1 ⊕ Fin 3) → V :=
      Sum.elim (fun _ => v) (fun i => if i = 0 then a else if i = 1 then b else c)
    apply noClaw
    refine ⟨{ toFun := g, inj' := ?_, map_rel_iff' := ?_ }⟩
    · rintro (i | i) (j | j)
      · exact fun _ => congrArg Sum.inl (Subsingleton.elim _ _)
      · rcases three j with rfl | rfl | rfl <;> simp [g, va.ne, vb.ne, vc.ne]
      · rcases three i with rfl | rfl | rfl <;> simp [g, va.ne', vb.ne', vc.ne']
      · rcases three i with rfl | rfl | rfl <;> rcases three j with rfl | rfl | rfl <;>
          simp [g, ab, ac, bc, Ne.symm ab, Ne.symm ac, Ne.symm bc]
    · change ∀ {i j : Fin 1 ⊕ Fin 3}, G.Adj (g i) (g j) ↔
        (completeBipartiteGraph (Fin 1) (Fin 3)).Adj i j
      rintro (i | i) (j | j)
      · simp [g, completeBipartiteGraph]
      · rcases three j with rfl | rfl | rfl <;> simp [g, completeBipartiteGraph, va, vb, vc]
      · rcases three i with rfl | rfl | rfl <;>
          simp [g, completeBipartiteGraph, va.symm, vb.symm, vc.symm]
      · have nba : ¬ G.Adj b a := fun h => nab h.symm
        have nca : ¬ G.Adj c a := fun h => nac h.symm
        have ncb : ¬ G.Adj c b := fun h => nbc h.symm
        rcases three i with rfl | rfl | rfl <;> rcases three j with rfl | rfl | rfl <;>
          simp [g, completeBipartiteGraph, nab, nac, nbc, nba, nca, ncb]

theorem hobbs_minDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lower : 3 ≤ G.minDegree)
    (free : ¬ Nonempty (completeBipartiteGraph (Fin 1) (Fin 3) ↪g G)) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ (v : V) (W : G.Walk v v), W.IsCycle ∧ W.length = 2 ^ k := by
  obtain hempty | hnonempty := isEmpty_or_nonempty V
  · simp at lower
  apply Hobbs.claw_free_power_cycle G _ ((claw_iff G).mpr free)
  intro v
  rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  exact lower.trans (G.minDegree_le_degree v)

#check @hobbs_minDegree
#print axioms claw_iff
#print axioms hobbs_minDegree

end HobbsAudit
