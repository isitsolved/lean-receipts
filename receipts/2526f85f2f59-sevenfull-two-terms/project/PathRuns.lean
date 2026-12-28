import PathMinimum

/-! Coordinate extrema can be taken at run boundaries. -/
namespace ASMPath

def RunEnd (N : Nat) (w : Nat → Bool) (i : Nat) :=
  i ≤ N ∧ (i=0 ∨ i=N ∨ w (i-1) ≠ w i)

theorem run_end_criterion (N : Nat) (w : Nat → Bool) (c : Nat → Color) (x : V)
    (hr : Rigid N w c) :
    Dom (base N w c) x ↔ ∀ i, RunEnd N w i → Valid (mass x) (walk w c x i) := by
  constructor
  · exact fun h i hi => (valid_iff N (mass x) w c x).mpr ⟨rfl,h⟩ i hi.1
  intro h
  refine ((valid_iff N (mass x) w c x).mp ?_).2
  intro i hi
  by_cases he : i=N
  · exact h i ⟨hi,Or.inr (Or.inl he)⟩
  obtain ⟨l,hl,hbl,hwl,hfl⟩ := left_extension w i (w i) rfl
  obtain ⟨r,hir,hrN,hbr,_,hfr⟩ := right_extension w (i+1) N (w i) (by omega) rfl
  have h₁ : RunEnd N w l := by
    refine ⟨by omega,?_⟩
    rw [hwl]
    exact hbl.imp_right Or.inr
  have h₂ : RunEnd N w r := by
    refine ⟨hrN,?_⟩
    rcases hbr with e|e
    · exact Or.inr (Or.inl e)
    · right; right
      have he' : w (r-1) = w i := by
        by_cases hr' : r=i+1
        · rw [hr',Nat.add_sub_cancel]
        · exact hfr _ (by omega) (by omega)
      rw [he']
      exact Ne.symm e
  have hf : Flat w i r (w i) := by
    intro k hk hk'
    by_cases e : k=i
    · rw [e]
    · exact hfr k (by omega) hk'
  have hb : Between (w i) (walk w c x l) (walk w c x r) (walk w c x i) := by
    constructor
    · rw [(one_run (walk_steps N w c x) hr hl hi hfl).1]
      exact move_goes _ _ _ _ (by omega)
    · rw [(one_run (walk_steps N w c x) hr (by omega) hrN hf).1]
      exact move_goes _ _ _ _ (by omega)
  exact move_valid_between (h _ h₁) (h _ h₂) hb (walk_mass _ _ _ _)

theorem run_extrema (N : Nat) (w : Nat → Bool) (c : Nat → Color) (x : V)
    (hr : Rigid N w c) :
    Dom (base N w c) x ↔ ∀ i, RunEnd N w i →
        -(track w c i).a ≤ x.a ∧ -(track w c i).b ≤ x.b ∧
        -(track w c i).c ≤ x.c ∧ -(track w c i).d ≤ x.d := by
  rw [run_end_criterion N w c x hr]
  simp only [Valid,walk_mass,true_and]
  simp only [walk,add]
  constructor <;> intro h i hi <;> specialize h i hi <;> omega

theorem empty_minimum (w : Nat → Bool) : minimumOrder 0 w = 2 := by
  have h := minimum_range 0 w
  omega

#print axioms run_extrema
#print axioms empty_minimum
end ASMPath

