import TwoCopyTests
open SimpleGraph SimpleGraph.Walk
namespace TerminalCycles.RootedBlock
universe u
variable {V W : Type u}

/-- The length spectrum in H after removing both outside terminals. -/
def internalLengths (H : SimpleGraph V) (s t x y : V) : Set ℕ :=
  {n | ∃ p : H.Walk x y, p.IsPath ∧ s ∉ p.support ∧ t ∉ p.support ∧ p.length=n}

private theorem peel {H : SimpleGraph V} {s t x y a b : V} (first : H.Adj s a)
    (q : H.Walk a b) (last : H.Adj b t)
    (fs : ∀ v, H.Adj s v → v=t ∨ v=x) (ft : ∀ v, H.Adj t v → v=s ∨ v=y)
    (simple : (cons first (q.concat last)).IsPath) :
    q.length ∈ internalLengths H s t x y := by
  obtain ⟨mid,fresh⟩ := (cons_isPath_iff _ _).mp simple
  obtain ⟨inner,noT⟩ := (concat_isPath_iff last).mp mid
  have noS : s ∉ q.support := fun h => fresh (support_subset_support_concat q last h)
  have ex := (fs a first).resolve_left (fun eq => noT (eq ▸ q.start_mem_support))
  have ey := (ft b last.symm).resolve_left (fun eq => noS (eq ▸ q.end_mem_support))
  subst x; subst y
  exact ⟨q,inner,noS,noT,rfl⟩

theorem strip_length {H : SimpleGraph V} {s t x y : V} (ne : s ≠ t)
    (fs : ∀ v, H.Adj s v → v=t ∨ v=x) (ft : ∀ v, H.Adj t v → v=s ∨ v=y)
    (p : H.Walk s t) (hp : p.IsPath) :
    p.length=1 ∨ ∃ l ∈ internalLengths H s t x y, l+2=p.length := by
  cases p with
  | nil => exact (ne rfl).elim
  | cons first tail =>
    by_cases h : tail.Nil
    · cases h; exact Or.inl rfl
    · have last := adj_penultimate h
      have simple : (cons first (tail.dropLast.concat last)).IsPath := by simpa only [concat_dropLast] using hp
      refine Or.inr ⟨_,peel first _ last fs ft simple,?_⟩
      have e := congrArg SimpleGraph.Walk.length (concat_dropLast (p:=tail) last)
      simp only [length_concat] at e
      simp only [length_cons]; omega

/-- A third guaranteed offset in the trimmed side, and a two-path sum at offset five. -/
theorem trimmed_two_and_five [Finite V] [Finite W] (H : SimpleGraph V) (G : SimpleGraph W)
    {s t x y : V} (edge : H.Adj s t)
    (fs : ∀ v, H.Adj s v → v=t ∨ v=x) (ft : ∀ v, H.Adj t v → v=s ∨ v=y)
    (ds : 2 ≤ valence H s) (dt : 2 ≤ valence H t)
    (disj : ∀ v, H.Adj v s → H.Adj v t → False)
    (ordinary : ∀ v, v ≠ s → v ≠ t → 3 ≤ valence H v) (small : 2*Nat.card V < Nat.card W)
    (absent : ¬ hasPowerCycle H) (minimal : smaller_graphs_have_cycle G)
    (avoid : ∀ n ∈ lengths H s t, ∀ k ≥ 2, n+2 ≠ 2^k) :
    (∃ l ∈ internalLengths H s t x y, ∃ i ≥ 2, l+2=2^i) ∧
    (∃ a ∈ internalLengths H s t x y, ∃ b ∈ internalLengths H s t x y, ∃ k ≥ 2, a+b+5=2^k) := by
  have dy := adjacent_dyadic H G edge ds dt disj ordinary (by omega) absent minimal
  constructor
  · obtain ⟨i,hi,p,hp,len⟩ := dy
    rcases strip_length edge.ne fs ft p hp with one|⟨l,hl,e⟩
    · have ge := Nat.pow_le_pow_right (by decide : 0 < 2) hi
      norm_num at ge; omega
    · exact ⟨l,hl,i,hi,e.trans len⟩
  · obtain ⟨a,ha,b,hb,k,hk,len⟩ := positive_offsets H G edge.ne ds dt ordinary small absent minimal 1 (by simp)
    have a1 : a ≠ 1 := by rintro rfl; exact avoid b hb k hk (by omega)
    have b1 : b ≠ 1 := by rintro rfl; exact avoid a ha k hk (by omega)
    obtain ⟨p,hp,rfl⟩ := ha
    obtain ⟨q,hq,rfl⟩ := hb
    obtain ⟨i,hi,li⟩ := (strip_length edge.ne fs ft p hp).resolve_left a1
    obtain ⟨j,hj,lj⟩ := (strip_length edge.ne fs ft q hq).resolve_left b1
    exact ⟨i,hi,j,hj,k,hk,by omega⟩

#print axioms strip_length
#print axioms trimmed_two_and_five
end TerminalCycles.RootedBlock
