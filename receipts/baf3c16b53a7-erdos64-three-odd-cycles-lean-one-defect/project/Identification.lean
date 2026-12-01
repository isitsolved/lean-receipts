import CycleSurgery

open scoped Sym2
open SimpleGraph SimpleGraph.Walk

namespace TerminalCycles

variable {V : Type*} {G : SimpleGraph V} {s t x y : V}

/-- Close an internal simple route at a vertex outside it. Distinct ends
ensure that the two closing edges are different. -/
theorem close_internal (p : G.Walk x y) (simple : p.IsPath) (ends : x ≠ y)
    (fresh : s ∉ p.support) (first : G.Adj s x) (last : G.Adj y s) :
    (cons first (p.concat last)).IsCycle := by
  apply (cons_isCycle_iff _ _).mpr
  refine ⟨simple.concat fresh last,?_⟩
  rw [edges_concat, List.concat_eq_append, List.mem_append]
  rintro (in_p | at_end)
  · exact fresh (p.fst_mem_support_of_mem_edges in_p)
  · simp only [List.mem_singleton] at at_end
    rcases Sym2.eq_iff.mp at_end with ⟨h,_⟩ | ⟨_,h⟩
    · exact fresh (h ▸ p.end_mem_support)
    · exact ends h

/-- Open the same internal route at two different outside vertices. -/
theorem open_internal (p : G.Walk x y) (simple : p.IsPath) (different : s ≠ t)
    (hs : s ∉ p.support) (ht : t ∉ p.support) (first : G.Adj s x) (last : G.Adj y t) :
    (cons first (p.concat last)).IsPath := by
  apply (cons_isPath_iff _ _).mpr
  refine ⟨simple.concat ht last,?_⟩
  simpa [support_concat, different] using hs

theorem resolve_incident_edges (p : G.Walk x y) (simple : p.IsPath)
    (ends : x ≠ y) (different : s ≠ t) (hs : s ∉ p.support) (ht : t ∉ p.support)
    (first : G.Adj s x ∨ G.Adj t x) (last : G.Adj y s ∨ G.Adj y t)
    {k : ℕ} (hk : k ≥ 2) (len : p.length+2 = 2^k) (absent : ¬ hasPowerCycle G) :
    ∃ q : G.Walk s t, q.IsPath ∧ q.length = 2^k := by
  rcases first with a | b <;> rcases last with c | d
  · exact (absent ⟨k,s,_,hk,close_internal p simple ends hs a c, by simpa using len⟩).elim
  · exact ⟨_,open_internal p simple different hs ht a d,by simpa using len⟩
  · have h := open_internal p simple different.symm ht hs b c
    exact ⟨_,h.reverse,by simpa using len⟩
  · exact (absent ⟨k,t,_,hk,close_internal p simple ends ht b d,by simpa using len⟩).elim


/-- Ordinary vertices kept intact when identifying s and t. -/
abbrev Interior (s t : V) := {v : V // v ≠ s ∧ v ≠ t}

private def mergedAdj (G : SimpleGraph V) (s t : V) :
    Option (Interior s t) → Option (Interior s t) → Prop
  | none, none => False
  | none, some y => G.Adj s y.val ∨ G.Adj t y.val
  | some x, none => G.Adj x.val s ∨ G.Adj x.val t
  | some x, some y => G.Adj x.val y.val

/-- Identify the two terminals, discarding loops or duplicated edges. -/
def identify (G : SimpleGraph V) (s t : V) : SimpleGraph (Option (Interior s t)) where
  Adj := mergedAdj G s t
  symm := by
    rintro ( _ | a ) ( _ | b ) h
    · exact h
    · exact h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)
    · exact h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)
    · exact G.symm h
  loopless := by
    rintro ( _ | a )
    · exact id
    · exact G.loopless a.val

private abbrev ordinary (s t : V) : Set (Option (Interior s t)) := {z | z ≠ none}

private def original : ordinary s t → V
  | ⟨none,h⟩ => (h rfl).elim
  | ⟨some v,_⟩ => v.val

private theorem original_injective : Function.Injective (original (s:=s) (t:=t)) := by
  rintro ⟨x,hx⟩ ⟨y,hy⟩ h
  cases x with
  | none => exact (hx rfl).elim
  | some a =>
    cases y with
    | none => exact (hy rfl).elim
    | some b => exact Subtype.ext (congrArg some (Subtype.ext h : a = b))

private theorem original_fresh (z : ordinary s t) : original z ≠ s ∧ original z ≠ t := by
  rcases z with ⟨_ | a, h⟩
  · exact (h rfl).elim
  · exact a.property

private def inclusion (G : SimpleGraph V) (s t : V) :
    ((identify G s t).induce (ordinary s t)) →g G where
  toFun := original
  map_rel' := by
    rintro ⟨_ | x,hx⟩ ⟨_ | y,hy⟩ e
    · exact (hx rfl).elim
    · exact (hx rfl).elim
    · exact (hy rfl).elim
    · exact e

private theorem inside_support {u v} (p : (identify G s t).Walk u v)
    (avoids : none ∉ p.support) : ∀ z ∈ p.support, z ∈ ordinary s t := by
  rintro z hz rfl
  exact avoids hz

private theorem induced_length {A : Type*} {K : SimpleGraph A} {u v : A}
    (p : K.Walk u v) (S : Set A) (hyp : ∀ z ∈ p.support, z ∈ S) :
    (p.induce S hyp).length = p.length := by
  have h := congrArg SimpleGraph.Walk.length (map_induce p hyp)
  simpa only [length_map] using h

/-- Cycles avoiding the new vertex lift without changing length. -/
theorem lift_off_hub {u} (c : (identify G s t).Walk u u) (simple : c.IsCycle)
    (avoids : none ∉ c.support) {k : ℕ} (hk : k ≥ 2) (size : c.length=2^k) :
    hasPowerCycle G := by
  let hyp := inside_support c avoids
  let z := c.induce (ordinary s t) hyp
  have good : z.IsCycle :=
    (map_isCycle_iff_of_injective (f:=(Embedding.induce (G:=identify G s t) (ordinary s t)).toHom)
      (Embedding.induce (G:=identify G s t) (ordinary s t)).injective).mp (by dsimp only [z]; rw [map_induce c hyp]; exact simple)
  refine ⟨k,_,z.map (inclusion G s t),hk,good.map (f:=inclusion G s t) original_injective,?_⟩
  exact (length_map _ _).trans ((induced_length c _ hyp).trans size)


private theorem lift_internal {a b : Interior s t}
    (p : (identify G s t).Walk (some a) (some b)) (simple : p.IsPath)
    (avoids : none ∉ p.support) :
    ∃ q : G.Walk a.val b.val, q.IsPath ∧ q.length = p.length ∧
      s ∉ q.support ∧ t ∉ q.support := by
  let hyp := inside_support p avoids
  let z := p.induce (ordinary s t) hyp
  have good : z.IsPath := IsPath.of_map (f:=(Embedding.induce (G:=identify G s t) (ordinary s t)).toHom)
    (by dsimp only [z]; rw [map_induce p hyp]; exact simple)
  let q := z.map (inclusion G s t)
  have fresh : ∀ u ∈ q.support, u ≠ s ∧ u ≠ t := by
    intro u hu
    rw [show q.support = z.support.map (inclusion G s t) from support_map _ _, List.mem_map] at hu
    obtain ⟨i,_,rfl⟩ := hu
    exact original_fresh i
  exact ⟨q,map_isPath_of_injective (f:=inclusion G s t) original_injective good,
    (length_map _ _).trans (induced_length p _ hyp),
    fun hs => (fresh s hs).1 rfl, fun ht => (fresh t ht).2 rfl⟩

private theorem lift_root_decomposition {u v : Option (Interior s t)}
    (first : (identify G s t).Adj none u) (p : (identify G s t).Walk u v)
    (last : (identify G s t).Adj v none)
    (cycle : (cons first (p.concat last)).IsCycle)
    (different : s ≠ t) (absent : ¬ hasPowerCycle G)
    {k : ℕ} (hk : k ≥ 2) (size : (cons first (p.concat last)).length=2^k) :
    ∃ q : G.Walk s t, q.IsPath ∧ q.length = 2^k := by
  cases u with
  | none => exact (False.elim first)
  | some a =>
    cases v with
    | none => exact (False.elim last)
    | some b =>
      have path := ((cons_isCycle_iff _ _).mp cycle).1
      obtain ⟨simple,avoids⟩ := (concat_isPath_iff last).mp path
      have n : p.length+2 = 2^k := by simpa [Nat.add_assoc] using size
      have ends : a.val ≠ b.val := by
        intro e
        have ab : a=b := Subtype.ext e
        subst b
        have zero := (isPath_iff_eq_nil p).mp simple
        have lower := Nat.pow_le_pow_right (by decide : 0 < 2) hk
        simp [zero] at n
        omega
      obtain ⟨q,g,l,hs,ht⟩ := lift_internal p simple avoids
      exact resolve_incident_edges q g ends different hs ht first last hk (l ▸ n) absent

private theorem lift_rooted (c : (identify G s t).Walk none none)
    (cycle : c.IsCycle) (different : s ≠ t) (absent : ¬ hasPowerCycle G)
    {k : ℕ} (hk : k ≥ 2) (size : c.length=2^k) :
    ∃ q : G.Walk s t, q.IsPath ∧ q.length = 2^k := by
  cases c with
  | nil => exact (cycle.ne_nil rfl).elim
  | cons first tail =>
    have last := adj_penultimate (not_nil_of_isCycle_cons cycle)
    apply lift_root_decomposition first tail.dropLast last _ different absent hk _
    · simpa only [concat_dropLast] using cycle
    · simpa only [concat_dropLast] using size

/-- Identifying two vertices creates a dyadic cycle only if there was already
a dyadic cycle, or a simple path of dyadic length between the original vertices. -/
theorem identification_forces_dyadic_path (G : SimpleGraph V) (s t : V)
    (different : s ≠ t) (absent : ¬ hasPowerCycle G)
    (created : hasPowerCycle (identify G s t)) :
    ∃ k ≥ 2, ∃ q : G.Walk s t, q.IsPath ∧ q.length = 2^k := by
  classical
  obtain ⟨k,u,c,hk,cycle,size⟩ := created
  by_cases hub : none ∈ c.support
  · have same := (c.rotate_edges hub).perm.length_eq
    have length_eq : (c.rotate hub).length = c.length := by simpa only [length_edges] using same
    exact ⟨k,hk,lift_rooted (c.rotate hub) (cycle.rotate hub) different absent hk (length_eq.trans size)⟩
  · exact (absent (lift_off_hub c cycle hub hk size)).elim

end TerminalCycles
