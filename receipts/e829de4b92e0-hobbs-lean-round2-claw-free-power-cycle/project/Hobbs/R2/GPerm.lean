import Hobbs.R2.GRename
import Hobbs.R2.TExpand

/-! Recovering a genuine row permutation from equality of multisets
of unoriented rows. Repeated parallel rows are assigned separate indices. -/
namespace Hobbs.MiddleGraph.Reindex

variable {A B T U : Table} {k n i j l d e : Nat}
variable {f : Nat → Nat}

def atR (T : Table) (i : Nat) : Row := T[i]?.getD (0,0,0)

def norm (f : Nat → Nat) (P : Row) : Row :=
  (min (f P.1) (f P.2.1),max (f P.1) (f P.2.1),P.2.2)

theorem flip (a b w : Nat) : norm id (a,b,w) = norm id (b,a,w) := by
  simp [norm,Nat.min_comm,Nat.max_comm]

theorem norm_iff {P Q : Row} : norm f P = norm id Q ↔
    ((Q.1 = f P.1 ∧ Q.2.1 = f P.2.1) ∨ (Q.1 = f P.2.1 ∧ Q.2.1 = f P.1)) ∧ Q.2.2 = P.2.2 := by
  simp only [norm,id_eq,Prod.mk.injEq]
  omega

theorem num_iff : Numbered T n ↔ ∀ P ∈ T, P.1 < n ∧ P.2.1 < n := by
  constructor
  · intro h P hp
    obtain ⟨i,a,e⟩ := List.mem_iff_getElem.mp hp
    have k := h i a
    rwa [fromAt,toAt,List.getElem?_eq_getElem a,e] at k
  · intro h i a
    simp only [fromAt,toAt,List.getElem?_eq_getElem a,Option.getD_some]
    exact h _ (List.getElem_mem _)

theorem whole (T : Table) : (List.range T.length).map (atR T) = T := by
  apply List.ext_getElem
  · simp
  · intro i a b
    simp [atR,List.getElem?_eq_getElem b]

theorem perm_norm (r : Relabel T U n) (agree : ∀ a < n, f a = r.vert a) :
    (T.map (norm f)).Perm (U.map (norm id)) := by
  have p := r.eperm.map (fun j => norm id (atR U j))
  have eq : ((List.range T.length).map r.edge).map (fun j => norm id (atR U j)) =
      T.map (norm f) := by
    rw [List.map_map]
    have a : (List.range T.length).map ((fun j => norm id (atR U j)) ∘ r.edge) =
        (List.range T.length).map (norm f ∘ atR T) := by
      apply List.map_congr_left
      intro i h
      have hi := List.mem_range.mp h
      obtain ⟨x,y⟩ := r.numbered i hi
      apply Eq.symm
      apply norm_iff.mpr
      change ((fromAt U (r.edge i) = f (fromAt T i) ∧ toAt U (r.edge i) = f (toAt T i)) ∨
        (fromAt U (r.edge i) = f (toAt T i) ∧ toAt U (r.edge i) = f (fromAt T i))) ∧ _
      rw [agree _ x,agree _ y]
      exact ⟨r.ends hi,(r.same _ hi).2⟩
    rw [a,← List.map_map,whole]
  have other : (List.range U.length).map (fun j => norm id (atR U j)) = U.map (norm id) := by
    change List.map (norm id ∘ atR U) _ = _
    rw [← List.map_map,whole]
  rwa [eq,other] at p

theorem assign (g : Nat → Row) {I : List Nat} (p : T.Perm (I.map g)) :
    ∃ J : List Nat, J.Perm I ∧ J.map g = T := by
  induction T generalizing I with
  | nil =>
    have h := p.length_eq
    simp at h
    have z := List.length_eq_zero_iff.mp h.symm
    subst I
    exact ⟨[],List.Perm.refl _,rfl⟩
  | cons P T ih =>
    obtain ⟨i,hi,e⟩ := List.mem_map.mp (p.mem_iff.mp List.mem_cons_self)
    subst P
    have z := List.perm_cons_erase hi
    have q := p.trans (z.map g)
    rw [List.map_cons] at q
    obtain ⟨J,m,rfl⟩ := ih q.cons_inv
    exact ⟨i::J,(m.cons i).trans z.symm,rfl⟩

theorem index_map (J : List Nat) : (List.range J.length).map (fun i => J[i]?.getD 0) = J := by
  apply List.ext_getElem
  · simp
  · intro i h k
    simp [List.getElem?_eq_getElem k]

theorem pair_last (vperm : ((List.range n).map f).Perm (List.range n))
    (num : Numbered T n) (p : (T.map (norm f)).Perm (U.map (norm id)))
    {P Q : Row} (a : P.1 < n) (b : P.2.1 < n) (eq : norm f P = norm id Q) :
    ∃ s : Relabel (T ++ [P]) (U ++ [Q]) n,
      s.edge ((T ++ [P]).length-1) = (U ++ [Q]).length-1 := by
  let g := fun i => norm id (atR U i)
  have u : (List.range U.length).map g = U.map (norm id) := by
    change List.map (norm id ∘ atR U) _ = _
    rw [← List.map_map,whole]
  obtain ⟨J,jperm,jeq⟩ := assign g (I := List.range U.length) (show (T.map (norm f)).Perm ((List.range U.length).map g) by rwa [u])
  have jl : J.length = T.length := by simpa using congrArg List.length jeq
  let F := fun i => if i = T.length then U.length else J[i]?.getD 0
  have old : (List.range T.length).map F = J := by
    have e : (List.range T.length).map F =
        (List.range T.length).map (fun i => J[i]?.getD 0) := by
      apply List.map_congr_left
      intro i h
      exact if_neg (Nat.ne_of_lt (List.mem_range.mp h))
    rw [e,← jl,index_map]
  have fin : F T.length = U.length := if_pos rfl
  have per : ((List.range (T ++ [P]).length).map F).Perm (List.range (U ++ [Q]).length) := by
    rw [List.length_append,List.length_append,List.length_singleton,List.length_singleton,
      List.range_succ,List.range_succ,List.map_append,old,List.map_singleton,fin]
    exact jperm.append_right _
  have e : Numbered (T ++ [P]) n := by
    apply num_iff.mpr
    intro W h
    rcases List.mem_append.mp h with m | m
    · exact num_iff.mp num _ m
    · rw [List.mem_singleton.mp m]; exact ⟨a,b⟩
  have sm (i : Nat) (h : i < (T ++ [P]).length) :
      norm f (atR (T ++ [P]) i) = norm id (atR (U ++ [Q]) (F i)) := by
    simp only [List.length_append,List.length_singleton] at h
    by_cases l : i = T.length
    · subst i
      rw [fin]
      simpa [atR] using eq
    · have hi : i < T.length := by omega
      have k : F i < U.length := List.mem_range.mp (jperm.mem_iff.mp (by
        simp [F,l,List.getElem?_eq_getElem (show i < J.length by omega), List.getElem_mem]))
      have v := congrArg (fun t : Table => t[i]?) jeq
      simp only [List.getElem?_map,List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem (show i < J.length by omega), Option.map_some, Option.some.injEq] at v
      unfold atR
      rw [List.getElem?_append_left hi,List.getElem?_append_left k]
      have j : F i = J[i]'(by omega) := by
        simp [F,l,List.getElem?_eq_getElem (show i < J.length by omega)]
      rw [j,List.getElem?_eq_getElem hi]
      exact v.symm
  have same (i) (h : i < (T ++ [P]).length) :=
    norm_iff.mp (sm i h)
  refine ⟨⟨f,F,vperm,per,e,fun i h =>
    ⟨⟨Renaming.mem per h,(same i h).1⟩,(same i h).2⟩⟩,?_⟩
  simpa using fin

end Hobbs.MiddleGraph.Reindex
