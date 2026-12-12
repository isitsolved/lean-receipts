import Hobbs.R2.GRelabel

/-! Transport of oriented and unoriented cycles, costs, and eligible
indices under simultaneous permutations of the branches and rows. -/
namespace Hobbs.MiddleGraph

def undo (k : Nat) (f : Nat → Nat) (i : Nat) := ((List.range k).map f).idxOf i

namespace Renaming
variable {n m : Nat} {f : Nat → Nat}
variable (p : ((List.range n).map f).Perm (List.range m))
include p

theorem mem {i : Nat} (h : i < n) : f i < m :=
  List.mem_range.mp (p.mem_iff.mp (List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩))

theorem onto {i : Nat} (h : i < m) : ∃ j, j < n ∧ f j = i := by
  obtain ⟨j,a,e⟩ := List.mem_map.mp (p.mem_iff.mpr (List.mem_range.mpr h))
  exact ⟨j,List.mem_range.mp a,e⟩

theorem left {i : Nat} (h : i < n) : undo n f (f i) = i := by
  have t := p.nodup_iff.mpr List.nodup_range
  have k := t.idxOf_getElem (i := i) (by simp [h])
  simpa [undo] using k

theorem right {i : Nat} (h : i < m) : f (undo n f i) = i := by
  obtain ⟨j,a,rfl⟩ := onto p h
  rw [left p a]

theorem inj {i j : Nat} (a : i < n) (b : j < n) (eq : f i = f j) : i = j := by
  rw [← left p a,eq,left p b]

theorem inverse : ((List.range m).map (undo n f)).Perm (List.range n) := by
  have h := p.symm.map (undo n f)
  rw [List.map_map] at h
  have eq : (List.range n).map (undo n f ∘ f) = (List.range n).map id :=
    List.map_congr_left (fun _ a => left p (List.mem_range.mp a))
  rwa [eq,List.map_id] at h

theorem nodup {I : List Nat} (d : I.Nodup) (all : ∀ i ∈ I, i < n) : (I.map f).Nodup := by
  induction I with
  | nil => simp
  | cons i I ih =>
    rw [List.map_cons,List.nodup_cons]
    have s (j) (h : j ∈ I) := all j (List.mem_cons_of_mem _ h)
    refine ⟨?_,ih d.of_cons s⟩
    intro h
    obtain ⟨j,hj,e⟩ := List.mem_map.mp h
    have eq := inj p (s _ hj) (all i List.mem_cons_self) e
    exact (List.nodup_cons.mp d).1 (eq ▸ hj)

end Renaming

theorem listed {T : Table} {r : Nat} {I X : List Nat} (h : follows T r I X) :
    ∀ i ∈ I, i < T.length := by
  induction I generalizing X with
  | nil => simp
  | cons i I ih =>
    cases X with
    | nil => contradiction
    | cons x X =>
      rw [follows] at h
      intro j g
      rcases List.mem_cons.mp g with rfl | m
      · exact h.1.1
      · exact ih h.2 _ m

theorem valid_index {T : Table} {I : List Nat} (h : Cycle T I) : ∀ i ∈ I, i < T.length := by
  obtain ⟨_,p,_,_,_,_,f⟩ := h
  exact fun i k => listed f i (p.mem_iff.mp k)

theorem circuit_cycle {T : Table} {I : List Nat} (h : Circuit T I) : Cycle T I :=
  ⟨I,List.Perm.refl _,h⟩

namespace Relabel
variable {T U W : Table} {n i j x y : Nat} {I X : List Nat} (r : Relabel T U n)

theorem vert_lt (h : i < n) : r.vert i < n := Renaming.mem r.vperm h
theorem edge_lt (h : i < T.length) : r.edge i < U.length := Renaming.mem r.eperm h
theorem edge_inj (a : i < T.length) (b : j < T.length) (h : r.edge i = r.edge j) : i = j :=
  Renaming.inj r.eperm a b h
include r in
theorem len : T.length = U.length := by simpa using r.eperm.length_eq

theorem ends (h : i < T.length) :
    (fromAt U (r.edge i) = r.vert (fromAt T i) ∧ toAt U (r.edge i) = r.vert (toAt T i)) ∨
    (fromAt U (r.edge i) = r.vert (toAt T i) ∧ toAt U (r.edge i) = r.vert (fromAt T i)) :=
  (r.same i h).1.2

include r in
theorem numbered' : Numbered U n := by
  intro j h
  obtain ⟨i,a,rfl⟩ := Renaming.onto r.eperm h
  obtain ⟨l,k⟩ := r.numbered i a
  rcases r.ends a with ⟨u,v⟩ | ⟨u,v⟩
  · rw [u,v]; exact ⟨r.vert_lt l,r.vert_lt k⟩
  · rw [u,v]; exact ⟨r.vert_lt k,r.vert_lt l⟩

def inverse : Relabel U T n where
  vert := undo n r.vert
  edge := undo T.length r.edge
  vperm := Renaming.inverse r.vperm
  eperm := Renaming.inverse r.eperm
  numbered := r.numbered'
  same := by
    intro j h
    obtain ⟨i,a,rfl⟩ := Renaming.onto r.eperm h
    rw [Renaming.left r.eperm a]
    refine ⟨⟨a,?_⟩,(r.same i a).2.symm⟩
    obtain ⟨l,k⟩ := r.numbered i a
    rcases r.ends a with ⟨u,v⟩ | ⟨u,v⟩
    · rw [u,v,Renaming.left r.vperm l,Renaming.left r.vperm k]
      exact Or.inl ⟨rfl,rfl⟩
    · rw [u,v,Renaming.left r.vperm l,Renaming.left r.vperm k]
      exact Or.inr ⟨rfl,rfl⟩

theorem restores (h : i < T.length) : r.inverse.edge (r.edge i) = i :=
  Renaming.left r.eperm h

theorem usable_map (h : usable T i x y) : usable U (r.edge i) (r.vert x) (r.vert y) := by
  have or : (fromAt T i = x ∧ toAt T i = y) ∨ (fromAt T i = y ∧ toAt T i = x) := h.2
  rcases or with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (r.same i h.1).1
  · exact ⟨r.edge_lt h.1,(r.ends h.1).symm⟩

def trans (s : Relabel U W n) : Relabel T W n where
  vert := s.vert ∘ r.vert
  edge := s.edge ∘ r.edge
  vperm := by rw [← List.map_map]; exact (r.vperm.map _).trans s.vperm
  eperm := by rw [← List.map_map]; exact (r.eperm.map _).trans s.eperm
  numbered := r.numbered
  same := fun i h => ⟨s.usable_map (r.same i h).1,
    (s.same _ (r.edge_lt h)).2.trans (r.same _ h).2⟩

theorem map_follows (h : follows T x I X) :
    follows U (r.vert x) (I.map r.edge) (X.map r.vert) ∧ ∀ j ∈ X, j < n := by
  induction I generalizing X with
  | nil => cases X <;> simp [follows] at *
  | cons i I ih =>
    cases X with
    | nil => contradiction
    | cons y X =>
      rw [follows] at h
      obtain ⟨f,g⟩ := ih h.2
      have eq : (X.map r.vert).head?.getD (r.vert x) = r.vert (X.head?.getD x) := by
        cases X <;> rfl
      rw [List.map_cons,List.map_cons,follows,eq]
      refine ⟨⟨r.usable_map h.1,f⟩,?_⟩
      intro j k
      rcases List.mem_cons.mp k with rfl | m
      · obtain ⟨l,k⟩ := r.numbered i h.1.1
        rcases h.1.2 with ⟨e,_⟩ | ⟨_,e⟩
        · exact e ▸ l
        · exact e ▸ k
      · exact g _ m

theorem circuit (h : Circuit T I) : Circuit U (I.map r.edge) := by
  obtain ⟨d,x,X,k,g⟩ := h
  have q := r.map_follows g
  exact ⟨Renaming.nodup r.eperm d (listed g),_,_,Renaming.nodup r.vperm k q.2,q.1⟩

theorem cycle (h : Cycle T I) : Cycle U (I.map r.edge) := by
  obtain ⟨J,p,c⟩ := h
  exact ⟨_,p.map _,r.circuit c⟩

theorem mass (h : Cycle T I) : massAt U (I.map r.edge) = massAt T I := by
  unfold massAt
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left (fun i k => (r.same i (valid_index h i k)).2))

theorem lower (h : Cycle T I) : lowerAt U (I.map r.edge) = lowerAt T I := by
  unfold lowerAt
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i k
  simp [(r.same i (valid_index h i k)).2]

include r in
theorem valid (h : ValidCycles T) : ValidCycles U := by
  intro I c
  have a := h _ (r.inverse.cycle c)
  rwa [r.inverse.mass c,r.inverse.lower c] at a

theorem new_short (fix : r.edge (T.length-1) = U.length-1) (h : NewShort T) : NewShort U := by
  obtain ⟨I,c,m,k⟩ := h
  refine ⟨_,r.circuit c,?_,by rw [r.mass (circuit_cycle c)]; exact k⟩
  rw [List.head?_map,m,Option.map_some,fix]

theorem meets (a : i < T.length) (b : j < T.length) (h : Meets T i j) :
    Meets U (r.edge i) (r.edge j) := by
  unfold Meets at *
  rcases r.ends a with ⟨k,l⟩ | ⟨k,l⟩ <;> rcases r.ends b with ⟨m,s⟩ | ⟨m,s⟩ <;>
    rw [k,l,m,s] <;> grind

theorem eligible (h : Eligible T i) : Eligible U (r.edge i) := by
  refine ⟨r.edge_lt h.1,by rw [(r.same _ h.1).2]; exact h.2.1,?_⟩
  intro J c small touch
  obtain ⟨j,k,g⟩ := touch
  have inc := r.inverse.meets (r.edge_lt h.1) (valid_index c j k) g
  rw [r.restores h.1] at inc
  have a := h.2.2 _ (r.inverse.cycle c) (by rw [r.inverse.mass c]; exact small)
    ⟨_,List.mem_map.mpr ⟨_,k,rfl⟩,inc⟩
  obtain ⟨l,m,eq⟩ := List.mem_map.mp a
  have e : r.edge i = l := by rw [← eq]; exact Renaming.right r.eperm (valid_index c l m)
  rw [e]
  exact m

private theorem all_lower (T : Table) :
    lowerAt T (List.range T.length) = lowerEdges T := by
  unfold lowerAt lowerEdges
  apply congrArg List.sum
  apply List.ext_getElem
  · simp
  · intro i a b
    have h : i < T.length := by simpa using b
    simp [weightAt,List.getElem?_eq_getElem h]

private theorem same_sum {I J : List Nat} (p : I.Perm J) : I.sum = J.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; omega
  | trans _ _ a b => exact a.trans b

include r in
theorem lower_edges : lowerEdges U = lowerEdges T := by
  rw [← all_lower U,← all_lower T]
  unfold lowerAt
  rw [← same_sum (r.eperm.map (fun i => (weightAt U i + 1)/2)),List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i h
  simp [(r.same i (List.mem_range.mp h)).2]

end Relabel
end Hobbs.MiddleGraph
