import OddPacking
open SimpleGraph SimpleGraph.Walk
open scoped Sym2
namespace TerminalCycles.RootedBlock
universe u
variable {V W : Type u}

abbrev leftCopy (v : V) : Bool × V := (false,v)
abbrev rightCopy (v : V) : Bool × V := (true,v)
abbrev bridge (B : SimpleGraph V) (s : V) := completeEdge (twins B) (leftCopy s) (rightCopy s)
abbrev link (s : V) := s(leftCopy s,rightCopy s)

theorem no_link (B : SimpleGraph V) (s : V) : ¬ (twins B).Adj (leftCopy s) (rightCopy s) :=
  fun h => Bool.false_ne_true h.1

theorem remove_link (B : SimpleGraph V) (s : V) : (bridge B s).deleteEdges {link s} = twins B :=
  delete_completed _ _ _ (no_link B s)

theorem bridge_absent (B : SimpleGraph V) (s : V) (no : ¬ hasPowerCycle B) :
    ¬ hasPowerCycle (bridge B s) := by
  intro yes
  have deleted : ¬ hasPowerCycle ((bridge B s).deleteEdges {link s}) := by
    rw [remove_link]; exact fun h => no (fold_cycles B h)
  obtain ⟨_,_,p,_,_⟩ := critical_edge_forces_path _ (leftCopy s) (rightCopy s) yes deleted
  rw [remove_link] at p
  exact Bool.false_ne_true (side_constant p)

private theorem projected {B : SimpleGraph V} {a b : Bool × V} (p : (twins B).Walk a b)
    (hp : p.IsPath) : ∃ q : B.Walk a.2 b.2, q.IsPath ∧ q.length=p.length := by
  classical
  let S : Set (Bool × V) := {x | x.1=a.1}
  have inside : ∀ x ∈ p.support, x ∈ S := fun x hx => (side_constant (p.takeUntil x hx)).symm
  let q := p.induce S inside
  let inc := (Embedding.induce (G:=twins B) S)
  have he : q.map inc.toHom = p := map_induce p inside
  have good : q.IsPath := IsPath.of_map (f:=inc.toHom) (he.symm ▸ hp)
  let f := copyFold B a.1
  refine ⟨q.map f.toHom,map_isPath_of_injective (f:=f.toHom) f.injective good,?_⟩
  have same := congrArg SimpleGraph.Walk.length he
  simpa only [length_map] using same

private theorem remove_from_path {B : SimpleGraph V} {s : V} {a b : Bool × V}
    (p : (bridge B s).Walk a b) (hp : p.IsPath) (no : link s ∉ p.edges) :
    ∃ q : (twins B).Walk a b, q.IsPath ∧ q.length = p.length := by
  have h : ∃ q : ((bridge B s).deleteEdges {link s}).Walk a b, q.IsPath ∧ q.length=p.length :=
    ⟨p.toDeleteEdge (link s) no,hp.transfer _,by simp [toDeleteEdge,toDeleteEdges]⟩
  rwa [remove_link] at h

private theorem split_delete {B : SimpleGraph V} {s : V} {a b x y : Bool × V}
    (l : (bridge B s).Walk a x) (e : (bridge B s).Adj x y) (r : (bridge B s).Walk y b)
    (hp : (l.append (cons e r)).IsPath) (edge : s(x,y) = link s) :
    (∃ q : (twins B).Walk a x, q.IsPath ∧ q.length=l.length) ∧
    (∃ q : (twins B).Walk y b, q.IsPath ∧ q.length=r.length) := by
  have hl := hp.of_append_left
  have hr := hp.of_append_right
  have hrl := (cons_isPath_iff _ _).mp hr
  have dis := List.disjoint_of_nodup_append (by simpa only [← edges_append] using hp.isTrail.edges_nodup :
    (l.edges ++ (cons e r).edges).Nodup)
  have away : s(x,y) ∉ l.edges := fun h => dis h (by simp)
  have other := (isTrail_cons _ _).mp hr.isTrail
  exact ⟨remove_from_path l hl (edge ▸ away),remove_from_path r hrl.1 (edge ▸ other.2)⟩

/-- A simple path from one copy of t to the other factors at the unique bridge. -/
theorem crossing_lengths (B : SimpleGraph V) (s t : V)
    (p : (bridge B s).Walk (leftCopy t) (rightCopy t)) (hp : p.IsPath) :
    ∃ a ∈ lengths B s t, ∃ b ∈ lengths B s t, p.length=a+b+1 := by
  have hit : link s ∈ p.edges := by
    by_contra no
    obtain ⟨q,_,_⟩ := remove_from_path p hp no
    exact Bool.false_ne_true (side_constant q)
  rcases split_at_edge p hit with ⟨l,e,r,rfl⟩|⟨l,e,r,rfl⟩
  · obtain ⟨⟨u,hu,lu⟩,⟨v,hv,lv⟩⟩ := split_delete l e r hp rfl
    obtain ⟨i,hi,li⟩ := projected u hu
    obtain ⟨j,hj,lj⟩ := projected v hv
    refine ⟨i.length,⟨i.reverse,hi.reverse,by simp⟩,j.length,⟨j,hj,rfl⟩,?_⟩
    simp only [length_append,length_cons]; omega
  · obtain ⟨⟨u,_,_⟩,_⟩ := split_delete l e r hp Sym2.eq_swap
    exact (Bool.false_ne_true (side_constant u)).elim

#print axioms crossing_lengths
end TerminalCycles.RootedBlock
